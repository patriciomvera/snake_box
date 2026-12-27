import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 1044936275868319800) (lf 57349)) (node (lf 1826971) (lf 918820090991149084) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 6443155540) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 9003056017858387312648) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907719) (lf 548904) (lf 1098989367538090058) (lf 9731907719)) (node (lf 11745419407) (lf 16912449576) (lf 11745419407) (lf 11745419407)) (node (lf 63227757764691) (lf 1004396185324437524) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872528070710259417144) (lf 7453232284685629177876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44531361882121) (lf 1080969474624847936) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543159) (lf 113262180548666) (lf 4362543159) (lf 4362543159)) (node (lf 53332555702301) (lf 1004423675531460664) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105473) (lf 6789167522324991524902) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 981863889644093456) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 864793389479493690) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 9002641686692668473352) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 9002956957358282653738) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3506553) (lf 990895278289190972) (lf 1597575)) (node (lf 1319057) (lf 131951865233436) (lf 1319057) (lf 1319057)) (node (lf 51132458688525) (lf 138546787385430) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 9002758782482003574796) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 12886237248) (lf 9003002015344788996178) (lf 11476787339)) (node (lf 1466419) (lf 105558753935400) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1098983322371915796) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 801722104780570644) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 113260637192270) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 13690896460) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1004411581708681284) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 7305757421183091310630) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069845) (lf 7527055287578597376016) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 105559559405632) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 747672310303211528) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8117450195821876772914) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 909834882237677636) (lf 4630683653)) (node (lf 1035923583015338118) (lf 918820092333621276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 1004384089891045384) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528306159701) (lf 846753703007846412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112709673787531) (lf 16107724912) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852236851) (lf 113257751363624) (lf 7852236851) (lf 7852236851)) (node (lf 12618104422856248573974) (lf 1098983323579875366) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067049149) (lf 8117414150532183326740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312403) (lf 138551552344150) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 786516) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 1099000917913403462) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 909818389563260966) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 918813494458548240) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 112156629172300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 7305739390291907379208) (lf 8255266891) (lf 8255266891)) (node (lf 3490127) (lf 9003001997752602951730) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 837759151358033948) (lf 990899677409542212) (lf 9597689991)) (node (lf 1342130966160039946) (lf 1080949679992864796) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1071978770998050958) (lf 1098983321566609416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 990868890010124300) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 107214598307894) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 11677630510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 8560199058696801173524) (lf 974959) (lf 974959))) (node (node (lf 1237129) (lf 7600761199080276983824) (lf 1237129) (lf 1237129)) (node (lf 1135012671898730652) (lf 138554572243056) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 1098993770618060882) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8560118005998136262698) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615890572) (lf 1134986279256752144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 981897974504915022) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 882780299124572168) (lf 7584211051) (lf 7584211051)) (node (lf 3375457) (lf 882806689282687032) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 882808886426894396) (lf 90119)) (node (lf 1564815) (lf 1080949679992406044) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 1080983764853276756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946257) (lf 7453151215494289850380) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1122437) (lf 112163272884264) (lf 990902975944425546) (lf 1122437)) (node (lf 131403384971407) (lf 981884780365135912) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 1004403881905946644) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 9002758786880050085908) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728584) (lf 112163272966220) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 1098979471933300792) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 6789203551122010554406) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 1134986279256391696) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 1135009369001230394) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 6936642379230459625480) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 828760193340211250) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3375485) (lf 8117513251714218213436) (lf 1335443)) (node (lf 1466531) (lf 837755299040804892) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 131949449314400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 8560090967907697573900) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 13825761358) (lf 9003056064037875679324) (lf 13624500363)) (node (lf 102816619585683) (lf 105561169854504) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 860288695038050342) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 7305739396888977145876) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1135020368882270286) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 131955086458956) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 1004423676336767044) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 8117414160427787976742) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 819734305072136208) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868503918561476612) (lf 105559559422016) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044900) (lf 9002758780282980319240) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 9002902918560800620594) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 909834884116725828) (lf 10000375941)) (node (lf 2751782921) (lf 8043708243428550230044) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 860288693024784392) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867093) (lf 7748515293456293724172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (node (lf 499769) (lf 6443139112) (lf 499769) (lf 499769)) (node (lf 67626206978123) (lf 1004406082405629994) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 7453367392674450538516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838659603) (lf 1135026965952036954) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 14630469718) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1044957722653294666) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 9002956955159259398182) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 918813496874467344) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 981896874993303628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 8117396129536604045320) (lf 16846250187) (lf 16846250187)) (node (lf 3227987) (lf 7453331383668640809016) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 927831143905607708) (lf 1098986069003436100) (lf 11208351879)) (node (lf 837765199679471754) (lf 11677319208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434573) (lf 1004393985764278284) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 8117513225325939146764) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 107214866645050) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 131953073193006) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 1004418177570586674) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 990873288056635412) (lf 2105583) (lf 2105583))) (node (node (lf 1319061) (lf 702640713149677584) (lf 1319061) (lf 1319061)) (node (lf 516155) (lf 927837187193028654) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 1099000919389798492) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 8560136020396645777450) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 1134986279256768528) (lf 221207) (lf 221207)) (node (lf 58829174300683) (lf 1135020364117213262) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960527) (lf 909801896888844296) (lf 7449960527) (lf 7449960527)) (node (lf 3490145) (lf 909828285167910968) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 882808888305942588) (lf 1106053)) (node (lf 4362346525) (lf 102265050841116) (lf 4362346525) (lf 4362346525)) (node (lf 44535388921925) (lf 8053850196) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323242064) (lf 666609717912698892) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033271307) (lf 13086933032) (lf 990907372917112912) (lf 5033271307)) (node (lf 16174669969) (lf 864793387331960872) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020455122562727954) (lf 1004411578487455764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255266907) (lf 9002776801278559600660) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731940489) (lf 1080976071694614604) (lf 9731940489) (lf 9731940489)) (node (lf 8120639529) (lf 12885590080) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 1004413780195098684) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 6936804525309719674918) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 918839885153534016) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 7748299118475156291592) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 9002839868166017318962) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3539325) (lf 9003002003250161090620) (lf 872488965)) (node (lf 30239724216359) (lf 7527136358968959959068) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 122606687084582) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 828739302619283468) (lf 16577880275) (lf 16577880275))) (node (node (lf 42332338626571) (lf 1335382) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089971177395601554) (lf 112155958018088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1004410480183771174) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 8117396136133673811988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 10939531348) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 13825130574) (lf 138001260044443) (lf 138001260044443)) (node (lf 12986944728738600452128) (lf 1098986074036666436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3482023) (lf 882796791798988838) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 7600923328666862616592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369609413) (lf 927853679062138956) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860028456) (lf 8560054936911655288840) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162443) (lf 945853783786258482) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 89619862126608) (lf 1044942872669454404) (lf 1105927)) (node (lf 57727112241161) (lf 9298086840443081441308) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 1004410478170505224) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566549) (lf 9002893890470824935436) (lf 8389566549) (lf 8389566549))) (node (node (lf 918813498284261508) (lf 981891932828155950) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852204053) (lf 6443155496) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357961242) (lf 1004423674591936554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 8560172037099036901396) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237127) (lf 138551552344160) (lf 1237127) (lf 1237127)) (node (lf 8389107741) (lf 14630518874) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 122610311200848) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 9003056034351061729318) (lf 3375389) (lf 3375389))) (node (node (lf 121506572181645) (lf 8043708236831480463376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908935) (lf 8855419052257054507084) (lf 1908935) (lf 1908935)) (node (lf 62129722712141) (lf 7231970428395444469768) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408215) (lf 8560136028093227171896) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 107212853395484) (lf 1098987168514834502) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 13690830888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 1004418175020449804) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440393833) (lf 9003001976861882023948) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 1080971125435793466) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 12214501430) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1098983324385181746) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431))) (node (node (lf 12416458889) (lf 9664004112) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 864791192066850870) (lf 1564859) (lf 1564859)) (node (lf 893029) (lf 5460866824533992112136) (lf 893029) (lf 893029)) (node (lf 3309863) (lf 9002893906963499352106) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 79172891050000) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 1135020364117229646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 1044909887320621064) (lf 16175194347) (lf 16175194347)) (node (lf 3195235) (lf 1044936275599687736) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 9002902924058358759484) (lf 1597573)) (node (lf 6510092321) (lf 10469670940) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688581) (lf 119854821228630) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 7231871351402665394188) (lf 17248952553) (lf 17248952553))) (node (node (lf 9597722763) (lf 11678277678) (lf 1098999263142838352) (lf 9597722763)) (node (lf 16107552912) (lf 102261024309288) (lf 16107552912) (lf 16107552912)) (node (lf 133055068520594) (lf 1004418175557320724) (lf 133055068520594) (lf 133055068520594)) (node (lf 16980599003) (lf 7305712375291212873748) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 113262784577614) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 1044940129527726140) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 8560118003799113007142) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 9664462864) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 927847082797678656) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 6272640657369000624136) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 8560136024794692288562) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 7453376426261984362564) (lf 1409392645)) (node (lf 100617059360903) (lf 8855301932278463594524) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793849541) (lf 122610311200831) (lf 121509793849541) (lf 121509793849541)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000833945388945089052676) (lf 1335392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 466995) (lf 1135019264605519912) (lf 466995) (lf 466995)) (node (lf 65426781003847) (lf 1004418176765280294) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 7231970434992514236436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946329107) (lf 138551552344148) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150619963546) (lf 13825409102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 882796793678037030) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 864770299735310352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8117369107938839773192) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 1098976173398556722) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 8560235113882099269700) (lf 4764803079)) (node (lf 57728185999369) (lf 1134992876326518812) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 1004418174752014344) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913441010) (lf 8560199054298754662412) (lf 16913441010) (lf 16913441010))) (node (node (lf 1171471) (lf 878304194132918326) (lf 1171471) (lf 1171471)) (node (lf 958485) (lf 138546787385384) (lf 958485) (lf 958485)) (node (lf 121510733373595) (lf 860288695843356722) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 7748524305053594992660) (lf 1056887) (lf 1056887))) (node (node (lf 10134659209) (lf 702640709391581200) (lf 10134659209) (lf 10134659209)) (node (lf 139101174472861) (lf 16107044960) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 134155384815696) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 6936804527508742930474) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 981863889644453904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613961) (lf 1135019264605683788) (lf 1613961) (lf 1613961)) (node (lf 13429788193594314408012) (lf 8117414143935113560072) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391835) (lf 882806687403638840) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 107212853477404) (lf 945866977925791818) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 14630469672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 1098983321835044876) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515496) (lf 6567788569145960087572) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 927848738507571264) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 12214796342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767885) (lf 1004411580903374904) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 990873289130475540) (lf 2023647) (lf 2023647))) (node (node (lf 828750302433935496) (lf 918813493921382416) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806208975238779568160) (lf 100063611977782) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 7231754255613330292744) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 1044928579018293290) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 10469310492) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 1080977167783559246) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943823) (lf 9002956938666584981512) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 9002956965054864048184) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 9003056044246666379320) (lf 90117)) (node (lf 1237135) (lf 85767544438812) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 131948912230484) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 6789068428839538032652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731907719) (lf 1597480) (lf 8117513259410799607882) (lf 9731907719)) (node (lf 16040452263) (lf 864791188308672552) (lf 16040452263) (lf 16040452263)) (node (lf 47834460741651) (lf 860285395295158292) (lf 47834460741651) (lf 47834460741651)) (node (lf 13872528070710125199416) (lf 747678907372978196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 44532435656713) (lf 1135012670153392192) (lf 44532435656713) (lf 44532435656713)) (node (lf 3825655849) (lf 12482936890) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057693) (lf 1044940129259290680) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 6936741474914936373286) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 79171279978512) (lf 6107144219) (lf 6107144219)) (node (lf 12953559225) (lf 8855301948771138011194) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 6124985639985762959368) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 9003001993354556440618) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1044938474622943292) (lf 1204363)) (node (lf 1581217) (lf 10469965852) (lf 1581217) (lf 1581217)) (node (lf 59928551710733) (lf 131949449314390) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 765688907835981836) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624270987) (lf 13087801408) (lf 9003056058540317540434) (lf 13624270987)) (node (lf 3959873587) (lf 105558888153128) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 1099000914557960212) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 113262784675918) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 13690912844) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1004413780731969604) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 7453331373773036159014) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 7600842263873569800208) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 105561170018368) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243881) (lf 8117315064743311228936) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227973) (lf 9002893911361545863218) (lf 3227973) (lf 3227973)))) (node (node (node (lf 565253) (lf 878304191582781456) (lf 7748542345840383574084) (lf 565253)) (node (lf 1035927981061849222) (lf 9298077833243826683932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 1004393985495842824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121131123) (lf 9002857861673805905932) (lf 8121131123) (lf 8121131123))) (node (node (lf 112710479093899) (lf 1335416) (lf 112710479093899) (lf 112710479093899)) (node (lf 417813) (lf 1135020364117164072) (lf 417813) (lf 417813)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 8560136008302017871892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312389) (lf 119857706958938) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 16107044948) (lf 68723839311931) (lf 68723839311931)) (node (lf 13060808272824844976194) (lf 122609103142986) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293453) (lf 1044926379995037734) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730843) (lf 918813494592765968) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736550504384708614) (lf 1080976068271833164) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 7453313342881852227592) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 9003056040948131495986) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 878304192388087836) (lf 9003002007648207601732) (lf 10134560903)) (node (lf 1342130966965346314) (lf 85769960816668) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1071978770998018190) (lf 1099000913752653832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 1044912086343876620) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 864793393975787578) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 11677646894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 909808495837659156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1515671) (lf 702640712344371216) (lf 1515671) (lf 1515671)) (node (lf 138551150198940) (lf 16912449656) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 9002839863767970807850) (lf 3178789) (lf 3178789))) (node (node (lf 270363) (lf 981863889644470288) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 113256140800078) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 7748515291257270468616) (lf 7584211047) (lf 7584211047)) (node (lf 3408225) (lf 9002893914660080746552) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3375473) (lf 7748515319844572790844) (lf 155655)) (node (lf 1826959) (lf 1134992876326158364) (lf 1826959) (lf 1826959)) (node (lf 8634058123378647646346) (lf 119854821228628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 666609716033650700) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187977) (lf 113262784528424) (lf 9003002010946742485066) (lf 1187977)) (node (lf 8781505959233624260750) (lf 100062001020968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026183699) (lf 1004406080929234964) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 6789167512429386874900) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512712200) (lf 981896882039767116) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 1099000916973879352) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 6936777503711955402790) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 102264245534736) (lf 10537361547) (lf 10537361547)) (node (lf 17248559289) (lf 7600977398250670227520) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 7231790284410349322248) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 8117396152626348228658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3391869) (lf 945859283089244220) (lf 1597587)) (node (lf 827433) (lf 8855274910680699322396) (lf 827433) (lf 827433)) (node (lf 59929625501773) (lf 1135039055815114848) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846332147) (lf 9002812825677532119052) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 13826023502) (lf 1098999263142969436) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 1135012667535654952) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 1004403883113906214) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 7453313349478921994260) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 13086933076) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 13691191372) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1044957722250641476) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8560136018197622521894) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 7084387473004291375120) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512599404548) (lf 1080969471202164800) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040680) (lf 6789167505832317108232) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162439) (lf 909824986633027634) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 107212048072720) (lf 9002920942854914785348) (lf 13221601413)) (node (lf 7046766631) (lf 927827291588378652) (lf 7046766631) (lf 7046766631)) (node (lf 120960037978252) (lf 1004403881100640264) (lf 120960037978252) (lf 120960037978252)) (node (lf 8389599349) (lf 8117450174931155845132) (lf 8389599349) (lf 8389599349))) (node (node (lf 112710479093893) (lf 878301994572759086) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094107669) (lf 131948912214056) (lf 4094107669) (lf 4094107669)) (node (lf 50033349713947) (lf 1004410480452206634) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 882786896194338836) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838659591) (lf 131952334995552) (lf 5838659591) (lf 5838659591)) (node (lf 4362575901) (lf 786518) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 122609103372362) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8560280133385698639910) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 9298077826646756917264) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 112156629188684) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155)) (node (lf 3277139) (lf 846777890384609336) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 9002920943954426413126) (lf 13355835527)) (node (lf 1053944579064422562) (lf 12214255656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523155985) (lf 1004403881369075724) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 9002956940865608237068) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 107214866661434) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 138550143057966) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 1004423675128807474) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 1044916484390387732) (lf 2105567) (lf 2105567))) (node (node (lf 12416360585) (lf 8855139796094808195088) (lf 12416360585) (lf 12416360585)) (node (lf 516151) (lf 7600923349557583544374) (lf 516151) (lf 516151)) (node (lf 860261) (lf 127558314983528) (lf 860261) (lf 860261)) (node (lf 3326245) (lf 9002857878166480322602) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 8855419019271705673744) (lf 221199) (lf 221199)) (node (lf 58829979607051) (lf 981897974504931406) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449927759) (lf 9002920909869565952008) (lf 7449927759) (lf 7449927759)) (node (lf 3514795) (lf 8117477220718175928376) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 9002893916859104002108) (lf 1138821)) (node (lf 6509830173) (lf 105563585773596) (lf 6509830173) (lf 6509830173)) (node (lf 51132727140427) (lf 138546787385428) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323209296) (lf 9002677717688710758412) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2885902347) (lf 119859854393384) (lf 1098993765584617552) (lf 2885902347)) (node (lf 16174817425) (lf 918836583665713192) (lf 16174817425) (lf 16174817425)) (node (lf 133605361344659) (lf 1004413777510744084) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 6789203541226405904404) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 1080976073842098252) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023593) (lf 12885606464) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053652125) (lf 122608163618876) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 7231952430489609371686) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 9664364560) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 8117233999950018412552) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 7231970451485188653106) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1044938474891575356) (lf 1409359877)) (node (lf 10847144912193109426215) (lf 7600923335263932383260) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 51132458639373) (lf 122607895044152) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 8117396131735627300876) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 1597526) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 112156629106728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509879364) (lf 1004411579695415334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329366077) (lf 8560117993903508357140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 13087014996) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 119860592590926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 1099000917779185732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3383707) (lf 7748515307749944885286) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 864770298930003984) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758931077) (lf 927853679196356684) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 6789203534629336137736) (lf 16175145191) (lf 16175145191)) (node (lf 3195211) (lf 990889780731052082) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1006706695) (lf 107212048171024) (lf 107759387934788) (lf 1006706695)) (node (lf 3825541129) (lf 981870486714220572) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465358) (lf 1004411577682149384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 891789697402585100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 918820095555379338) (lf 107214061436974) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 499733) (lf 119853210615848) (lf 499733) (lf 499733)) (node (lf 104576584825608357357895706) (lf 1044957720505810986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 882786898073387028) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1499287) (lf 131954482544752) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 131956025983066) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 127556167467088) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 6936777505910978658346) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730837) (lf 927820694518611984) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630345) (lf 9298140910026889052236) (lf 1630345) (lf 1630345)) (node (lf 110016824881924623630630988) (lf 7305757404690416893960) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 846777892263657528) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 981874339434151964) (lf 8117513257211776352326) (lf 7305658333200028598407)) (node (lf 1433647) (lf 13825065000) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1004423672578670604) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926621122665) (lf 1044912086612508684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 12214517814) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294557) (lf 1099000916571226162) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 8560235087493820203028) (lf 2056415) (lf 2056415))) (node (node (lf 1319049) (lf 819734300642836496) (lf 1319049) (lf 1319049)) (node (lf 1564855) (lf 927841586850152502) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 6124949611188743929864) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 909820588586516522) (lf 3162411) (lf 3162411))) (node (node (lf 1319063) (lf 1134986279256850448) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 981897974907617358) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 74774039101448) (lf 16175194343) (lf 16175194343)) (node (lf 3228003) (lf 101162318168120) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 909830484191166524) (lf 1138823)) (node (lf 1319069) (lf 10469687324) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 1135026961187029078) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663541480) (lf 747674509326467084) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403029131) (lf 12215148598) (lf 127550597431376) (lf 10403029131)) (node (lf 131954281660560) (lf 1135009369000722472) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 1004423673115541524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 801722102901522452) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 113262784593998) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 12885884992) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763637916) (lf 1044957721713770556) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17248952513) (lf 828753598149492774) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 131951059927056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 927847084408291392) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 6789149491433807593480) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 846774593728774194) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106501) (lf 3539327) (lf 891820483728162884) (lf 106501)) (node (lf 127005875298439) (lf 9298023790048298139676) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713566560397) (lf 127558314950719) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 846753701128798220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797105876965343236) (lf 1597536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825623061) (lf 113255335444520) (lf 3825623061) (lf 3825623061)) (node (lf 47834326425623) (lf 1004423674323501094) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792886373586534460) (lf 7305757411287486660628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5704425491) (lf 119859854393430) (lf 5704425491) (lf 5704425491)) (node (lf 9224227823600260169882) (lf 138552290541646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 9002893904764476096550) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 864770301345923088) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687948871) (lf 927853681478058060) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 9002812823478508863496) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 9002956961756329164850) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617368583) (lf 10469531676) (lf 945863681135755332) (lf 2617368583)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1004423672310235144) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443654372) (lf 909804097791148044) (lf 16443654372) (lf 16443654372))) (node (node (lf 3154255887) (lf 918841538581725238) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 138546787581992) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 9002902902068126203924) (lf 1056879) (lf 1056879))) (node (node (lf 12416376981) (lf 85771570872336) (lf 12416376981) (lf 12416376981)) (node (lf 105565801365660) (lf 983136) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925283) (lf 1004423677276291154) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 7453313361573549899818) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615939732) (lf 79171280338960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15637979273) (lf 9298239989218691383372) (lf 15637979273) (lf 15637979273)) (node (lf 13429788191944845590604) (lf 8560136001704948105224) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473755) (lf 7748515317645549535288) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 1134996726765027356) (lf 990902974870585418) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 786472) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540220432) (lf 1099000914021089292) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 113643749955258445950943288) (lf 6789149498030877360148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 105564055699520) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 138550679928886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 1004413779926663224) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 9003001981259928535060) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 927820693310341136) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 1080963974181027894) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 630578719991365640) (lf 15638241477) (lf 15638241477)) (node (lf 3440943) (lf 93465736773674) (lf 3440943) (lf 3440943))) (node (node (lf 1269911) (lf 819740897712603164) (lf 1269911) (lf 1269911)) (node (lf 129207314784459) (lf 113257751511118) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 8560280116893024223240) (lf 16040943791) (lf 16040943791)) (node (lf 3309929) (lf 8560280143281303289912) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 1098979471933669432) (lf 155653)) (node (lf 1564823) (lf 981870486713860124) (lf 1564823) (lf 1564823)) (node (lf 8634058124478226456770) (lf 138546787303508) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 6936642381429482881036) (lf 1974385) (lf 1974385))) (node (node (lf 1122439) (lf 107214597963816) (lf 9002956974950468698186) (lf 1122439)) (node (lf 16040452239) (lf 927841584031383592) (lf 16040452239) (lf 16040452239)) (node (lf 63228026200147) (lf 1004400583371014164) (lf 63228026200147) (lf 63228026200147)) (node (lf 2056315) (lf 7748380189865518874644) (lf 2056315) (lf 2056315))) (node (node (lf 10035389073414974177288) (lf 927853684363739212) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120639543) (lf 119859250413626) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 1044957721445335096) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 765703201487142950) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 1080943082922639376) (lf 3959644179) (lf 3959644179)) (node (lf 12953559201) (lf 9298023806540972556346) (lf 12953559201) (lf 12953559201)) (node (lf 7986815079) (lf 6567707497755597504520) (lf 7986815079) (lf 7986815079)) (node (lf 3473719) (lf 6936804531906789441586) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3187075) (lf 103361341423676) (lf 1335435)) (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 51132727140421) (lf 1080983764853325914) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 13691543628) (lf 1098993765584830546) (lf 11476885643)) (node (lf 3959840787) (lf 105559559241768) (lf 3959840787) (lf 3959840787)) (node (lf 64327135158341) (lf 860285396503117862) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 6936804515414115024916) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 1080977171206242382) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 119860458373196) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 122608700489796) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 846767994779959334) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 783705506442493968) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734412128261) (lf 1135012667535818816) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642341) (lf 8560036922513145774088) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 891810588123512882) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 918841536031588368) (lf 8117477227315245695044) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 927827290783072284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 1004396184519131144) (lf 112713499443340) (lf 112713499443340)) (node (lf 8389566579) (lf 7453367388276404027404) (lf 8389566579) (lf 8389566579))) (node (node (lf 86321394720901) (lf 1597560) (lf 86321394720901) (lf 86321394720901)) (node (lf 958515) (lf 5772050472) (lf 958515) (lf 958515)) (node (lf 51133398278219) (lf 1004400584847409194) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 846758101054357524) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85771907383428) (lf 119859854442586) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124061) (lf 983124) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 1004418179181199434) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 91266713518118) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 918813495263854608) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 112158239785036) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 828737103596027912) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 1098976173398786098) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 1044942872938086468) (lf 11208302727)) (node (lf 102816082649227) (lf 1134992876326617116) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 860268902083624972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 76973062357004) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 918841538850160698) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 119858445107246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1004413779524010034) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 9002920916466635718676) (lf 2105595) (lf 2105595))) (node (node (lf 10805747849) (lf 702640712478588944) (lf 10805747849) (lf 10805747849)) (node (lf 138551351550108) (lf 7600977388355065577518) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315726437) (lf 1044957723861254236) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 846770193803214890) (lf 3195173) (lf 3195173))) (node (node (lf 270359) (lf 79171280355344) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 1080977167783460942) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 8560172030501967134728) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 891813886658396216) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 8117450201319434911804) (lf 155659)) (node (lf 8191210140627507527822) (lf 95667980976156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 1135026961187029076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 7748299120674179547148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1138699) (lf 10939433000) (lf 9003056054142271029322) (lf 1138699)) (node (lf 12953444497) (lf 100063611633704) (lf 12953444497) (lf 12953444497)) (node (lf 102158438020456222141603906) (lf 882810540257738772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332443) (lf 6936741465019331723284) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956877) (lf 112161125564492) (lf 9731956877) (lf 9731956877)) (node (lf 4362543145) (lf 112163071557696) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766861) (lf 1004410481660166204) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034785) (lf 801731998506172454) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 105562780467216) (lf 12550643867) (lf 12550643867)) (node (lf 9445602264933595545760) (lf 918839882871832640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 7453151213295266594824) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8560118010396182773810) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 9002956967253887303740) (lf 7158066364012550996100)) (node (lf 160535408869380) (lf 837755300651417628) (lf 160535408869380) (lf 160535408869380)) (node (lf 51132727140365) (lf 138546787582048) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 1335380) (lf 1099005860212736104) (lf 1155085)) (node (lf 837769598262853778) (lf 927853678659469352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 860290894061338662) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889558125) (lf 828743700665794580) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 119857706909780) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 138552156323916) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555735073) (lf 107764958199876) (lf 53332555735073) (lf 53332555735073)) (node (lf 3318163) (lf 846767996659007526) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 9297996761853464100880) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 105561170116672) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 6936741458422261956616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211591) (lf 909824988512075826) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 107212048089104) (lf 945863679390908484) (lf 13221666949)) (node (lf 31338833174537) (lf 8855364982673246896156) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 860290892048072712) (lf 1695823) (lf 1695823)) (node (lf 66528306045013) (lf 8560172032700990390284) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 702640716170477700) (lf 107214061338670) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 466965) (lf 8053751848) (lf 466965) (lf 466965)) (node (lf 104576584825608357357961290) (lf 122606955659306) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975676) (lf 7748515297854340235284) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838921751) (lf 131954482479200) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 16107044950) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1099000918181838922) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 9003001991155533185062) (lf 3293461) (lf 3293461))) (node (node (lf 121508719763613) (lf 927820693713305616) (lf 121508719763613) (lf 121508719763613)) (node (lf 15637995717) (lf 1080976068271849548) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 828737105475076104) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 7748479288848530505784) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 89620667334684) (lf 1044943972181082182) (lf 11208417415)) (node (lf 1053937981793255562) (lf 12482723880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192783) (lf 1004410478438940684) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 8560280119092047478796) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 981891933633462330) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1044957721042681906) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 81371108868116) (lf 2105535) (lf 2105535))) (node (node (lf 1220745) (lf 702640714760290320) (lf 1220745) (lf 1220745)) (node (lf 516143) (lf 864791189650931766) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1099005867393450088) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 882798990822244394) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 9298140877041540218896) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 113256140816462) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 945830694042075144) (lf 7449927727) (lf 7449927727)) (node (lf 3539297) (lf 909828287046959160) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 891816085681651772) (lf 1204357)) (node (lf 4362346513) (lf 112160655638556) (lf 4362346513) (lf 4362346513)) (node (lf 59928820162635) (lf 119853210615894) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132188991568) (lf 6789149493632830849036) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5033385995) (lf 13087014952) (lf 1044956066809086032) (lf 5033385995)) (node (lf 12886327440) (lf 102260219002920) (lf 12886327440) (lf 12886327440)) (node (lf 133055538421954) (lf 122605479264276) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980599027) (lf 6936777493816350752788) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 112163273244748) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944780) (lf 1004418178241675324) (lf 138553297944780) (lf 138553297944780)) (node (lf 8657838145) (lf 828753596270444582) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 9664380944) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 927847081992372288) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 846774591849726002) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73733) (lf 3383707) (lf 9003056046445689634876) (lf 73733)) (node (lf 10847144907794660253702) (lf 864776895999770652) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928551661581) (lf 122608834625599) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 8560117989505461846028) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 14631067738) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 1080976068271767592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544200348022960848916) (lf 1004413778718703654) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329235005) (lf 828743702544842772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 131954482479188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 13825212494) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 1004413780866187334) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 8117450189224807006246) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 864770299064221712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369543813) (lf 8043708269816829296716) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 6936777487219280986120) (lf 16175145189) (lf 16175145189)) (node (lf 3244363) (lf 1044932977064804402) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1543577607) (lf 1135014318145765392) (lf 1098986069003206724) (lf 1543577607)) (node (lf 7046897705) (lf 85768350105628) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 1004413776705437704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 909804095912099852) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 918820095354028164) (lf 1080971124630487086) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 958525) (lf 131948912312360) (lf 958525) (lf 958525)) (node (lf 121510733439179) (lf 122606955888682) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 9002893894868871446548) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159251) (lf 1135039060579942512) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 14630715482) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 127558314950736) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 801734197529428010) (lf 3473693) (lf 3473693))) (node (node (lf 121508719730829) (lf 8855364976076177129488) (lf 121508719730829) (lf 121508719730829)) (node (lf 15637995657) (lf 1080976068271931468) (lf 15637995657) (lf 15637995657)) (node (lf 13429788193594314408036) (lf 7453331357280361742344) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490135) (lf 9002857885863061717048) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 981891931620196380) (lf 9002956972751445442630) (lf 1122313)) (node (lf 61026049810471) (lf 688168) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1044957718492545036) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306077753) (lf 9003056020057410568204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 1135014320964337722) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 12214599734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398229021) (lf 1004406083345154104) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 9002956945263654748180) (lf 2056383) (lf 2056383))) (node (node (lf 1515681) (lf 837748699420753936) (lf 1515681) (lf 1515681)) (node (lf 1564847) (lf 100063611879478) (lf 1564847) (lf 1564847)) (node (lf 958565) (lf 6789032397843495747592) (lf 958565) (lf 958565)) (node (lf 3195179) (lf 945849385739747370) (lf 3195179) (lf 3195179))) (node (node (lf 1319055) (lf 1080943083460100112) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 8855419053356566134862) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 1098953083654373384) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 1098979471933440056) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8117477222917199183932) (lf 1204359)) (node (lf 10805813393) (lf 119857237147676) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 131948912312406) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 8560036924712169029644) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 12483584058) (lf 1099005860212703312) (lf 11476770955)) (node (lf 131954281660560) (lf 918839882200645672) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 1044957719029415956) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 7748434233061047418900) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 981897979403911246) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 138551351017536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297830044) (lf 122608163848252) (lf 138553297830044) (lf 138553297830044)) (node (lf 3162371) (lf 9002839861568947552294) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 9664659472) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 9298086860234290741312) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 6936723444023752441864) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 9002857882564526833714) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 878287698908119056) (lf 7748524331441874059332) (lf 4630618117)) (node (lf 819750800901554310) (lf 918820091528314908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 1004379691844468744) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 8117414146134136815628) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474035109892) (lf 16107462768) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852204083) (lf 113256140750888) (lf 7852204083) (lf 7852204083)) (node (lf 12618104422856248672326) (lf 1044957720237375526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067245789) (lf 7453331363877431509012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5704491029) (lf 13087014998) (lf 5704491029) (lf 5704491029)) (node (lf 1548349) (lf 704596) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1044957722384859206) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 891803991053746214) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 9298023783451228373008) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834057990151) (lf 112155958083660) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 6936804508817045258248) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 8560280139982768406578) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 9002956971651933814852) (lf 4764917767)) (node (lf 58827831894059) (lf 981870487116922908) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 1044957718224109576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754148) (lf 9002920912068589207564) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 107214598209590) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1004406082942500914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 909808493958610964) (lf 1007735) (lf 1007735))) (node (node (lf 1237141) (lf 6862891436130552741904) (lf 1237141) (lf 1237141)) (node (lf 138551351550138) (lf 16912449632) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990851) (lf 1044957723190165586) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 828755795293700138) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615939724) (lf 1080943082922999824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1908873) (lf 1135019264605880396) (lf 1908873) (lf 1908873)) (node (lf 13429788193594314358860) (lf 846751503984590856) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3490139) (lf 8117450199120411656248) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188972292462395396) (lf 1135014318951071772) (lf 1044946171204337738) (lf 1188972292462395396)) (node (lf 11745452175) (lf 16107044904) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 860278798225293332) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 6936723450620822208532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 44531361898505) (lf 981890282822516800) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 122607895183416) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 9003056024455457079316) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 79170474672144) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 7600923351756606799930) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 8117197971152999383048) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 1098971775352045610) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 837755296490520604) (lf 1269903) (lf 1269903)) (node (lf 120410282221707) (lf 1080977168320561230) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 9003001974662858768392) (lf 16040911055) (lf 16040911055)) (node (lf 3342697) (lf 990893080339775544) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548869) (lf 3342701) (lf 7453367414664683094076) (lf 548869)) (node (lf 1826967) (lf 85768349745180) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 119853210615892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856946281) (lf 7231790286609372577804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731907717) (lf 112161125400616) (lf 8560280153176907939914) (lf 9731907717)) (node (lf 96218744414351) (lf 100061329932328) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026216531) (lf 860288693830090772) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615723) (lf 8560036929110215540756) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728588) (lf 112163272949836) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558569) (lf 12483035194) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 122607895412792) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067553) (lf 8560054953404329705510) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 79172890591248) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 1135009369001033786) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 7231952437086679138354) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1098981670956695612) (lf 1597579)) (node (lf 1400995) (lf 7084387479601361141788) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 1135026961187078234) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 801717704855011340) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 13691805772) (lf 1044956067077619804) (lf 13624369291)) (node (lf 7718002739) (lf 1080969471201902632) (lf 7718002739) (lf 7718002739)) (node (lf 46734814781461) (lf 1004400584578973734) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 7231952420594004721684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 113262784872526) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 13690994764) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 7748479278952925855782) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 7084369458605781860368) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565911115702338) (lf 981890277923536960) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642281) (lf 747672312182259720) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 8117459203021131530290) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 927831143100301328) (lf 8560199085085080240196) (lf 10000343173)) (node (lf 3825541159) (lf 927827290917290012) (lf 3825541159) (lf 3825541159)) (node (lf 120960038027404) (lf 1004400582565707784) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867109) (lf 882782498147827724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112709673787525) (lf 16912769148) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852154901) (lf 119852807913512) (lf 7852154901) (lf 7852154901)) (node (lf 51133398278171) (lf 1004403883382341674) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224522429) (lf 9002857866071852417044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237015) (lf 1080983770423492698) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 16912449620) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 1004423676739420234) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 1098969576328790054) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682645) (lf 8855355968876922372112) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893165191) (lf 1135019264605585484) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 7748461248061741924360) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 7231970454783723536440) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 918841536836894748) (lf 9003056050843736145988) (lf 13355786375)) (node (lf 129205167055019) (lf 1134992876326813724) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412365) (lf 1004384090159480844) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 1098955282677628940) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 927848738104918074) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 11677728814) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 122607492530226) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 945837291111841812) (lf 2105591) (lf 2105591))) (node (node (lf 12416458901) (lf 8043483056850111528976) (lf 12416458901) (lf 12416458901)) (node (lf 532543) (lf 918829987938271278) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 122610311331932) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 8117414162626811232298) (lf 3227941) (lf 3227941))) (node (node (lf 270351) (lf 1080943082923016208) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 113257751412814) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 9002893888271801679880) (lf 7584210991) (lf 7584210991)) (node (lf 3473761) (lf 8117459206319666413624) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 9518817189505810874372) (lf 3457393) (lf 8560172059089269456956) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 100066027552796) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 131948912312404) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 8559955859918876213260) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885787659) (lf 13086916648) (lf 1098989367538319434) (lf 2885787659)) (node (lf 16174817455) (lf 1135007169977434152) (lf 16174817455) (lf 16174817455)) (node (lf 102158438002440724053245970) (lf 1004410478975811604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332411) (lf 765693305882492948) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956873) (lf 112163273048140) (lf 9731956873) (lf 9731956873)) (node (lf 8120705081) (lf 113262583201856) (lf 8120705081) (lf 8120705081)) (node (lf 121510733389981) (lf 1004411581171810364) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034753) (lf 9002812839971183280166) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 112159850332176) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 918839883542921280) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 666607517010395144) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 828760195219259442) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3441021) (lf 990895279363031100) (lf 1089541)) (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 122605479125012) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 7453313345080875483148) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 1597524) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322978) (lf 112155823800360) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 1004406082137194534) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889492541) (lf 7748461254658811691028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013756563) (lf 119859854393428) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 13825114190) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695248) (lf 122608700719172) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326211) (lf 9002857875967457067046) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 7527136352371890192400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 1135012667535917120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860044840) (lf 765686708812726280) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342663) (lf 9002920932959310135346) (lf 3342663) (lf 3342663)))) (node (node (node (lf 882786900221427845) (lf 981891930814890000) (lf 990899676335702084) (lf 882786900221427845)) (node (lf 57728185999399) (lf 927827293198991388) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 1004406080123928584) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131093) (lf 882782500026875916) (lf 8121131093) (lf 8121131093))) (node (node (lf 7526974222789667537028) (lf 107214061355054) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 958521) (lf 138546787287080) (lf 958521) (lf 958521)) (node (lf 104575551798932480008470554) (lf 1004418177033715754) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345000124) (lf 8117450179329202356244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237139) (lf 13087211616) (lf 1237139) (lf 1237139)) (node (lf 68723839311901) (lf 983126) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 122609640030288) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 1044926380263669798) (lf 3326229) (lf 3326229))) (node (node (lf 103914386137229) (lf 927820693847523344) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277897) (lf 981896875395989580) (lf 13356277897) (lf 13356277897)) (node (lf 1126030764498567338) (lf 9002839845076273135624) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490133) (lf 8117414170323392626744) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355901063) (lf 107212853379100) (lf 108858899562566) (lf 13355901063)) (node (lf 1053944578863022218) (lf 12885426216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 1004411577950584844) (lf 53331750412305) (lf 53331750412305)) (node (lf 135805928259766) (lf 990868891083964428) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13892706443) (lf 107214866743354) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 112162400469046) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 122607492759602) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 1098959680724140052) (lf 2056439) (lf 2056439))) (node (node (lf 1515669) (lf 9297861653864642740240) (lf 1515669) (lf 1515669)) (node (lf 1581247) (lf 864791190456238134) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 134155384815724) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 8560172049193664806954) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614215221262) (lf 1080943082923098128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 1080977167783477326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 990866690986868744) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 990893079265935416) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 8560181066288524214332) (lf 1335429)) (node (lf 6509830161) (lf 113260167282716) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921869) (lf 1080983764853276758) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194345) (lf 6936723446222775697420) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 138551552344104) (lf 120953527566416) (lf 5033517067)) (node (lf 16107700398) (lf 981886979388424232) (lf 16107700398) (lf 16107700398)) (node (lf 119860928987282) (lf 945860935041040404) (lf 119860928987282) (lf 119860928987282)) (node (lf 16980599019) (lf 7231925398996240449556) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 12885688384) (lf 12886417590) (lf 12886417590)) (node (lf 121510666272924) (lf 1004423675799896124) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 8117396146029278461990) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 119856431841296) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 927847082126590016) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 8117414167024857743410) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 1098981670956924988) (lf 4630585349)) (node (lf 10847144912192706764806) (lf 864776896805077020) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59929625468941) (lf 122609103093823) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 828739304498331660) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 14631329882) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107699) (lf 112158239719464) (lf 4094107699) (lf 4094107699)) (node (lf 12544308438262509879316) (lf 122606687223846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68726792364093) (lf 9002839851673342902292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 13087211604) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 131955220676686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450596896) (lf 122608834707526) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 8560172046994641551398) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 8043645186436697161744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878448541828) (lf 927853679867445324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957033582820) (lf 801715505831755784) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293515) (lf 97863783284786) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 107212853018652) (lf 8117513256112264724548) (lf 2617319431)) (node (lf 7046766601) (lf 85769960718364) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644899552838074382) (lf 122604673957896) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908754148) (lf 8117477196528920117260) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 918820095555379332) (lf 1135014320159031342) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852236821) (lf 8053850152) (lf 7852236821) (lf 7852236821)) (node (lf 138003542139083) (lf 1099000916034355242) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 891794095449096212) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 138551552344184) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 138553095848026) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 14966161488) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 9002812842170206535722) (lf 3490077) (lf 3490077))) (node (node (lf 6936696433977169445004) (lf 927820696129224720) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1908933) (lf 112158239883340) (lf 1908933) (lf 1908933)) (node (lf 13429734148749317144652) (lf 846751502105542664) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359067) (lf 7453367412465659838520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 89620667432988) (lf 9003002008747719229510) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 704552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418129) (lf 122604942622732) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926621024313) (lf 1098955282677858316) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7600842263877932630150) (lf 927847087293972544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1004410481391730744) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 8560280123490093989908) (lf 2023663) (lf 2023663))) (node (node (lf 1515657) (lf 864770297587630096) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 1080963973643943990) (lf 1581121) (lf 1581121)) (node (lf 827461) (lf 6936606350433440595976) (lf 827461) (lf 827461)) (node (lf 3309867) (lf 990885382684540970) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 9298239956233342550032) (lf 1564833) (lf 1564833)) (node (lf 129206509478091) (lf 9298140911126400680014) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194287) (lf 8117513223126915891208) (lf 16175194287) (lf 16175194287)) (node (lf 3178857) (lf 8117513249515194957880) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 8560199080687033729084) (lf 1335431)) (node (lf 12953329821) (lf 10469769244) (lf 12953329821) (lf 12953329821)) (node (lf 59929625469003) (lf 8053850198) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 747674511205515276) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 13087752250) (lf 134148204101712) (lf 13624254603)) (node (lf 16107700368) (lf 927847081589604392) (lf 16107700368) (lf 16107700368)) (node (lf 51132995625029) (lf 122605479493652) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 8560090972305744085012) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 981897981551394894) (lf 5570256915) (lf 5570256915)) (node (lf 103916399648939) (lf 113263388508236) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1099000917242314812) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7231970444888118886438) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 138548129792016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 981890277923520576) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 882803388868755506) (lf 3178821) (lf 3178821)))) (node (node (node (lf 172037) (lf 10939924496) (lf 9002902928456405270596) (lf 172037)) (node (lf 1035927981531652258) (lf 8043699236229295472668) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 860268901815189512) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867123) (lf 8560136003903971360780) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720907) (lf 16107044931) (lf 86321394720907) (lf 86321394720907)) (node (lf 499763) (lf 1080977167783411752) (lf 499763) (lf 499763)) (node (lf 12618104422856248672278) (lf 122606687453222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 846758099175309332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182981046450943836164) (lf 131954482479190) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 14630469716) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 122608834936902) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 9002902911963730853926) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 7600977371862391160848) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504854511682) (lf 981896874993287244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960523) (lf 7231952413996934955016) (lf 7449960523) (lf 7449960523)) (node (lf 3457359) (lf 990889781804892210) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 8560280149878373056580) (lf 4765048839)) (node (lf 1342130966965370923) (lf 9298140883638609985564) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 999912930287337614) (lf 122604674187272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16913440996) (lf 945832893065330700) (lf 16913440996) (lf 16913440996))) (node (node (lf 5301723147) (lf 981891933365026870) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 112161863598126) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 882810542271004722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 7748542319452104507412) (lf 1007727) (lf 1007727))) (node (node (lf 12416376969) (lf 7084252365015470014480) (lf 12416376969) (lf 12416376969)) (node (lf 1135012671898730652) (lf 16107110512) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 122609640243282) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 8117396148228301717546) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 79172890951696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127556637982856) (lf 113255469711438) (lf 127556637982856) (lf 127556637982856)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 8560172056890246201400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292932182020) (lf 1335336) (lf 111057922818122) (lf 1188972292932182020)) (node (lf 16040452267) (lf 983080) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 1004393986301149204) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872496543863466164280) (lf 7231871355800711905300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143082815497) (lf 105564055797824) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 1004418177973239864) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445859000902036996286) (lf 1098959680724369428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 79170608889872) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601568) (lf 8043645209526441345082) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 134155989721284) (lf 8559919828922833928200) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522863) (lf 8117513241818613563434) (lf 3522863) (lf 3522863))) (node (node (lf 1564827) (lf 864776894657396764) (lf 1564827) (lf 1564827)) (node (lf 129206375243915) (lf 119852807929940) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040911023) (lf 1044909887589253128) (lf 16040911023) (lf 16040911023)) (node (lf 3178861) (lf 9003002001051137835064) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p32791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3429291f708fe1f5c3ec8835105a1f843e8853303ca12fa8fdc70d09fa364c8fcc2130fda06c43acc79d0eb1475610c91d4a3ef061c349847f09a147d604591f3844205e28f8c69b066914de2908536a3df17cc2f88560a3db0dcc0a982f4a3d7062401651e9842613f48f3c5210e1a14cc8f2c67923c31f9440ec81f1039364e290821309fa14ca6bed1e11afa06ac0d68d709afb364c0d38d7ca3c716542db51e19b1235dc0d48dd8a3bf09ec13551dd883610d472e51db9df6418c25390a09e931b9c37786ca893318e424c4f3b9d123d242538f3aa3b3328c6b184a71a65475e763902d094e404a24cc1330931475629087150a66451c1bf51d3830611fc26751d1873a17342b051cf809243ea1dbc04b076d0cde1b88336a39b07c40fd8178a39707e41038178a393086c0fd81daa38f04a424d51c58dd21b428e1c529092947062ce85990dfd46fe10d8178a37b0e7c0948498a3771a6c19b513d8e2e44f28dcc719071946de1cf84988b5b161c02c85ad236b01f48d9c7fb0e771f7c39d51b182a60bea81fd03f2096113c82a51af844a165411f51ad81b609e28d5c21d06ae144c8d3433986e20ce28d4c3710d360ce28d3c18d03b946962e680a904dd468e381864b0d710ea61c883a8a33f023c1314e579cae467c725841b1cdd467e72b919f0832393a8d0c5690759467e20f8e579cb6395c2188e44a33b16f4047918104c6466e873873ea1bb0e542e190dd23294666210841d20c1465e01e9192a32b025c13151938ade0eba8c8c4350ade16f41c8808f007a098c3b983ae8f4f1f7c3d3474d8fbe1d328c7c6190c2e1bfa8c6c6c90cb11d3e3c7874e8d4f153c2a886a6951b167c546518b827a06c28c4c7190da1461e384837ca30b148438884790a69460e1c884270ade0eaa8c0c08f100545fe2b686b30bb545f61cd852b079145ee04b8260a2f303ac08a517784a6092478951758aea15c48345173a2e6414c2b9909ea2e715b42b79054893b04cc24e42e386d60b8a8b8c037075601e48b7c7370f4145161b39144a2db00dc1d5516b85ce2a328b4c09f080d459e23c846d137d1de641a8778841307dc1048114a2cb148429a81af22c71f8c8b0c82d0ea5450e33391428d2b1a5c34a8560a2bf13b459240d78b8a180a069c0d30026035a120c2250481457604f8408951b0894546515b9caa414c8a890409cab395420e841b1cc9395683f84351ca945662bc85b6a2af07ac08351558d3214443685153932a0a3457151518846106c72344618a5603d4230514f813e102a8a6cde11be610d46bd514ba296414c2198e64a29710c421b8e469cc3398484b8435209d45262908219228a14d48a3c7990fd31fac3f4514584320e028a1c36b0462179c13c81ed05c945063498187063944fe1b886a3227b17c437f41e18c7204cc15841df83be07c40f0511f8a86447c2ed513b8442045289cc249226f08b489ac07b22671d9439bc8270e6d44c6093876d8092073c0a2471f8e3e1db411a512f80b201f2896c0f9053144ae34d86fea2531c5c3655127a21a1d9a892c2570459448e35884370bb5200e018842f020202ea393c7a30c1a1c9c40185d6a243150c88fc7ff104a1fba88ec5bb0bad446e022811101a144662de85d6a22f1acc2ec5115819a06e40e2820ca2270c9410651118756176c887c7a3221b2064401510b8c0a0a623b9d10b0ee51ec63d8910b904a1e7a884c1a90179441e2bb822ca20b05940ac820ca20715cc02084b1075d44062ae8549076f10fc1db50ff8c6e1a94159475b842607bc299875b106a1f8287ec69909bd43ee04e80cc800f105400350f5873a43d22eec59505da01b412145d98bba14ec2ec50f982b6083287bc5bb083e176a87ac5cd01521022879c53d0b5543a604e827b04d9048e09281230419437e874876c88c3180423046d58a56180423246d38da61b9436a50c984524322003c0070006437a878c52b08c143be13d8298a1af435c3b950ed904a1ec2875c399076d1eae38f87aaa1d320943fb47b787321eda873c8250ee543960118144a1c71eb43d947f980061f2e2de82608e531ca43e54001800e00042c383c08e471c8c3fc50e1806200dc72347ad8e461eb286fc5bb07e143761f8872d0eed436e2ed90d98f62435e41287fe8f6f15f41db4775824e0512396c72d0f6d1dbe3b788270ee94356385867ca1a720943b650d18b1216b2867c129028943363f3874990221d22865c15702aa00b25b8c151029e00b2554c699031e137a546c07104851cce29483f508c10dfe1b3837e8e63179c23987110a46036c10b85350fc21f9c39987310fae1d2440784d3020e108c308465f824e0ac232cc65f0a921962541ca83061e0c041868a8c95072a0c5b8830315512a0e182831115052c16865833f160a2c1c2738b02a1972c4458a84e7162d4326093862f0561431e0f981fb03b943160c5818f0815430e8618fed086a3f5a861c423083a3f82860c1f503fa077285ec4ab093e3fe2720d0bd1c8210cc81750bd886a10c471e50bba17a430485d50b9a1720b2415c8f949c4b38941628e42a1830b3c15c8f9ca17b0b2485e50bf88fe242285dd0bb217b0b5415f8f90a1773e141628fd4a1733e2415f8fcaa16f01a4036820ca163012c85850b580920512859c035007e00ec6b850b188760eda857c21906f9) (ReplayFast.packedGroup 6 0x4aae1248f2ca55307a40d952a78a8e155c32d525584da09a42e69254a54b086c0ed52a38fa61f92950c3c708c54a7e34b826ea53b1c5c368529b9be2092c6d052998af2196a94bc7d90fc5133623f84cca52b0dfc0d987570f314a4e06e8106a523181414e528f80ea0f7a946c189031600b23aec7490eb91ef63ec87bca51706348d452898afa196a398c1870d261cc2943c6e70dde1b42942c0bd2507176c940c745100d49fe1f185ef08a549f634f833724f718cc37f52798bde09da93bc21f234d49d63918764a4e700f405e5247869e491a938c6f7051549be281926d8e0e14d2935c8170f2549460a19250a4771a640c7923aa45b086491648018e462002934c76b0f51499e8668536a4cb1de43a35263840605e2930c69307c6134a92fc0e308a9497635284e282fb05f40d8525b82a60be2915c5e52455496602480cea4af0dfc91981068ea31f5c3a8525583321382418c40d08891d663ac8830a4a7061c2695251828200b2927c595249b01941205157a2ae06ca925c5f70c3549262ca8240a48f1c241bf5245831e1382921c1d9248307f408a523f8d12134a91ec2571be548ee1fa84e0a473449c2ed523787ea118236dc3f50c2b066435284e08c1f185436d860ea46b022c08a52338e961e62918c71506fd48be8b181b2a45b1c541bf91470a6948ae06e8452a4531d240845227813e0352912c1b322c614d2911c1830d12488623f84d0a43f14d48ffc7e9102547f62f782788eab1d243aa51f78d1213428efc8170fc5474e8c291b1a19a04228d6c3ab23431e9c3af5199889611141fa8518a32f1fc43f0406380c2018c10651938e561d7a8c3c1ef0fe545ee2fa8462a2e317d430d516d81ba04228b2c1330c720aca8a8c011003a051288ac04922291d6e290875aa2230e44888473189d21cc28a5c66523f945261b991b0a287084c8b2513d872245c289cc30b2285448e01a9138a1d3148c8e945338e1a14ca86ec56d224542be1b391489cc3452c730483b8a5247fa41cc52323ed20de2119198906b10d48cb4833806e4682416c697227920ae04b90dc904f08948ef482586da46b240fc367230d20661c8919290230e448b647eb8b8645ea3efc41522a11f7611390e887030d9c1c0427786da09da29ac5210a690efe1c983be87870e4c1e142e586d60b9213cc36d04f10fc61ca83f085c30dac170479d86ce42ba1bec36706f90dee1b3837a86f30d9c1bc43ab87220eaa1d3c391074d0ebe1c883ae891f0e5c24743c187260f02246c3970919133e29184ce89a7148c26944538a4e114a266c52309991e6e3ce879a8eff1e743bf41ef8fd607ba3e7c7eb0f9d1d5e3f587568f831fac3e0478f8fd61f723a5c7eb0e95003e3c7800e8ed71e3c3b547458f1e1d1239ec78f0e791cae3ef872a8e871f7c3a1480f9022203a3dfc8110f7d1df6408877c8f9b207c3e647d3903e1f4a40bc82d10551f6641687d88f1720b43c547f1906a1fc23ebc8350fad1eee41a87ba8f1320d43c44781906a1e02404c809102d1f1640c87c48f6b20643da474190321d023e1c8270f851d8641287608e3b209438e47c7904a1f1a371c83b0dc51fd641b86e28fe720e437147f190661b8a2a1c7f30a851fbe3f885428ec31fbc2a1475f8fea150a0f7c76103dd1d763af81ee8e5f1d740f7400f8e5e003a395c72b001d1c96392800e8e431c84007471d8e3a003a3a9c2130a4214d43f1882d0ea606040d8882b0d161ae43f088350f120b1c18e521d809a43aa18ec3690639134629184d0897b149425e44bf8a4a12fa260c5250981115e293845688ab149c22a43ef872a0fba1f9c39507e50fb61ca83ec89230e5c248521b8a4214ca297c5210a5d14c62908530a41b089c90651678432459a8f8c37123e143f629490fca3730dbc8dc52198de247121dbc399076d474611391d0a3770dc48dd51ab819246aa8e3c39f238d45ae2cf916aa30b085c8c251458e2a45128cac5c3232945a61ce9168893b18e424e514f873a453a881c391220543fe11490fea2830da48a0515d873a4572880c04b22012aa62888aa885170dd414544658a561192134c22704d109b6113826c84d7089c13550b1873a42c226dc52909b510361ce840c880f0e742034405873a101232fc2290cbd117e295845e88bb14ac22e44638a56118a17bc37305ed0bee1b982fa85fb0dcc17e4495873e125219dc37106750cd61b8833486670dc41994243844a090a11fc225047d0916112824484df089c13742ad84520ab2158c2290561125e1cf8496847b089411e42f586e60bd217cc37305f10ad611482b4855f08a415742b384520aca138c22704e10f261cd83c888130e74204440b873a102a24dc39f09350e361b7838c8e6717d439944e38a52138a26fc52909bd137629484dc89c314a427050c5873a4312905c39b2415470e1cf91c2a34b089c8d241e1845207822eec2250bb9485e02687b6a42b06ec106521380820eb2908c5790b6e483e2a886568fab1fac3ea4783903e1e0a79dc18d03ad39fe73f8f3aa41b09f4050826ca41701c42cf83c8a41303c4076802c875b0e441d652078aa6008412051678a421c542994f3388e6459a742cb5f08da2ce224cc39f093139fe73f8e8509623cca73fc4a9094a39fa902c4fd23a9480e2549056a40312c42549058a3ff065c072820ca3fb)) (q (ReplayFast.packedGroup 6 0x4f562368d54a4d749ac35c53d3a68601fa9e8c7a90e7a44ba9e7c52927914f3631691c2a797075c28b53c98252125a9e3c39f09394f160e9851898df31bc9058c68a787022c14f53c189d6294a9dfc6a503320ce29dec5bb187f15bc61f53bb8a4213ec32485332773478433e512b8e2e44aa9dbd2b10b554ed609691b6a48307c492053b380be08d29d8c59526f94c9e0488421264d1e2e3fa878b06394ebe16282d91b094eb62ab826ea7570c7c8d253a98dee186a9d3c48f00160f0a890d12127254e961c1835ca74311f427293a0a7471a6426d53a189b613142108bbea73f09ec9cec26d2737153c12053998b9a102a9cbc56526da4e5693a822ca72710bc30685d6a72309ec120538f8122108c05d538d885e363a9c5c17502c608329c4c515031e14729c3c5150a3a4e160c784e2a69316ec3069348a7070b1474d53818ba216aa9bbc0910b764dda9bfc58700b20f029bec2e704854dee34d86cca6f3162411b537788460fc29bac43507554dce05380a90671436e04885bb0846436c1f8535d807600d46bc5353804603528e3c4d5238d320e387837d1a5a19f2099c13319054a56316865a99b3155c24a4c8784224a52641ccd9190e320a99fc121267d321e1b9836f05720c5c6434cd985860dcc1b782cd19b14cfe3138490a247106c2dd85da99b30c5c66c4d2d8f36208a66fc8230f360e0264bc7a90e9e04fa646c431103131e62a39352826704cc2bb85711a5904ce099933e98cb005401180d098c3006c0684c3f875e443c2eb4133a6e204cc63280f918fa044461f8c4980ae448a099c2cd191a4dc4624813318f23192099cc9701160b6466f80f9026631f46b08c61094e4d7264bc133192e337c65084a501f231f40888c3f26bb015c9ae4c4998fa09246248c65022230fa624cc4918f3337c16c8c7899bf0dc41b9932c989331f4124811106e60dbc18b8c48991b4dc41508c8d05b2337a9b8c37106e64b3a03bc0f900ed4dbe63e824704923122993c4c507e5449e89385d698fb1bf43768c7d264d4db62c391b38c1a16aa871c0bd09ee43da003c07b236616aa000c44f000e438c000536b8b0e16aa400c5650b0e18342d588010bad4da687183f0a6cf42d43bb874326514d963589110a6c7073c06a53618aae09c29afd16f07594d7601b83ad22de01ea9adc259006e4d663d4873d00f94d5e39d912ea6ab135424a53538aae195a698c2af055a154400e824499bf0dc41b98d31265a337a9a8c08f01754d3e39185aaa69b00dc9a5c05922654d2620a85d6a68f16f43b04c7da68231f29a2c5c307e144ce899807ca68744cc116534186e60dd48d7533f86ea0dbc14a533d8af6487299dc0970b860fca99cc09101794cde2be83b6a64f0dd41b7932683ef08140fb8178a66b18b432a413386e20dcc099863905694cce02590eaa66318142db532fa21a1752654c37106ea32a2996c62f055d4cae94080bca653023c05e50b5863633062de919e995b074485a4ca9813a09a2652c58700b20f0a63ecc7d1982329263ec37106ea0dbc16182b9057e31f46548cad02d60d6c0e7820905294c9e30d829699830dc41b982af259e18bc63e82d919814c96032823ca6470da434587f0a6431c4c92bc21524ad4c7e02183a724d349a4116531d88fe0f8c2779082a4f718dc93d531b9d5a0b647fa531989d61a24383821324de0d4496553178146026422252d7842e037496b8536a62b032410e81dc8753015c01b807d22de0ea2989c1990d4a137a966c7072599021e07280e7005902060c58189010e02040165311a4660e02987c1810d160c72986c66d05f94c2e38384eb0a694c2627483e308ce41ea949c21708de4a4a983c669029a0b92982c78b0fe94c0e2818acea3bf15dc1d646bba3be1aea980c213030613b4917d22f24354bfe97e8b5709da289297ec4eb0a06287297dc6650cf94be60c481d6a113395c41b9045086a4222096c131025a083297bc4ff0a0213a452f4bfb89fe140427c8a5893af2fec4f8846713ad2fee23a846b17f54bd61b8818d04194a8607985f525414bce0c68338a5e3063c1fd84e0a55b2f9c23789de985311bc5cd4bfd84da17e495649f5a5e230a44fa846f17f94bc6978847908e22fea978c9f108da275a977c60101ea118a975d2eb16bd4bb61bf878b0f254bae5ad847913394a2e1ab928aa463086491852538d26494a91dc50d24754ba60c691baa5cf18bc32d52c7830613cc8c55255a58e066492a8338a5cb07f49068338a2af083c3a5875722ad4b8e05a820f08ea49bc970d0cd020d1e1e0a6866903de1e1c171475d8eba041a96fc04501994b6e96d8193055908de02b8236a5b7078496d82aea5bb172c137478d8f1a06c296dc63709bd43fe37790ff05f14b660aa82f4a5af114c96ac7bf0fcd4b4e17a866b05654b461519140a59f049c15652cda4364b2e8ef86b8a5930e7c1ce84dca58f0ff40cb84e0a5870fd496152c58ca204f477d52c38dca1ba4960c4e103fa43c23aac1090eaa06c23c6c7570f194afe02480cc8ea7140c3a952bd8306134295dc1fd09c14ae639187eea56f02ec95ac7450f5105f613180570e561dda09cc13902f94ace3da8724a5631c8c3d0408383be43040ee8083022947ae2958463041a0f1c8f54083808e020c946527d86e249f2957c0e304b649e2956c5cd21e1) (ReplayFast.packedGroup 6 0x35242628d6b083616ec020811d10321e7c3d490ed0f8e1d3c1f9933f092204fc04b8ced0c3a06740d58cd31a360c7c1ad82af062a0b3468241038a521822033c06722f903f627286fb0dd614a46aa861b01fa0fb408183e71aba18261cf849d279a4f3c6768d6d058e32721f3cd6b012a34ac2b782d11a92106c4058489090e0f9c62e86090f731e7c1d346099ad60254695856f05a2352420d85bb072a43b41f8844f1a7a019c8be85810ec10f9e6b580951a5615bc1688d49083616ec1ca852b006e20443cf90ed07e2113c69e920b197a015c38e410381fa35ac04a8d2b0ade0b446a4841b0a5600241f38be317ca182457989cd227a022c62e40fd9ad60254695856f05a2352420d85bb10164c148a98d05193a4f3c6ae847f02da317401b881104a61e7c3d490ed0e7a0fcc004807c812b025408180fd09731bcc3758529087e145428b81d50d9903f637d86eb0c36355407e8d5d101612e423f82d11a92082c0fc852b0f722f8c607844f08e234f44fa89da8f731bec375861b1aaa03f46ae880b097211fc1688d49041607e43dc844f08da11bc69e89dd13eb0f3c08a47b9841607e42958be508f248d44e644b9820603f46ae80951ada35ac1688d490df6082c37581f90a5214ac1f684a9193a05b41e58d3d1aaa186c20a844f176a2fcc5fa843f08f204544e843ed8a5614a45f08c070df61bac6aa861b27ad040e07e8d5d012a35b46b582d11a921bcc37585291aca1b2c25084c50d62303207ec529012a35b49e78c9d073212741638cec812b44e431e82d11a920e544058c3b0df61bac28f852b07b231749ed8c9d2396047401982ff0796355430d8d3d097612e402c83ed0f721cf403c80f9020603f44fa800f0cfe025440e872e87db35541688d49079634f42278d6b082a16ec1f69377098a31d499b8d64a7b715f40b78d0525ce0ae467653d788da3022942c101089e27428fac5290a56101c20280230aae126a168c52905a2357429591f5081a008c24b51f585a235742ab91c285a34f5466985290a560b4463a9169013e35ac207843d087610342de8d651a56151c2ab856f093e47d464e8041075e1e8c88682d90bb635b43548656a3eb14ac29482d118ea45a421d809f081a10f46b28d2b093e35ac2b785570a8e4f5466985bd1aaa103c0b68c5d006e460c3d1910d23ea1aa42ed51f59ad647d493c86b10cba35b293cc52914b230342768c12a3eb073c32e9278971b14a428c42d1a7aa334c04782d1193a35ac2de86f3040214a42b8803b23ea0ce49eb93db0d522e3428b840f087244446954b8d8d5235ac0ce8513171a4a129edcd6b27ae346c01d85290a2a1464207819d02824d9c93c8c1919d94f5e68d8d6b015a1bcc37581f90402359436881dd0d6e06b451252799a360b546b651f585a232746b5852923ea103c21b8d6503a6145a8fac03b05a232746b5857127aa334c04785bd23ea06740e980bd1aca1d1440385db21ba1aa432c8d6ca3eb0b4464e8d6b0ae24f5466985bd24f21cfc3a290e7100e33042ed831923e94f56294852b25a302a42e6840ca4f300ec1688c9d26a205b462e81011aa947d6354835f0706341416782b91ada33b4881c127183318bc15942d19ad60b445ff8c191a55306e21c8ba6983304dc056820b03f208041ec8ba718ba10e46b281d91aaa04542518c158202258a5ffc039023a0e5c2538c9710690b46294819d0352069c6b28d1b05a235b45f5c6c90a310b460d48d65033a14a428b81a71a3606a46b2840f087234ac6aa910305a20b1c3d48d0519da1d140bb8c5d23024eac6694bc98d5214625d9c01b01992e3629485150a2e35ac37986eb171a34ac5d38d49084631d40ea93370d992e9e294852b080e1014009854721d52e365d9841b1a912cc618f835c956314a49e34a5b863e0d6a4f3c433075d278e317865c9387038c93c480b9016341437d86eb0a524f544e18d6513c6305427789e71795278e6b285290a5613e427384fd17922fac52d8ab10192278c2378d5495633594273852909fa296c5ff8c1b03f208040ee8359174e0c3c60c49c393861bec37589e78c3635544f393d71695279e29593db27ba2fbc598846f13cd270e9ea880b040e14a428a8517156234ac6aa89c323ea1bcc37581d3242e1b32558d2d10a52145c68286eb03f207440e98c75071a35ac21a8b8d061a2ac29eacc010a562f7c8ff93d518054f7e10988150a694c160b792d1a2a632725ffc52909d613ec5ff4c1b8a5230142738c1a9017202c8ffc6fb0dd6186a5d9c5290a5645a463a84351ad5270e2958bb313ca270c23389ce976714ac8ff846f08ea2eca8ffc52b17da11ac5e551538962129c6b69139a79a35725a7c07901721ce63a087389663082c0fc923495e71c4423c9185102b47fc309480d8d264c14968480b85fe30ec28f85290a562d345a58b4916621c442f2846d0c262034409880b102a1e0c3f487c10ef21e6c8a28b13062a29dc5798b4f0cce44e43f8915301ba46142648452a7bb082c0fc852b08da11e491a89cea7b7082c0fc852b17da3074238923513c94f5e6aa840f0a564f5c6b2843f087a35ac6958d490ade4f742368479139e022c9ed83dea7bb14ac5f7846f089e279c69e808b27b7482c62e8cbd27b3015c89e53d7982e139c601852b08da2f7a60bc5290a56305460b846d17d5))) (q (q (ReplayFast.packedGroup 6 0x15ac11687690e76123403e44bb8ad608b2246c52b00b2015c245cd3f241632fa244c1d30a522faa210c38306c90fbe17c823c87db0954125873887cb086438a8381228e459a07ed2b5075500360018c93001a03f46478569007a10741d5879f21da32542279377193d040e1c1829e81ff14a41f686c90a2903f61ca8003023e1bec37585290a56325420b844f01fa327c30d85650b7618349bb8bf517de1ecc876872d07621c8c3ff875f17ca16a42e9861d090e190435491c30caa3bd207ecc9501fa0f6462040fd815a082c0fc852b00ea040408a89be801b324c0018c91001a03f46478c9f0a56482c63f83cf1882015c1288031020632640488395023e15942dd80ff0fee46cc64a40ff8e3a122c3b040fd992600341ca8003023e15a401e841d07561e9c64f85bb01fe1d7c354861d2386326424280fc81ff1e8c886841d0ad216ec2e9860d192903f60058c930006107401e8569075e1e7c876809107e21ea43a283a1015a1bec37585290c363254222860d0a3630ec5ea400d9922003464783cf188202b400186fb04161bac0fc8529192a045464f861b020218344f5400d800602442b4803d083a0eac3cf90ed01fa0fca005c0030a5612240058c9b1926328c2b3800d191e00f425589e70f521cf407f8c9124160f4c63f8c4100ae094403e40ff9946326c64784ab0ace00f44f3879f21da108404880ad03f208040ec80ff07de113c64a40ff823e12ac2b3803d13ce1e94404879f0f560e54617851f0a5213142648c99073e1274642862101fe19c433987610b7e0f943f987d5091a12f425f805d078112362958bed09da291a08fc52b0b12161c63f920b192103fe31086530d62327a06fc0df18150036006800281bf30442768a56801b003464c84c501bd03f62dd8c9e81bf3254056820b03f214a429583cb07b2324462081152509003604883950a52470c24b8551022e00741ec917d1882324464a8031089e016439087ad26fd002e24480ad041607e4294852b0f92002c9e7800d07960f6408a80df1a9e34e462c844f020227344e984e713a1037e24487c90016003406f84a11ab202b410581f907960f646a0811518c6113c08080fc81bf12243e4800d098a2ef43e48489001600349e780ad0006082c0fc85290a5605bc0b683cb022a037c6b18c631ab23504262928481bf14a4295867519fe33f467c84a1098a113c5f0400d80063534006867502de33ea006cd4d279e351425080ad041607e42958c111a8605b408a92ac80171f242448003279e2f341c88569007a10cc005800d1a8a353424f861f075e1e7c3b080b98a5616242c38cb5241634d2006c433007a000c2b48391279e14ac04880b91ac6003425588330f521cf412b912f1a72482c1d48cb8817310cc01e849f264e1ec41d7400d800615a49e78d6318b212ac1e983af1a721e7c87683f1089e353a005d3cf001635142dd8d5e8017150429e87c909122f34219803d000615a4056851f0a56127c1d7879f0f8e2f4461b8d4d02da315405c933f091a1244006800b023e037c07f8cb508af482c1ef40ff8f3e434c219803d04a24de411a80ff26b6038c3c340df8a5214ac5da40b9886600f42b4849f075e1e7c3d5852b01724dfc69a920b196a09441d440b9986e10cc24f851f017202b42218bc0817317a42638691086600f42b4849f075e1e9440487a90e8a1e7c3e387ab0a8213ac32986710ce61fc43f987e10f8202e422b852d0976317205cc1e701be02e429b452d8f8207bc296845298bb150429e93a6817310cc01e84ed01712ed62218bb49877067405cc46f01712f4624485bb17a235ba606c46f01ba085c933810897a312243e48bcd093e13142948c0b0b76000c33a816f1a0d2f360018d231a662f3433a816f19ed182629585890b0e0696658920b1a4103fe0d280ff0c1202e25e6cd33279e349c25084c5177b14a460549f584ae44ba4e7c52b1986482c6a047c99a8e30349e78d5b00061bec37585291ace108c6a8861b0c1a2f445e6847f17851ed665d920b1a751226056800313ea30ec3e487b51a52110c20e803d000615a49e68d5b01220e54294852b18ba2ef45df8bb1075e121c24483e50f3e1c743b08051077a273a62ec41d279a356c2948b2508fe2c8a3dac7c9279a1bcc2108c5d18ea15a401e8c9d07561e8c3da8d5e993b127c9d04c7588424f342948d27098a2c9262ec0ad08851f269e68d451a8e348c24f8433015a112459047b58f6a1d043e44c3ba42e3036056844693eb4f3405681f90402326c64981d9193213142948b3f143a13f45a847c9a21a1f224e7c58122fa34ea405c12705651f2604885bb07e6024487147399a220afc65a8cfb19ca1cbe17390c88e534ca495a88188c131ce403d43eda66e07e41008529242e4f2a1f3c101089e03f44e642d180be16341e041038a52125c8e1801d0aa245f207ec5290a56273c23f89d0812b478434040058fa61cba001c2d11a9235ac2dd80951a56106c07e8d6502063574262849f00060f9c6b6861f0922003400283f30f622062001c41b0b761f2439487b50f4a0fcc001881887cf0f9c64e80951a5603f46b281031aba127c1688d49098a35ac2b7841b0b76010c40c879f0f4643b43e3910d07e64cfc04b8ced19a618bc09382b3063e346c35b85da87cf025469580fd1aca040c6ae849f05a2) (ReplayFast.packedGroup 6 0x310a4f5c3ef024e002c40482cf13a227ac6598d0f14af0b9c523c383062d27ae295920b0eda32ba4e8c52b19f2482c65548098a5631ba3fbc03522651f2686987348f4b092c12b8c428f0f02741364755a79e05bc67f82b9059233a48988d148ca7194c15c82c919b9194e67a82bf19b519065f084fb17ed16a66a384111aa1168e0b683de87df0fbc64f454385ce0aba1f7c0030ad6002c63385290a56194c1f78ca30a86324c8b48727081e10f46478c9b00864d922a1c3ef000615ac0058c67192a194c08f8ca30b460e542a1910d0fde1c8c20a860d0b52174c32086b1191e12e464d43ef8ca60fba39cc5290a56027c20646538b7616f464993d519010fbe1f7800b18ce000c37d86eb0a5214ac3298c8f266e326c3938c93098a186c64a860d17ea113c1e58c908e4f14a4295843b22d1194e2b585290a56010c3298c9322d2103c64a86918e4e0eaa329c56b0086106c1d587a3221a4d2464a46418a861d7c88687a70ba619241d345a38a52187c3108c99278e3212263c25910224ac48d9448d8aca4d1a245c46f16750fbe9e68c98877f13dc2818c06835b162488f400b8016000c32081ad193e0fbc1df93cf1abd0fbe29585890b0e122a1dfc03b077e317c246825709921da439d807b0202355a1dfc5290a5615ac2d183ef0b72101420787ab0076131c11687690eca1d0c3d3872326a20eac2d58d2f079e355c69f847108f20efc5f9847f17c5131e12a84c68b4700ec2b58763045a132412a8c5f098f05ac68343ef872e439c3b0919f0c4e187c18c8cef220635ba0d6c641000615ac2de81ad023e131c64c8c9500061bec375861b07dd131e0d686410016000c1ce80ad0df61bac0fc82010a5212748fa8c85081e168c6478439192a326c0ec860d0c36131c51045a3823e00ec2b58391075616f43cf90e70ec20a9c66043ef872e14a43069121169a121c5a941ad8c82002c1f785290a5610142a784070036000c37d86eb0c3606b421b842f086a354460d8d24835b16f401d856b0a52194c3b487670e86443499493930bb606740d686a90a36168c68946538b7a00ec2b5822d0992095412586912726194a348c08f0ffe439c13082730482310c0b58caa87df19042de803b000615ac20783ef033a4ca43a28743100e1da49c9822d09920954329cc5702d633f21f7c40f0c8216f4005803b000615ac32983ef26521cfc3a2874321ce201c3b48cc12726176c11683190d5209546898cfd07060d7a1f7c00b07de19022d1c5bd011e00ec2b58d510d221ffc402880721ce1d0c3b5826126a2168c11646918b7a14a42ed84f70a06142460345a384e603e412a8cfd07060a721f7c653081e16f4047803b000615ac39c83ef08722e3435485db0b7e201411684c90f4e09541d585a287df103c2de856b07de4e4c2ed86911aa10fbe2de808f007615ac37982070dd61be43ff880721ce1dac6608261045a132418c827304aa092c1ad836307061b2c6558c4b220601941f747398de61bac29487390da2345c3488b5d09da2d5a39cc40f0872344c68693930e5b443c1d546918a5213dc97e8b508ca7103c9ea86f304020cf419c803b00061bec375861b035a288416a93670c1a35648818ce6835b16f42b58529035a194c9c985db17923542329c7ff21ce0d14660464180164f5400186fb0de61bac1008c8119aa1a4432083391992186c666860d14420d145844641a7aa00ec66a80030d221ce43208cd10e5a15ac37d86eb0c36333430687550bb2201c3b586528eab14a427b850318491906001856b27aa4f3c2448ccf19ae1d5421c8ccb094a4c7c12a82570c82331a3aac5290a2d1ce6294840f086e145c668472d807615ac9ea85290a561ce43b487670e86443405e808d081a16e43964739807615ac329c22d04aa194c663472da7aa1ce2348c03b0ad64f54294852b033a1cb40e9869119a2331c21b8255045a1da43b38743221a02f4046840d0b721ce69c98ccc8e5b4f5437982010672332416a82bf19ae440c6624691833a00ec2b593d50a5214ac0e98cd1086e194c3b487670e86443405e808d081a16e42a385570bb64374354865d19ad194e01d84c90c8305ac62245a398a205ac67b44c78a522d642768b5287db113c16840b9a56a02f2006c20f0ea9002e1f6800b001a131c05c84230b7602441ca803b000615949e785bf045a095412586410b4619cc329816b19fd19ce2b28d59139e19c69a4844f0ffe43b49bb46538c3e0b5432945a3884616ec2b285870b46175c40287a7075618241e7816b19f1194e2b28529223e448435493c51a2519062648565279e14a42958c5918c6310c30f82d52416313c62981d30b0e1464354911e87db002c00684c70172108c2dd80910076000c2b283ed0b7f14a43b487670e8616fa1f6c4c7000600ec26484890172108c9e786fb0dd6186c29686eb03f205ac1c693c2817300ec00184c70aca190424480b907da08b205cc0030ed21e9c05c8c550ca60f6469146538aca4dd205cc7650e4602e42b282570ca5190600180b90aca190462a825709921d943918653a366350a320c16b1a9a0b3c67d45bfa21a02f42ed819d179115062c4805704a208d2296c56518aa316462b80910b7618349a487ff100a43b43a1937707e64e3c2378c0f08fe3072263c03b098d13262b59124898f05b462f800304ae)) (q (ReplayFast.packedGroup 6 0xfbc24e8a5702ee095c29fc2c3188d12762d0805d02de0fbc296825702ee019e1698c4e80bb168409d8c6b001600e409f856901fe0eb43d1910d0f521d143cf90e7093a0474619852d001e0e4c033851f04ae0b4c6258cf51a0e10d41618cdb0a7e331c24685bd011e46449a893290c4618942eb82610e3a06040d1860b0c0e036c02e91868a7f09ec18f924d0a9e09aa296c13b0ad21684021853f18d614b4005453f808615a42d0816f07de14b607f848e893b04ec9e6800f18e214b467f85a1093a002a296c5a107d70b34005413b82760fac166813b07d6003c9e68cff093b0b0c1e18ce887d716843aa83ee827716841f5813b07de05bc68382b9059233bc8988d1c82770fac00785a10276095c12a849d1a0d04ee09f8569008203fc1d6800f059a0b0c9e88d0719de04ec62f44b98e1a4c021f5c5a107d605bc1f7800f093a04fc020856901fe0eb43d4873d13e90f0e37982010c5e0b9c3e382b1055e0e0c00e83c2893b05dc0b783ef05a60b0c6278a57188d0fae1f58255090f1bec375852b0b42095c625811102da186c67e83ef0c1a03fc5f28c0f08de27721f5c13f0ad216841f5848707de0104247d2690759121e1d083b90b42168a1f5c5a101fe127c1f7804907d6340415c82c919d614fc68b43eb809212240e887750ca5003e2d0800f07de0fac66182cf02de32aa1f5c2070df205bc65582fb05723092007c13f01fe003c658856900860eb43d4873d059a32ac0bb8c430f4a44ba007c49d1972123c07f813f07b2310c65b803307d632d40078565197d0fae65b8c43026e082c0fc820118361c9c65d81d918d204540d48c14801f01641c980670a5214ac2278bdf17c24dfc24387af0f5a003c1f587ee893b14a41cf849d194e4f341638cc2891f14a408e811b19724f1c6534481a66e12e209dc6f304020194173937d062e08f42a882af070604ea1f4c3d902ee33da1e1c23d027709ec19c40ff81fe04ec16983c3279a12b42538d5b231a34521e1d3cd1a4e3434251918d1a5106962348abc827703fc09d82d91a6504ee07f81370a5212c48ec839f093a131a07fc13f01fe15248e1857d0b7e12e460d813b0952069207fc3d901fd06966a68c7b0ce635ba09dc56b18e235146a786711abd03fe1d08137027e06941db8c1b216603fc9e6813b05b2318a07fc1372166306c37d86eb0b420f0c62c8c3d0952318c07f840f0c3614b462f43c3826e42cc60d83a102770164272839300ce15ac12b912f0b5a1cd439e87ab0ffa4dfc1e185ab0cca1c2c16c82d3059a04ec33e871d10421f3c25984810ec20fa46a6918d1a21069624781a5094631646a7856b04ae00d402c807d0e7a1ff49b68d5e834b316c6a8856b04ae069439e87fd26da359a2dfc5bf1ad212a46ad45bf895e128c6b1448f873214a424e93cd091e12bc263c2c319e5123e6b482c519d5069662d8033225d04fe2d0813f07de06949e78bb4834b168409f81a5139e0b1416a89eb091d06961cb813f098e168400588090e9a069439391ff0796182459d803504ae15ac2948d3f0b7e34d469b84c50c1a30223a6c13f098e182459d82570ad6019c29588330f421c8c3a6920b1a7e46cc69b474d8c122cec12b856b00ce32fc8d98cb6834b14ac0d2453f839e1dd2263c5a1001620241f7856b0c122cec03385290a564f3c5da853f24161d34690849f1a7634fc0b781d113a2145c20784c71a6d1d362d0800b10120fbc9e78bb50a5615ac29f920b0e9a0e5c3048b3b006a095c03383a10e4e16fc69f8d3523fe131469b85bb182e46cc24092b88e9b273c25084a51a7612e4690453f8b420fbc9e78bb5001620243048b3b00ce14a429f8cb1093e32ec65f816f03a2274428b840f098e32da29fc3cb196504fe3048b3b006a095c2b5852b027e14fc5da84a9094e128c4e785bf24160f2c65845bf9a4234ec07f93371836103c4048d351a7e08b404885bb0b7d14fe294839f093a4f3424782c5139d04fe3048b3b17ee0b6416982cd0586273c4e8848f0c5e14fc3a78383231a1f1c65f8cbb027e182459d81a1806a132209fc03504ae15ac033851f0ed21d943a6873b0e4604fc03f807d2366083c0d481a100aa014c3ae47c785ce0c5a3a7c52b179918261e98d370c121bec37585a10c3614ac5ac8b3708de022c4cd460987a6183469f453f8a52045c08e849b1769047e0e792be80cf16842c085890b0e047c59d80670a7e0fbc304848f057205ac4e846098b0216242c3811f1676019c29f8609183a2742304c06717d514fe2c48587023e2cec2c08cb305860b342478bd113a1124617382b1003a4df208fc5a1171a2fbc2c38589023e0b644e7448f8a562ef208fc5870b122e340b7811f1816182401b8bf70b0a14e429f851f279a2ed4253811d075a1e7c3d487c70e9e1cf42478491027e060c12b807f00fa083c02a8053000a13025c6c5870b12081c37c852b0b42274416789cf171a0fbc15c8c1d24160bec612d0c9194d2e3603a8b8c9817161c2c483cb181627441668c1d8b0e16242d0800b07de202415c82c919c644c46874c0b8b422fbc1e585870b120b644e7857d0cb618bc1618ce297ef14ac61a920b18612fbe0b783ee97d732cc5e8c06526f92f36687920b195d2f263d1910d0ba52ef6671920b194d2ed62958cb9241634e25c6c13723952cee2958c532416) (q (ReplayFast.packedGroup 6 0x4ac62a885570c05149e2938c250d264ac297ed2e705f130be2338c2e94230d2c19f8a1082af0be417b8157048131be19a8c6f066d4bc60ca826ca58b1bc437b82ab258a0bf20d8c50903614b5e0c0834523154b160fd833aa573089411482f6a56b478433f51a3a346486a958c7d90fe9163e2c785b68f1b30241a481810f19188e2fe8622a50b1c0c324867ca4ff0d44509526f83320d82934c64f027a02d470952678c9e4ee2930c8c3118a158245dc8b91176158236cc1c101a91a0e1848cca8cff1a0c36c867ea4ab063c0ec524786861a2c91ac6490d71489e07b820ca3871c3432784f92385488e32891ff827a12da8fcc64f0c962b3a8fac4f909f62cb28d1c7e50fc6207440b867d0dba468a8e5c0a104d92f768db84e28f7b193c5ee4759984a1ef461741b18d721d640d851c3a77214ba8d9c47f2125461e28986d096d3063c28784e0934b144492249a39346119c4d24b678cce0dae291836a96cb2d945b3846b16d12d96237847516c945f63868536a2a7008c00e80f69acb0d446b24bdf88ea2f7a406c14d097d1aee281890306a21aea1b5c36b101944e68fc8534a26b11e42368990a2670d5415951318e0e13ec90d512b8a060d3c66a473783f60bf2390c7370e41449627084db032646da891c7110a6d44865a384ff1641444601a93d2a18704bc1064e2fa18638dc716841b1c5d43a61a58cd4893b15342a5849ca1c706640c8849aa1bf00d40d0805922691c7e38f87629d33010c74c50dda65e1d9a859c7ff100e439c3b587f9045934462c693b28f9304bc68845418f921502857c211069e207a74cd26910f535b62368a7a83c7119c55a41b7a75e365c1618dba836b06d40f181b69ad704f48fd4d658a06240c8b181b69abf11c453947538e0e1d4a6aec1d506c9334e669909a9aab13942254d4980da090a681c09b1a0534fe0ea84409a7b11040684d378a1a1b2a69ac199067534ae03882409a4b45bc03f4d238b1215044f7d0df0b5527564ea89ef08ce271a690c37d1a3b34b43404d1b8c964ee429b4d138332063c1b14d1186420aca687c13d030647ea3e7ced10f9e3bf2682c7030c9619f25d9c0111765340e0df80cc8edf443c40c42358ede08d2411c09b037e0352172c81b10461e043cd82e503ca0df2677c32504dd33b60ea80d299ab459c8a3879c99a73fcc33a909e999f2d1c3258b44999b008c0664095812a14da665c6670d01331601b8cc4999311bc59b4cc580f645bc4084cbfa3c214da65ec43d22b932e62368b0e961732e41a6833f161532e657e8347163932de5378a81068629b265ac09d01a132ce328864f16c532c6834908f083a39da657c03700ae15043e4807a995701140684ca7843a075a64fc2730f0d327609782b099274edc1d54c81950227e41a78a6e98eb006c1364c6f814a09b2634c13d2285319e2a4854505ce4df400e82b498bf4f349da4c5d8ade4442243c4e7090d315e2b291b298ab1c0c9dd4c5388364ef2628c46f25ad312e3529254988b14249624753868e1d4a3aac12f0ea919ce10986728c17085c30543e989da0fa2621c11125bd30ee01d822c986f0dc489549e7807a279a61ac56526d930ce2b79122986315949a44c2f81c649fa612c18724c130762799222982f13cc87445338a4214ca43dc57710f5305612893789817010c9ae4c0986924c3a5fbc50f25e12aa610892469207084c9374835872220d2419c39110651e7638a879c91e703ac8bd48e38a522aa2007c00f197921ee02183aa90c3238c43088f3068221ea430c343069e2182471c8e312060d244324bf586ba2fae1b2818d06752f962b4881097c3012c21d922697bf2ab42378ab28f97023c3e54bd189aa102a5e6c1230289020e10e8082977b0fe4077845e976b163c2c886fe971b16549c84b3b8cce0b8a4fac53525aa11524f5c18f09bd27760fd81f303b127462e2840c939f01ac1064809843a039c10647cf895612c477b47af8f5e0b0c16c8fb88f5f4e0c77747a58f4a0b141618eda8f4b3a6416c8fa88f4331f412582471a051d5610081ff0e9f49ec159474d8a5603ac106467389da486a338c6710862106c80e4671a01a107c80346259dd20b6484c46238bf21582305c0db08f24b848c246098e2a42ba303c0a709b2102a2dfc09d04dd16b637486f10d9514fe10e80c922f114b610f838c89931794579449d96e205e21f4c18307d1121e41c92970a610fae10981b087d3084c0d943c38e1a4bea07fc7ed0f364512033cd67085e354202ec05d01fe34bc02e80ff00ce349209fc1cf239d019e02e80ff00ce04fc294852b0b420f0c0058c6d272e0004691873922d216e420788008787017407f800f059a33dc16183c319c103fe09f80ff00ce00d49a584c881ff15f41ec93cd027e14a429585a118b203fc0058c3d076e1c9c8ff8c5f18b6315462b860d089e13145fa40ff87b204fc07f8c570b42317c8ff860d18ae082c0fc852b17ca303c227846f18aa2774393811482772aec564846d1595019e02e800f04aa04ec03383e907b2095c62583830f8e14fa1f4c25504ae0fa4628413b8b42002c1f7816f18d6121c683406780ba095c03383d905a6343202ec05d0276168424e852d07d616b4166805c8b5b05b41f7452d827e15a401b934d04590fae2d083eb1879127612a805d801e1684296805d02de) (ReplayFast.packedGroup 6 0x43142ab855b0cde432c8f550c5a18a453c10688e30c62516e0a9866ea8af1c5c41686ff0d32453a099c0ad0dea04cc0e881cf0da11ca621a87288b37166c37f51f9a3f2515aa2cc14302820dd4904820d031649423e7d44524021f3aa2bcacd0ca22b6aa2ac225051549c68d2828aa15349c417e437f842a0dfa851d08d21521314851545389e211fc8505451a622041aa27c15302f151363d3887aa897085433f4d2d9a5a4beaa24c39d07321102a23cb11067e2c0a696cd2d06f551165569066a64311c499054439a3a0e02a1dc5c908090c762df943b04dd0b8e3ca87910f061e2418e82e2a8831bc4372861aa87f16cc2da8694a87b168430d405d80ba000aa1dc0a503b94f7e38893de97030d0c4fe4b7d94662df41a48b9c952327fc5558349152128a65148b80a8732b4c56c84f7140d507627e941ca297139c8a547858e1a1e125d5c70b1755497e2f7925ea7f715c461d49a58d322692695c59f1a552fde3508bf6a5d30d5c974515b8c0217d414b4e45a7f6448a20bd15b1c8a105aa1bcff104963c5271bce37286b50d4213842f1c5950d671884351fb138de7f98fe1085238daa19d10f074d50c620a8fd6a85f063c98a542d88661094718542b95e208c4570542988e611a44905427963e2c9c2368b28a7eb24fc4a3847f1269412658693f51429105ea13841708524122a13ce4f0822396a9d9c24b1cc5487e0af820c973f2e8451a84ed173d3d6e0329192980f13d42808c069adb35b453e4e4989523922556d0a3094e3bf20f1cf31049641420d2c1e3155a11cc0d24f4b88ce4a6a5bcc36927652a5e0c18181152d2dbe5b7830706262de26d1cda304ae09247a545998b3208fa7a7cf11049236f26ffc711243e18426bfc5bb0b7a3d6a6b9cd7f049e35ca6d3cf4f1bfe093c6d34f4f84b209347a74caf9b9a3c6c7f08caf20015096a128253048e369aa12cdcd04923c6a55fcf45049237ca0f1cabf03c62b526b6cd6d14e539163ef842f084e3912556cab308da2ab28cdd18123361f2aa11d4231e9e09246ff542384ae092c6d352f1a5e22c5a5b7cbad06162dba1d7c4ab075d508658883e516814d1604b93449b47368c1258dfaa83f092470e541d89ce2812a0dc25304923c72a0ccd73049635faa0bcb43168211b4597541597862f042368bb0a827092473f541196e247ca757cea71d6e1294757540f86260c2c5764ff98d9a4cdc3684f198ad642b26d2cf191ff209541238da49ff33fe46e54f1984a6095c1248f18a6a715ac2b8857720c9464e2cc82409ff3092c6cd4caf84a232ba6f3cde70962129c7fc4de79fc612a47ed4de38086317202fc05f012e464a6c5cde31b1636442528d969bc7378c25884a71bf1378e6f384a91bc533162138cc49b6300549a94d999b62092c6cc4f2b9e56376c1258d9c9e57092412b8f2aa7ef0d049fb54099b425022a06ca7b23aa29baa05d40b04b209347a1540b9fe2094478a4da184a63682a04cf1504923712a03cff11e2a09446e254058bf2453c5c1529ba8064a6a6d0c2471b413c1e12b82491e0d500e12b82491e85035e22c80d69a4b204401b8d249f7b08a47de5401807e362a03fc03500fd4a0e2de808f250602ea9ffc56f22e93cf602c80571e794ff61a088eea7f71c4440a53f98ef2270a9fbc181190d4fd61a08afe8cff1c3c33f8380a7e704b424b53f18cca34829f7c017004a03529f6cef1094a3b3a9f5c71307014fa62bb8e98a28f086438a8537228e48c2978ca1f06822c1a80ed1f125e246ea5c4c1f3040604525c3c6650979299e53384250826401a533d01d08224032514ca6706860d3c5144a67970e0d045324a2d94ce0d0c1a78a2c94cf299c1a08b88993b0ce464e8334a7cf18f48f44d1b8e1a346a65fc70d197e0f0a912d3e5137902ae0fd820301562dc259dcb3b063b07a418e5089842e489272bc64909f64b3241bce57211220dc21b84332091489605a8501244919fe696867ea7cb4f944af8349135528ee1a283471475430e7e38fd308363f223c2c70f21851df63be87848a4f13bc29353e586860d3c4ae4bf988d62fe29f1cd2d25f54f861698eee96ff1a245bf53dd9d4a0b0c7c253db843214da7decfbd00590256386866501294f5e10893d6a6874d0c03e53d7869634829e9c3c700e54f461088d20a1871c0c5d74fbd8dfa1bec09590c29def3bdc1618fbca7971c3c1be4b81946e2e041a48baea78b0afc7dc53bd9f2a0b1481353bb8b2e0f22769c41d1da54ee631782b0970703ac22f4a2b94562e0c1a28a3897571c343878baa9a431c3c69053b781ce01ca89bc035226d2dde332866716ed180e2a28602a76b3b74776841b1d954ece3328526945f0cfc1a5834d145d180e2a38602998b15bc66253af97422ebc6228a3694570d2c19f8a2aa74317142044bdf81360264106497b97be4e844bd53a780960332889c6fd0df64d248e59112a743119c4bc53938022004c07b5391802205129c7c12f06420ab29c1c5c704d94de62808aaea6db0f241ef5367814a08329b2c4fd19a935961098d648eb705343ad535d837203529a6c011003603528d1c64b0e1a468a3adc4ed03061d6a9a5c39f262625229a4c5c704d54d1e1ec8440a67f1bc437486cca28714048a1532f9a5a1e72993c22905f94c3e1a592c6a60b0cfc5365301a77e145a874c30f21d1))))) (q (q (q (ReplayFast.packedGroup 6 0x2c423e8f849d3b15f432e4e999d5e46dc058ce99007210bc74e83cb1f623e940d08397023a01646b3876301621c72757ce99081e155c2a490eb00263aba7c2cfb31f562f447d84eaf885e108c2078e9d1f56068420483cb0ec611347d287ab26fd3a761eb8fb49d3310bc1ec8db69d2b18b473bc4d5093539be16282d505b23a52727ce4f05860b4c7ce4e4f9d8e0afc7514de7a46604122edc5db21ae46520d9c181069206ca6b4c71906b2461a6b3c25721bd289e5178a3b144d279e25589e68fb70a8c7c247bfa4f60ad20f3c3e30d26061c61284d30fb6079c3df8452924f0a0412048f9824605140ae9214863b431c860821b25ea0c72445c8f911160c4c493410b84f64e6c3ee4105820a079c0854d5b81ba4c826a8c4e907c6134e29a929709a51d6e386875a9a8f1a6c8c44d3b88ea4222694c545241d345e11f823d0a9e31d2682c3470f01340613480a126cd33ae189914499a3179c38891eb08f22052639cde71d5d299e6398e771ca2109c73347bda8be19443de467194ce19c48124cbb8732105a64dc42d0856393a639cc73085210d484f4c73a0d210bc82a4915922a10a421a909a922b4194217905092271bdc7ad82fa9113152c2ae8889122a241c48989171216169c3248655214516a621385a898b751847d182c31da930e62b785690ae642b2558c54f0a8e16da3dac5530a9616da3c5c5550a9a16da393c22728a91ab694681d68d5700e40d380bc8c4315c489393fa8bdb16242d545a98742398421484251cdd162e0a983730dfe0bf419787548a3f16f42ed42a5947a2f1c2818bc0822f4a04994407b811e1c72033cd51022e000c03d8d29054a34ec1e78c5b03421d9c88680670e4e351c6188d66883b11cc59a42a5822e3414001806700f634a43938d471ace35440009396822f01ec1eb8d2880f7019c2bb807b18b6045c30282a510223a643d18249221a32ec6b391190bae33442dc87dc822f019c08b82a5854a354208bc07b18b6045c2bb8e991a0a09241298cbb1a0216548ac8d6905aa345c08180f922790a96294852b081e10448b48d4680f715dc02180670a5214ac03d8d05045a1da43d383ab081e45a42d4407b8a5615dc02180670a5201ec6a393d50e7245a4668854f0a8e103c6b383ab0f4644349989118812711c459a407b9aa20f547dd8d3a80cf019c62d807b07ba341203dc06718b631cc03d8d29079e34ec6b393fb0eca1c8c1ed8003186a354203dc06718b631cc01d8577045a1da43d3807b012635a49e68d5b094e0f7400540938962129474e8c9a80f720d46b3406798e6019c6b4857500f6351c049803b045a1da43a193d519a2359c8c08d5081274f54668808f0c4215d408b803b1872147c2958d05049232ec9058d3b0726524c20e840f292a02ec6b38d510e7e16f4941919d2336024c3b086b30d5a1aac15285ed0b161e2a20ec59527aa3344294852b080e359c00d824104e6466c6a84395a56e204203dc0671ad215d4639803b012201ec68283d71a521074a4b407b822e00ec11687690e76524c03d406780ce045e295805700b21ed2033cc7300ce31cc3798201072a351c9ea8cd1011e5264694857d279a356c1cb9495022e2ac40908ceb19350e5663983950122526469494951562526a675cceb009a440c317814506720d5c32e549580761c943a09494a93701d4639820b03f214ac00583cd1aa2045469d8101089e2642a4cc03b0aee525e40887a90e8a525605d9493820235427ddc411089e21ec3cf87ab21da0b4465d859500ca09049a2827b19a13a769e78d5a9563047408d8ab09a0b000c12a82571a0205dc62d46218c42187c558cceb1562356a59dcb3b1d46129474e4b3b8962129c7dd453b8876012c0674235811e2cec29d8539046a098259dc22d0e3e1d8c29e90e704c11c7e38f822c8f030c1415186670d161e0440d8d048f031e043c48b3aa59b140c10992cca92313c441c52bd89e64af2963c4f3258e1d4441c47d18fb21f42917c213245d51fe0cb947ea8db0114a36548f903a4a12a44c19924ba1264a44548da1d6105aa45c19929131a9419b54878a4a14845a554858a9a157c32a5483930611dc56a54818af21952a3fc1930059431686285608bfb0f142fe8462a8fb11745c185f5053151ee0fe84e2a8f31a6427152bb88ba117c37892baa4bb066492e469d8d3a1a842b054778bea43c2a3ac0eb08c5336626a8cd917a11f0e13d8d2a8f671f0c3d95473813e01240685471813e0342a37c1d1257d51b604f802ca8d7026c88254698132027c87853598aee00dc0c2d3590755024e873809304c6061438e54678b760fcaa32c76303414d6e02b935aa7bf179427e846d27bd518e89192a309814e660549398a16f42dc122546185b20b1474b52dd864e4b724abd27b055d24de49b89390c9e255a49bc6510c9624da318c6350c621bfaa2fcbc70c962f12a2ec59504851f163e287a28c5318ac31486fea7c7085438793e307014b2e34d833aa3fb1c1c27d86510d164b2c29740e381c647f2a2bd1610f260de2988c21526220422938c29b01ea18049388460a3d71c448f54cdf8e1a0c3c66f83c28dc31c2c23c91eb0fca1f9c40e880f0cf21b8430951eb842e11e429b50c5804a102a099c0eb11e60e6c2fa90f10a561c5c10e83c50c360f541e681150a7e02fc062813328ae) (ReplayFast.packedGroup 6 0x17942f394ab123112168f587e10fae11e410b8523081e1aa427384d309a212148f587e7101e1f8423c838f0a4e1fc43088af30cc616ec2d2911e8a4f17942f3891b28be233a0f3d4cb0a4e536ca6581e7126a25344a3914b127d079e0f394d328be1f3c1b494cb0d1e148c349872b297224cca5887f509de1f6441c893c8e571a4c291945f0f9e0da4a65839b073a13a4239852f0fd21caca5987f28e571994467873110991a3e1b494cb07320e6c1ce839f125e2514468893b109e13e429084730a5e036c66885e7042e182c3f087e71bfe1de43f88749084610d413b868f021240e4395904283cf1f3c1cc94cd03ba23542f2846903ce24bc4a288d1109e13e410b8c510c1637fc05687dea99b1f3ca6a81e7125e25144a3884f09f2119c297821918a21f9c6ff8749299923564a6894711aa1d6623387588a4f50eca6994dd29ae149c2f285ef11a9149e3e785269277199449d54dda9b6532aa6bd4cb29ae536e483890f121653668a58908a9af0774a1d94d30f9e5354293c8b703cf149c274846703cd149e1b494cb2972149c49954d58dbe17944a689470432119c0c38d50a9a7532c48c8923123e53468a5891aa99f0e741cf84e32712136aa66c4232525532e2ae854b0ab2154c93054c98aca447aa63c399073e41342589092a7b707442224edf9dde12947654ed987360e741cf8edf1dce113c76c531d873a0e7c98e40ff81fe4f6aa54c55d005615641aa901d295246e2a62c70d0ce512e638686730fc6458410984ed030612e416581aea93f0d4ca4f54c3862a481c8a454c1869a0c3c3ce54bf87063b1a997d32f25f546c610b91b0a97b1b9c8a454bb862644aaa5cc665127914962928523127552be06e80db295d52de92e88f4a96b199443853fda7fa21e2a59c5df08b9234e1b3836d03ba234a36ac0d90da952c62f285e7295f248ca2f88d2a95b21e4289890ea957517c46654a9862a0ac2a53c31506ee077490391eca94b23ac92e893a8f1b083c3c654a384021bfaa50c1dd11991ec622790ad0f624ddaa4fc18d06654c7e2bb931e910700642078882846b00ec11a5127806a15c4893822ca93716ec20d85d6a18f00ac00c90c6a92b15bc2eb910f1021524e013855904da4a2a3acc4e90eb151e66f6913d2099514e2869498a8770e6c1ce8b82a83f0e741cf9478a5c3085c083529781b639be10b92e10a69307628182130e0e307494b921a9c9f0e6c1ce941c9977524ca4d887c83bb077414688a2918b0e641ce80c90a26112245dce6f1c9d220e01380d089930bbc12141dd9146077442084e5051e517c2ae854b0ab2154c45588c11176220c26485a71189254e12b941e929f15742a585590aa622ea44bc39d197522261618fc0902b205429741dd91460774a4a47cf8f9e253c38889528f9f1c2c386894c8f6b0e74494894912a24c2448b41dd851e0774a1d855d1a7a152c32e92c90f6a24dc44481cf115e0e641cf8c730f9e095444b889328a62242444c399073a0e7c444543b83ba34f42ae802b0042154c29686e70dca50ec13d824325e60acc92d543b8dce45242ae854b0caa00ac15890ba9a7b087c1ac91b883bb0e0c0ee80210aa6527c10f80270ab205bc0ed81fd031a09bc145943b267d07761c1828f073a0e6400c8027043e528469e81dca9434b241cc839d073e52840dc8889889220dc3da8888a943009c1cc8019073a34f40ef549f862a090aa4ec41b20f552560138019019a5252a4dc95109da2522a4cc39d073e4e8aa4bc47508d6248aa4ac399073a112441b88a6a927524c27b85031289524e43c84eb10e95196a3285090a0624caa32c86f09f621e20d8c13d0ca206c2241c71d0292120c25f546187320e6c3da83dea8bf18041cd839d01ea1192a2ac441121d50ee2ae854b0cb54b260c792c8a87314142778948a83b17d422e5265a52649944e146d587360e7406d80dd12321b5446651659832459409790fca7ab086c97a5255843649529cdc50914814e061a18e56a6f73fd41649026a6cf3f8c1668ed4a69f005400981c30335344ea0e94388f8b1f1423d43299a260ca4353533d862a47b2998d10503b14c8610984ed22714ade77784a72125294e274850109f2294a941c50d0819497e053840ca4672abc55c8c451401489e27f84f9159d25668958958a43b2f7c913448f8aee123a31dc6e50c75485626a85189993266c6648b58a41f1eec92f4fe988363fa2247c043091d46763b2853d269d03b61ba80ed014e08325c2c3511709461e38c937aa2fb09b413485cb066d437e39185eca18f074c0a250ad885200f41d54e19885e3862823c427208d428e1e4854f0819411e20a90468177024405d508988d62e6255ec46b1579268e5b289a2a0d300f42b48589192525ce4bb830912e53eee2fa93ba9f3b16543f74f8584a6375a6a4c5130895329610b917c8fdf054c6a447ad89aa4f1a3afc223289d1a8e351833a8e5701642c383970062159404785bd0fde1d7c3d6872b09063292757c4d903353a661c4829e816310d421780b11f3d187e05485cd04d9135e26b943a872713640de851681633a641c980b1085e108c21b840f1f663a6c7d5921d242e4cf42b185491f723ed48e385871f62187c1ec8db704ae0684a3287650ec21c8c9c04e99885e0f2c7d240b1885e108c21b840f1d32005401190eb0a8e)) (q (ReplayFast.packedGroup 6 0x1e04324894912a2149c81e844f125250ec727885508f22552293c6490a4d1e062ae854b0caa0e641cf905d073a0e6c81f87318f0211fc3988e4f12351cc648d943b109a1cc449e4781923e50ec7278945109e1cc623c93f4898b18441d1855d0a9619541bb8399073e4b2449b906320ba1314a24890a8c230e8c2ae854b0caa532c1cc839f0c221cc43c087b50c9221f49a584f30a4e415a3dac399073e418c82e84c510ea14249a547818aba152c32a805f29960e6447a88ed0c9213c483147318aba152c32a805f29960e641cd839d073e497495d88f511ce192481f46118aba152c32a805f07320e6c1ce839f0c2240fc28c925d11ce23bc331d43b1c9e189e421847911e1184602f94cb073a0e7c32488f524ba14621d1c55d0a96195402f94cb07320e741cf83a32086412c32488f524ba2524293c47f12810e96287925d11c90e8e2ae854b0caa0e7449b83a3073e421424f8627094e3b940e88e5d073641ac1bb816d1bd6040402c857722790e8e2ae854b0caa0e8c29384ab0749149e1d1855d0a9619541ce839f210a127c1d2c5190c4d0e8e2ae854b0caa017ca65839907360e741cf925d11ea218c3248509210a129c4778ee5042605b41ef88eb0b4219948f34377915e149c1bb855d0a9619541d183a51c9e103c02f94cb07320e741cf861124ba14543da86270c921044831452787460e94727840f00be0e741cf85270c22497428b928b0e62009c2ac829104d91846477846711cd149ea4c83a50cc60e8c72788af0f02119c48f852708221842293d49907460e94727878108ce247c33188af073a0e7c29390828f030e8c7279499115e2514491931d1279198e45784e509f213bca4c89448c4f0e641ce839f208a420c252908a8a5f1c3429743a5874a22bc2a58399073a0e7c82090790aa6129c24f90811dba41ec97390c71f560afc80d455387320e741cf9041094a41e2292c39d21010e961d2805f073e0e7492e889e874b0e8c72783a51155121633383090cf90f8e2ae802b05624ba21d2c3e3116d0e8e44b8883022251821bbc40f090a14143c0887c848b532c19e8d6a83cf0774a49405f915e0ddc331855d0a96079c32a8319299600ac01080270ab20e3c1cc855307360e741cf86490a0a149415a83a503ba09c412283a300bd0e963e894b90e061f4492388e1105e0c24a4743a386ee103c0f3851d0cc6532c324855d0a9619543ec41219962477482584231ca1017e84590a120c641dc7e08f831e9a189c09083a3074a16342e1805e8fb30e641ce841700560e641cf81d5195a0d1c8eb45258fb20ddc331850529961924207870303ce00aca67880d11461f44923893d105e207497d831311290dde292837710b91f3e59d8fa28a4b198c3f992c90f9e24cc4a284f10a491f3e3f988af25921f3a3f9c39d073e079c3f98515270a532c3318907121e1f44451802b0fea20360a9831521fd1fd63f994cb0cc6341446d47f389ca143c29247d18d1608649c0478f890e1f44a484525a996198c381868b06d214943ec84d3126624bc49581870fbe24643c787f30bde23340ee834323a91e3e3f487d50f1e486c297923f03ca113c26047dfa8be50ec72788cd109624d48f585e7232d1f661cd839f0a4a532c33187030d1615742a581e70caa0da41ce86490f9e24f4a5c8945292211fc3c7908520ea1fcc22894b11246393c4a647cf9166532c8a588b68f03139496494388e57512448b466383ce23221bbc1e711920674a32834929961c0c34581e706321574015837709a624dc15986b90f0220bc46e881d0cfa0c3ca5388a286ef15742a581e70caa1a2ca6587030692192435c88290f123024417881d033a0c641cc839f0cc6475c1af837703ba1cac1cc839f18e60a8490391ed1cfe0b7418888848e570ddc0ee8399073e0bfc0bb92fb1b16481ca0988908cc70674015801902891216242850b0a0e24e2242c9170a12241a0f3c48503ce507c1cf88e328a6009c00c808b01aa4902242c1e7073e238ca2994cb090a21e4433886f0cc620f2390c72100f9198e23a94b523860c4442b448583ce514ca4c84e52996198c395890f0e1a084c2428d928e63525c429846710911cae331802703ce514c00c839f11c6033ca0f817b29961574015854b0cb605149348853068a35aa331c1e7283e05eca2994cb1266241c425870d068a34ea308c399073a0e7c822905707c6149e23f891a89a71844a6541e7916e079c269894f0a4e228c149894f2996079c26981870d261c34453884108ea085c6a88e4f1155149e2d291670fc21f5c3318c251c9e149a347cceb111d198ea6594d9120d169627384e9120d134e0f394cb09a6103c0c3831907320e74220844509ca52b428980ad0b4a1c3c9fe8c868b4b0e741cc84410a261114013801911460a4c06644d3915e0e641ce84d30a261102269d4cb229621c4273821329965314242c7e322c24b5a0f3c8c103ce22dc3e783692996148c3498485297224cca5887f30f1e24f423f92bd081e52b4a24448788fe2032242c7cf29961214243943b0b4a179426945a58b4a22ba308c665125516963e78485090e169423694cb2296139c40a85a711211696a1d8527a996134ea688918890f532c425914b109912160c386930a460da4a65821708f247ac3f084850cca121c2694485a996121449544d38fe2) (q (ReplayFast.packedGroup 6 0xe3a1d2c8b3035e091401081e728a6532c23f88750c9e532c01081e728a625143f2881d07860bfc87488a30747088c1c7c71906aa0e32122c02103ce514c02f88e911da11fc47541e58c9e20743e6837729960e3c12241afa99606bc3f2892b10e2193c0f2892a835f1f843eb87e5103a1f343e9802103ce514c1bb94cb071e199425e81af126621e44a28c17257a170436b868d0746091633c84b70966161c12243a392660b2e32794ca835f532c01081e728a606bc49788750c9e00840f39453125e1f940f2c7cd23fd06be16583a30fca1f4ca658665097e07a43f087d7099e0eec258864d0e1a052c0f281470fc6458440e8399073606bc34085a10b460e920d7d4cb0cea0e7c0d783dd02da3bca0d7c2ff06ee00ac00c814507360e741cf8ee71db236440bc913d03ea040422f81af10d50eee31e94cb0e1a1f4c33284bf028e12f440e87cd07320e6c1ce839f096a04dca63844f074a1a0482c82ff07ba05e40fa822308be222a1d2c63d07320e6c1cf85a10cea0f7c0bb8c7287471f843eb87e50fa6532c33284bf03d2134434684cf0b8212f440e8399073e212c43783a3209a11e423789351c9e24621d1d4cb0e1a19941bb838f0ae60e9c3cf90ed0ec2161c1dd868107e2024425c42cb8fc21f5c3f287d32996199425f81e909a21a3426785c10e1a12f440e8377071e19e42c382cb074a15a41d143a580421aa41bb838f07320e7ca64905a8597532c33287e5103a1c343e984bd0cf2161c3f087d7097e07a4268868d099e17043e68377071e12dc2598245808215a48d641e786ee017ca658027071e0e6400c839d073e2394483890f08a249742d28909074a19940f38845042e14cc3f287d30f9a0b2c25f88670a2e033c0f481490296415c734803d015e1c9438e82450e821e7c81483ab0d5615cc25b41e786ee0e94484890f08a2169402f88e50042131416587e522ce079a165c37700be239401083572996199448784510b4a1c34483855d0a960e7c3e6881d0cb6193c816867d059612da262c377011603e4a6589090cca0e9448784510b4a1c341cf839d00be239492e83990736219c28b94c520e6415c6fb87e500b244f440e85730ad219e21d2c377120e42fc2284367873a0e7ca524021929e532c0108367098a13ec29787ed0f361f843bc87e5103a24dc1d2805f0aba00ac1ce839f2982077445185250562149c46588d924ba237c98c885f255e527a293c667060a4a12292d4cb00420d9c26284fb0a5e1fb43cd94c111461574015839d073e149492e82b3294d1496a65802106ce131427d852f0fda1e6ca6088a303ba1f8c40b87e5103a24dc38685250dba1a2494283111125149618a82230d720cf41c686e72985131649b802106ce0e7c1ce805f11ea49744a4855d0a9619548d9894088a30ddc02f839d073e239492e890a888712fc0f491f6874b0d9c010855d0a96195402f8399073a0e7c1d2844320aa424c24f84a721323b7c26288e724ba1142262c3a507320e6c1ce839f08be11740fe86f109c611469ed851888870d9c010805f29960e6c1ce839f0c9219342a988f51252254492e945f2876393c22e894911ae21544aa85df09ce182c10b90db1bfd0e961b380210aba152c32a837700be532c1ce839f11ca245c487925d0c9213ec28a909886cf017ca65839d073e134c474893924ba1c0c49785230d120b441b389190fbe24ca1b3c39d00420e641b3904106ce0084a658939073e0e7402f88e924ba24bc49984eb0a5e1f8434485230e06134c16887f10bd617a41bb838f074a00842ae854b0caa14921b3c9332996008449c839f073a017c474925d125e13ac29785230e061f8434484d305a21fc42f585e90aba152c32a839b08a20d9c83894cb06ee0e3c1d2c6470c7e0e8e3b087b886cf0e641cd903a85a30d9c1b694a0804322bc2628443094e0e941688021074615742a5865500be532c1cc839b073a0e7c28c925d10c623bc33188e7089e3b6c0b683df11d6168433291e888870e941688021074615742a5865500be0e6c1ce839f20ea113c28c925d11de239c7278b830c4d0e9601094cb0c920e7c1ce805f11ea497428c82d1804213141d1855d0a9619541bb94cb004e0e641cd839d073e0e94227852705a2192425284b1122e24a4778844317064afa168c0210aba152c32a8527073e0b44850452780be0e741cf8cbb28ca52da168c4c5074615742a58655074a113c02f839d073e127c29388e724ba0b42293c399073e476c0b68e4f28c10e961cd839f074a12ac2529072874b0e6c1cf9075093e41da010c37700420e641ce945506ee0084395893725920e8c2ae854b0caa0e6c1ce839f09f641dc850844f05a2393c5c193f508f2512442242d1923611fc48f4021926e0e9428a84c5074615742a5865506ee149c3088041026e0e7c1cc839d004237e40b0844504360e6c1cf9075089e35846b185590382429410691830f3e43b490693451f0100861cd839f20ea113c0108399214a460c3cf87ab21da4dfc1689345155a39fc5c68f808c2313141cd855d0a9619541cf852720ea06741d183771dea07447358091007a05b46fc810100b22d3a293c3a50a2a13141d1855d0a961954253873107320e6c1ce844f27b63b6a1d2c37700be0e741cf83a4898b0ddc02f839d073e184426283a50746532c1cc839b073e) (ReplayFast.packedGroup 6 0x2284463887f10b2227445c8709068648c43c887790c8e0a5413a80e3115223cc7928225011614fc7958d9d114a0f3433c868484eb1de41f4822704ea189c4e1824b1b5a22a47b483d511e509d6114822507d208c444d88b90a4209d499186610d1b054c17e4685844a4aaa1f5c36709a6067443083eb118d19e62138f1e87d7228444e88b90e122aa434581810a061e643c887930eae1e2440b83eb18120b1c35c464787d209cc14b4367918e08a41138333031a21642698367069e22821b3c3e90c8e0d9c305c23110fd0d9e11282291e16089c199818d066a1a1412284d3114221fc45a8859060e13dc162836689a708a4113887f09a60cd4372860a89a70fa4326887f046208a4112889d09a6198e1518f0a8c8f191c44d464d8c7e226a323c229044a089c19a83330dde1cda0d8c181036118fe11482252679189e112822704923c0a305c3e90abe08a42a68225118e088c1c688c30cae0c54325889b04623c3c15f8f2e8bf709cc88545c1844646e22d1c89d068a2162269c8c7068e22721f4c87f1172182c2e08225044e22641f485f70516036410b86270e2a134c30485351b421f9c03a92288a4f13f445644d389ca089411385f705161c54147852709a6231c27d88ac89a7036410181fd04521534012855b044e005c38b92cb0c36227419f9257015a134c20485a289a708942fd83db09a65022313c89907d20a3c4504611a766386a305c8990c160fa22e0c89907d21704305c291107d17ee012855b088a4a0c22544d38abe08a42a682250cb6134c18b45c19132149c2e088b88bd74b2c1ad45c188de22a22acc7170c350fa61f485591132149c2e0890d120a11b448845c19132149c2e0892508ce252a2e0c8990a4e50a22d1d48d114915662d185c111790fa61f488bd0ab2168c2e0c78b0452089494d816b0b82169c2f4cfb505863baa2e0c55f0a9a156c2aa92608b47157c114854d0ab608942aa91ed0b6e50dc930830b1135156644c85270b46156442845a39132149c23c847112411566236884687d30fa42e088bd11320a342ac85270b4622a44508859118e22e423685032459168e44c80e90e4e1bec1ba85a28ab30cf42ac850f285d168e064821d0a1e168a2e0c3e90a1a22640748727048a1bc437d86e9051a0dd4368835b019208742d1c18f266204521f4c899051a149c11285c1015a044406485590b4616946d183e90b4223dc480886511fe4f7c47d45a58bd2250c2d288768bd317a443984e710d917a627684fd1259168e44c855909ca17a41f4c8bd1132149c38985a3246248b43cc846d0eae21a41f4891c8b47250c2d188768bd3226429388f71202219447e88ff11f611b40c1871118d1170644c80e92276226414693c28b4b13cc49845a38306321a2acc33d0ab2228442c83411139157610a93ea8ab308a41138333066a07f437887268aa70f5c222454b92a65062297ce15049235d21bfc34306fd149e07a86010e4d1496334878e89a73d2417e44d18abe153432d44c588e6140491644bd9e5e09246ef42458332091225cc3f5258112de2fd828a896b1c3c98844b3800a08840a19251010e02fc08a448785520cea228c0052482031494643e38e1a332a1dec60127410eee19b8333074b172c3c3439f84f60a5a1cec1d10737027c92c43998a7a2f221bcc47908e6263a1bbc041023a325c1d643678e1249ac1bd431d8e2a4c42168c34d14850b2e279850909fa309a143c2130422083c4dc42458452089c352833a83d3138c26e86990a39079e1a6834b14b107965648a03154244ac56741dda826362a0d7c7490f2e0de207fc71501fd017e2bb917480571f046174027a5da4502010c707243500661a9852c800b253ca65870d004e00140f38021118a514c1cc839b01160f7c2d0802b0032134c16887e5103a1a04189888e803300840028027005608640f388c528a6017c00c91670fc645840d78367261e21c20d7c02103ce514c00288c50032009c015821907360e6404583df0b42532c33282cb23cd00ae11081dd2952228a013c00503ce0084a1d88c501f2514c1bb805f29960e641cd839f11d223bc43188ed048a239c3868d9301161f943f088eb07be1f4c3eb86650b4212f460b91e9077a113c3269478800b00840f3945300be532c013855907360e741cf80050a2622bc01588ef11da210c122826f0e1a139c10b908320e63dfc29988eb0b861f943f086650fa61f5c25f81e909a21a340f2402b800a008445794cb004e1564945826d03ba00ac429893d029b193c18793e2805700840f380050a2600ac03380270ab20084945826d031a0d5c34d83710aba152c10d83e3063a076c0a9865b222a1b3c143816f297900ae0108005004e1564945826d03ba0864457805f2996139c1b3864f19bd001601081e728a6001400c892f10de13b449940198032139c27e8874803321e42798944800b00840f39453299606bc16883a511a652e44298879128a52bc49e8183041e148c00c88e1090e0534002401990a6017c477802129960e3c451801905fe193c9f140198042017c477838f1146532c2ae802b0a960e6400c839f0cb605141878c72874b1c342998d93042e20f2168d4cb125e21bca628932835f00840f3945329961fb43cd81af048a22cc1d282d1125e212c43789330daa1d6c46e838f0d1e228a1c7c223062a)))) (q (q (ReplayFast.packedGroup 6 0x13c41518b5c87872124151c02706fa14a427d84e707860a8c5ab835916290f0e2948b488547009c38a84e706fa0cf42948b550c9e0c3c99740278a522cfc3208b4706fa0cf41ac8b11167a2d0438a835716061a4c10c82a315e2081c37c83c305f20a8401343c3967a0bfc3ce87950f2220743c49141168a0b141e1464189d62d021bec52906fa1904425884d968e13ac59f484b89f6139c5ab46418c82211e2948b4b16a211fc5a046418c8213940fc820103b64f3c6a7464186fa13941008413262a19044248847168121262948b50908f13c45ae46418a56190427384eb17d211bc4f046418a5214ac423846f0c81211e4ec84fb13d90df627286f30dd61b42171d3cf1a4e15dc02183ab02de0f441ee87a919fe34e462c873d00b2094c03e42a38cd20c0415182e306f9104e2098b270a52104c59084e716490ea625683a8908b210c5e78bd909e22f02421c84309f6139c5e948419082290c2758a3e90872f1c2758bbe908313b42818bd2907f0b646b144c7898e328c1628c84898f0b64263483da2be28fc2738a3c9073004463044139072104c215841f1a85104e6a584131aad20e6294852b22d22e9c41c8d2f086e31b241cc431086631da35cc6510a121ae2417cc7d04963462414c34319a920560528171243d203625384a920224cdc81b47f786de1c6c31847f5839243ea3f9c57913c51fc621e8cec8fbf066435293bf066e187c0f0925c8fb70b6474947d98d3234da3e0c7f703411cae06d872a804b009444647b9804a221a3dac51f21b24cea3d8c02510fd1e3e03789ce8f030664352931309320cda3afc72503b11d7610d91cd03ad1d6e8ea8aa28e8303cc0164737842e395a0d8c68b03611cc605f80c50ac11cae23c821723a516c621d915d0a8e42c2172c6990d9909d638782750612199c17245af81364d722cdd313197a4972259c141096514e62d885390b5d165e2cb859a800b0014a36469d800a1a72393c00528fd1ab600286ac8e4b0014946471d800a5162389c005287d1b5e00294108dab00147de40ab800a02aa311c0050c45020e0028082810300140404087800a021a367c00524a11aee00291ee8d2b001434a468f800a432a2b0c00516e100b6002802c848b00142b04025848a051c19e83e904e60c0c012824506061a3c0a3855f0452153411283831e120a8c162889d1e3a0d5432e46ab8ca213ec35c468f87d208c4122c229044a226c8f68147067a0fa413982ff0706009614b82951142230c012870f06b621641bd82450f3222d43ab82df11591a162b7913c8d073c1c6cc4187830e111233cc1ff29450dfe384837e8cc715bc3d844878322121a326c043220d191e2b989e68c7f0c543af453b813e14ea313c00504e60fa4904460b842644e22e9d40528e9168e2e391128ab70c3c9eb45278e0e1aea291c5712165134e3168c5e87d7141c603436d867e28ea1b3c0f327a50b7e108930e84eb1c3c34141878896143c20640299e0a09246d740259172009414988a0804b00940a3833d24621e643f48219118e44c44564025828e0cf42af8029004a156c1ac82750266228445c88a9043248c438a87990fd2475429b84e508ce22940648187088d09d60a3835909a509762b785d2830f191c206414790fe001413a863f0a4e061c099883f1172051c45284750e2e0fac2af854d0ab615548aa90c506ce09d4293863f030e04cc1f582250d0a3c8a0c3c2750a4e156c0a38025081226942d183e9114a22a445a87591171051e31f85a307d6149c13a83e906da08a411285130c1622e49438523030e193441f80db042e198c056825d115217bc23792930eba1d1c0a387790f120bf4412914105be226a12ec6630a4e18fc13a85130e2e1b4437891710c4e097421d83cd08b9189e326887f07d209cc14a83eb044a089c3138f0284bb09d4326887f07d209cc14a85a3081e0fac354822504ba189c7968de31e3d189e31383e88cc709d429385130c7e1c5c36886f122aa00942ad90c10cc610348b88463079a112a331c2750a4e144c223464d84ea18fc38b852722aa144c012855b0266032420684468c8f46dc471463f8c8e19342d183eb07d208a4112887f0462198a1f5c3eb0a4e18fc45280c907d6149c13a863f0cf2229231fc52704ea18fc45c83eb08e6119c45e8133115118fe1f5852704ea18fc06486798a264c5404592408c7f2294114822704ea47c444e83eb01f20094112863f06363c347db85710162389c88d8c491b6d18fe452854d044e005c7bd863f1c4610d48758f6c8c7f089c1128f05004a446c6d7824910fd03ae07590f08c1709d438b852722aa22d21f5c3e907d621fc2d1864d07d208c42af82290a9a089415182d50cb63c3a2d1c2750452089c8f8889c8a4f168c45c88590426089433c860b0a4e3ca431f88b50abe00a411288ad09363c9c23f88b08c7f09d42a68225002e14349f788a521d6385c79684351e3d182e1f4860b11621a3c31f86468d1f0a4c450887f048e092c9f888c28cf319e4342c3e90d0a182e305889a8d0b0fa4139863f052919e6114822704ea47c444e83e904e60894785829505461932313c2310c99168e114822704ea47c42d1453f884a4042290c33f06021f6a269c3e907d709cc14a4367844a3c9412582492046375c1ed90250836402213ac3eb06ce134c1f48273044a) (ReplayFast.packedGroup 6 0x189c145486384f6187a430c06d00d208321dfc03708520efa2b3c56721a1217e24c91ec883b11a420e485d8ae6484a42bc78910ab06e4106449f90aa127c77a84ab1d99127e24f84a11da921569f68efa90a703d48bd4851814a08321a4c68b06924b32427c21f031a0d4c0eb47f78812101c2e484de8007000c3fb478f80061e3a2cbc0030b2d205600188149093000c4ab40ed800603b2423c0032439210600193d4907f000c47c483380064e2a416c0031a011efe00187be8b17000c2c54827800651aa404c00327e51d3e001874e8e3b000c38e47f380062f7a318c0030c6118a600186288f3b000c85b478980062f3239cc00322091bfe00188088df7000c5da46f98006463a379c003186d1bae001927a8ca7000c97a412d800604b2320c00324f9018e00180628a57000c88a4529800620b2276c0032381131e001913e8913000c87c41238006048a240c0030dfd0836001820c85bf1c0c91a421184220d2ca2b82de87e30c4c1f243ef88c22ff21f3d2f710810b2e29e83f08547183488c420b93ae2eec4e4846f17ad081e3b281f98e464daa033c1832641009e2a485b6801f0c4c516400b8aa2196a001c20702de002c165800f040e0b641f783d70a5212940bb8641098e000c2098a5718fd003e005802700ce0a8c60d8d4d090231ec00782cb041607e429583d90c82122408a83e68547002c651803f001e131c15182070a5247642bb81770c820eb43d4873d225e002c00182070492295c661400f8546002c29584ed24160f441e9800f07de190416c83cb0a52476420944ed801613b464846418016318c16c8c408a53002c69982d9191d12262448c94882700d420991de89db0b646a0448980160b646ac4413a2de0f0a02ec43527d1002e0018027231a019a001c20702ee13b4244802700ce000c6278c4705a618bc6208127195a30f494c800a800714a4276805d0006081c5f784ed054612241698d15082615f41e18d0d0e7a129c3d488328a5313b42bc82070912104c97382d302de3212276c4ed1a3e0b4c651816f040d13b610382d505b219021e1c03500ae092403e42a388fa4f349e782ca840f0a8c1e18d0b040e0b5467a420785460f0c68582d919121be42448cdb040e14a417d84ed259d14a615186530786342c16c8c890912336c37984ed86320a8c3758cc70912336c1e18d0b05b2322409386530a524f1c67f802700ce0f5c6568cf71a0e13b463546f3824e009c03381d30b2a1bcc405835b0a920a3c8f146f3a7220902375c2a30786342c16c8c890912336c10386f9063e4b3c40582fb0aae209a329c2a30786342c2448cdb004e019c16c8c890016049c6568c6a87870a8c2448cdb004e019c10386f90a5214ac31786530006017411782fb21920ac401183c30d92092c4f185470afa103467b8d0719f6106c9f446538af20a8c24492e719b5122615f82c30542009c0338653091246342634489804e019c24482a302de0b146854653854633d4320c16f191513b625291908827009c033918d0cb618bc66e42a389da19041518003049e0172151c2ff054619042bc82ff040e1be420946418c8205b427682cf04a6318a276c4ed0c82194c09382cf0592347c013806703a614a428b8145081e01349f48d328ca70ae41678cf289db13b417f82070df201742bc82a308274bf420944ed85fe009c03384ed0786190436482cd05720fbc3f98c848c830b341678ca289db0bfc37c8207045e0bec20982b902da0bfc37c8207045e0bec0138067059e0b246798c631a3e049c9678057006a32b418c831f00fa35bc63d8cd70e6a439c660441385fe009c03390c90912194a1e1c3c319120b2464543c3859a0b4c67a43bf82020e52165c529098e4f1c41f8c98804f009c1df82cb00ba092c00142cb877e15e4165865a85c7112c220809f18850b2e165841309ca1902013c2e3004e14a41e142cb85c60efc013852907b20f5c02e822f059605bc6d283c394062b242768ac685970b2c27286f30dd61b441df83d907ae15f497383bf03f2081c0bc805d045e1be417e8a4685c71bec1eb83bf0df60b8c251802707860fbc02681450046017411786f9040e15f497382fd0a5214ac1ec816f0796369432d8557081a1ce43c482dd19f633f42278cf88f133394673844f19c51ce62948a8708fe2a2237dc2e3093e128c1df82070df2323c0b78cf70df6017411782fb21920ae467046fb877e104c27285790cb619062ab844b0e721102171c3bf279a104c20786411a4e12b464c816f19fe05b462c82e3000601749ad8be48c830efc9e680270c8232640268145024e33a464c816f057233fa320c3bf004e0f0c9e6841307b231646a7864118e210ec6a2844f079634e2320c20b03f214a405681a9020204544b484e712cd0efe16584e50de61bac36542cb804e0b2c1df9278859714a4165864109ce13c453246418a520b2c52f84fb14b90f0e1e184f30a5214ac52484fd17e50f0e294852b1496139c52443bf804e14a41df93c114a90efe29483be86fb11bc5ca42a3840e07e41ee81788403021401640278c82009c1e184f105460df419e841309ca1bec37986eb03f2080429581d9015a03244cc8b3516ba211c1ac8b171ab62d6436593cd193212b469383d70ab11906151837d279e19041ac8847162e05bc67f8693861a29ea320c0270786)) (q (ReplayFast.packedGroup 6 0x288c5a2821116a924c608a8a3b089522a61da82ff0f620a4c1ab831706e6054c454816f11e2087492185130266087438b82930522490c920811509ca144437f80e5178e101c20b83d70c36177c8c98937162e2d6c5838b3516a22d2c3878b78898f153c2ab866f098d23c60df889c915308840878081115121e69208115009e21e404348718c3645c44e843b58f620a4c14888f101160f5c0b18a87079251041da83b306ca08840649241022a1bfc0728087062e0d7424382a912610ed6149836511e2022c1e588f307ae51041e48a8702de058c11087b105260a4418b835d031a194c37f889d01ca076428a83b510e20c7c498d39d05f921c61ae944105fe1ec449588710f8e1aec52f861b16ba2c5c5ad8b4b16821c043248d2c876b151c1da920d1261297e52f91f52241297e5e3893799aa2c3c7a58a6e89e313c45a848f18f620a4c148836506ba08741b8818d062e022c0a98873113a1d3437f80e50966247c272893707be185c30c85b50b66013c34f88f10cd6187c4358bc8926f1ec41e88a5f2882121c49b4bc9882e2f1e59391d516192efe78982511b7d11ee80b8f69204611ec80f4bbb9ba6375c6ea847b1b592ed6120801b11152e9e39384dc97173ca480687b31bb12e1e9818a02970712cc6534451828e11440ed4b718b5e23225abc32f025e0ad25a7c3390322223419a46a58d4a2f725a4c3730d1e00b4106812f05f92cfe49e8b8923e52bce6e482571ff52b6e0df873111392a9611880e294a713f427d8a0a948320f45e78bc109e6290241eca53107928065528a0109f2280a552c4fd26f12a665528ad71532281c567c70f27ed2b1e1ef859726d913d656984f5140d2ab612080111046218232ac6290ca9208e41192408b5f16bc9204aaba85a3fbc2148e329547124c87e4a9f8bee3d6a542ca8506122a7a547c51908952a261b8820c8dfb1c5c30d86f11ff11bb6024878880df153c03743c98dda1bf430d406f80de0f224f7c2510b1227bc60a40078ad6001a543c6e72751297e9208209022a1e3c9068a598a9e0f22524c4151cb128fe0218589049622ba003c251000d28f6110891694770134043436190fa0d82516c40d09b2112a4a2c945041927b6053872708191f1621387c523051ece2bb93d888f7113c23d87b32689170e04f843d09b2101a19dc0c700590bce44e833b05e6234a060c0c7018215821f6c5c3012e113c9b483ec93cf015c1248cc493c3016402b8f2093b310a443d49d786e6091447086eb02ad273e2e584809393094c6f949c3a06e3b141638f9a85cb145c172851c92af2a3c555830915b525562c8866e92a708e401649518e2e1b324a7c2cd059e3bba4a6c7f3023d252e47082f89293238492d494787ba21d20c0c1810c1525160528cee92870c7c15785570b7d24e68e6944f127125062e78244927f1bec8ac48f1a49200b44788486927b031c06086d69277193c8f449398b2a1e7249bc04f010d16be02485ae8d3f0dc424084c70d3d24d6a3480d4925f1bbc49748cd919a20b2499c6751edd24c62438086864f172c193492f8b9e2382496c12b111924ae3528d349253111422583fb0a3124963f980d492470ba41584327864e09aa490c631236d247e0ba816f03b124761fc90f09237008c07b49198c52196c2a2866e922f218411e48f18dde0c8c17e46c18d8223c2488c8e1090121c61ae82ab10e1237646e8eb4921f120427688e1048524361778480921712b424f4909893e12c48ed469f8d3e0912483c667060a346a482c9631366276c89589e0920311bc5c548ff842e1cdc36e8c5491fb088c3c448db8a9e236a47dc4450a1e4b4247cc4a7096239aa47bc631025b04b48db48f59c0e384c2528e0c91e31b1c24048ef9da63b8a476ce071c22106c70448eb83aa43ea474c51d242a1112473c8e7095a12bc7f148e79fba12c47ff48e589563ac2470c66d0cd60912270c72709c1237e79988de8b93172424048df88ea275246ec2c31f1d236e2ab866e91b30c949a748d78cde120246ac2c51c4d234e240833b0dd619ba468c6eb0cbd233e192835a919b0c9410648cb8436075a464c15d02d20832463d0f5082d0eee04e83bb04d1231604d80cc9187051c38b87130d9913262ce84c8914b229471f46d981361b62460c1fd03ea076a45ec1cb0382083245cc44d21e9166e04e85cd234a166c20648b78c0a4daa45ac5790c5e4742459cfd505b23a92447c88f204d22c62b088408ff7010c2b5936b26ae1fea457c569192522b60b8815f0fe522ae0b888a982be0832003c0570b12001a453c16102e60832452c6751c85228e3f980d091431c94106489f824e00b244ec113021a083244dc53325462e1a44cc18d03b1225e0fe82030269225634a86ca91171a7444545ef8bde3142138c54f04e11ad635b86b5213d224e190819a817700ec05d48918b761882447c2d91d7d223637582b09117172420645db8b7a176a443c33104e1221634c819a91071bcc1b2487f90fe0b3415c8e9a90ff3ab41618f8890fb06540c8802c90d301240ac81650fe621a406781b900c521e60aa813490ef021c08a487583ea498a439c37302a60832438cbeb066921be6ef8101204d21b611080e904191a860cc91a488cb1004350947b08c921ae8e8844490d31ec43f980490d9e033a433c50905bd0e9e2bb83a690cb) (q (ReplayFast.packedGroup 6 0x46ac3ef879914e200ac53c408184220cf43d882930522020c58b8b1b0b5e0b842d6858b06e61c5c148829315ba084419e87b10266043c8aa8b0f03fa02040c68b150ce2168c57e45ad85c20a44149821101062c5c58d85af062216b450982130e1a084419e8293105e2c4c58885330cca499a2d6c37305220a4c56e8211067a1ec4099810f161e063c0c68b1515fa1d6458685130b590b8614882930422020c58b8b1b0e1a16bc1888add067a2bb411882e10ef61f940718b0f0266284c1a2867315fa1f7c58a42e18cce1e0c40e82e1058219f240dc70d0c9e4ad46c945af84420cf43d88b1d16160d441b88a13031a16bc087c22102a621cc37f889d021e2e0a2d7cb1b163a192c1888add15da0c5c48b82310cb23c722c5ca130b421c4c5898b1112a219949f3408384221ec414880830c2e18644988713061a0cf4368895109ca0f9457385af04b718a494c40839262084419e830d010620ec4114083861a24c41108211067a1ec414982910266162c1b9815301062b9c5ad8b4116962cd419f864f0e1e2c1c97d928b1036096c9fc4083867a0f942728083021a2274329818f1609270e69583de926308441498291061a0cf41a68b5d168e0f948fa8b0b09ca312c42548f38d362542441c699090121e607f8b5a90770f94417c4e50b5b1c5c2d648238696287a2d6d4410da1162e2c58ae716962bd459a82310b5a4c1a2c5d14507ca1e4427287790106162c06484f915be2c7c5528aee8f430d0c5834671843a032408a45b1869a0d2c51245af86e631f41188af48b172b84597942b01c511ee332870f1a3a0dea11dcd9314e908461088a7f052629bc387823b0f6229eca06923109ca1e643f48a751b2613e44fc8a710192020a108c23b05260a44108808b044211ec9b7858b16f212a4a2781532492004407388570229162e108808b08f608ec14886051fa60f5c2c5447b811611ea2c5cfcb1b7a3f1c01b856f084e460c3d1910d223244747ac861f1f9112a612982471b3911ee11d821104eb09d41dac25504a6376a13acfd104ae36f2108c08b04761ec4149829104ea185c30c85b50b6611ec4798211045e46bc9248c7d05de004400d801d01ce1be434f87130d3a2ed41108873022a066c06481c121d619c45938843178d0bce25884a92015084623d88f304ea186430b808b047603e41da83d70442058c0b793b70b5e084444e858b05d619ac94c89c327fe316c0db87af084e278489e42118b6616d417f823b0f620a4c07c8115009e1ab407282f30df21c4c34e888b04224bfc28c841717150bce2d0823b0f620a4c33086ef05d619ac47088792532254449488e918b6390417945af85260c5a2adcd89049239f2297c70f06f511ee1e88275811608ec148860504ea23cc1ef8f2b105e08840b7847b05ce14bc37e8659117514be11d82912482218412085450aa2196c45d447b905e3cac07c8a3d047a08fc920809b002215142a785b121d609b42078bbb04ae11ea259c04b087e1b6213ac2910476022c13a4485964e451c58643b598fa092462642759a563caa11dc3b5052608ec5378a7f0e1e0c3c1bd87950f2220743bc8275090a1684665868114d619848a44485876a08ec53f829314de0c3c387837b0f221de413a848514d62a1c8a44485852629bc187870f06f61e5440e84850c9e29d213ac291179229a211dc3b50f620a4c14886050476022c9b7822104ea103c59f893106ca1aa4297811501ce0f5c924844b284a13942ec883b100a1e9c18884b28a5f088408680c70f1112ce1eb84b284eb08841da823b01164dbc2d087b105260a4413a8153289e16bc1eb8b71113a039407386cf24925024a1291490cc20bcc71b8427085e094c6bc42f3961a2cac2ad8a1484eb0ed411d808b26de186430b85a10f620a4c14891af1506509413a810d15b60d941ad86f30d3616445b891cd05e6131c3c34275a81214bc2178adf161a2cac13a8aee896714bca129409147600f48c142ab90e61f248f6423b876a1ec414982910442022c3d08da504762f3c59f81530966156437b91931262496c430835b05561f22259c36506ba12cc0738840847736943d082210f620a4c1488823155a054ca2785450a9e15442f9866d047612cc4a5888310152f3e1498291047a1664036855906ca0d740c686fe8bd717ac1b24931844203240e9814112612f368c9861a979308bc69580e311e629ca5bcd40f16360c1c57c4b55848e367a59ec56f2866175a52fd44d100928ee8bb8dbe9277151487548239b4a1e8411e89170022208a454ccd5245e284a41dcb1b23aa2d6a1b0c72506c11df671c84371ffd1a960bc8731171116b63be80e28b471d6458643b5876a0a4c18b88a906b61a6c1b8816f02c61c5c17f82910b4616841eb86f90cc219ac17592990d96139449d8bc70a2e316c3d78199125610442138429113a187c72d45a3876a0a4c18b88a906b6058c0bb82210e2e0bfc148861b22e217c42f985a30d4a16b431e8a3b042224dc41d821919be286c9028b3c94774c4c24c892a8d4b0d6c34d85a3090e139436486a50fb2084449b8cd510772c445098d0f16291a962d183710a2e2ab40cc883b258a10243524275846209d24e8c22f047e13b663e84ec92771394286893712762c5c9e88a1e92773354588893b1425084658b8a1f16a208445a049379636) (ReplayFast.packedGroup 6 0x28ee51d881a8bdf1c342f74a3ba84a28eca0484271915206e53f8a7b14ea206c4fc4ca78ef6322c3288bd6994746d42d54c9b9b9a3c6c128900099333f7420f8fd6819f1fcc0674c979b9e0b646c34c958c62125255ec2cf057236ea4d8c70d23ca3292480c9b112010e6e207839b1c6e074438a439b93c20e6c71b497b92f62af44c14c93886e38c2648d0dd045927864f08fe128623f62647d3e91f8d322ea128a3b14be1762644cf01049236aa61bc01d186d2ab64c78b23142a2c945908aff041e2ab2642c4ed021d31fe0e880d298f7162c1584c77891e3f1a5efcbdf1f112b5e026878895172a2c1828ad68a4329bc535852114d931d635f891992321202638c71b22e131b6111871b071931ae3278cbe98d3162402b871e94c30a3c555871b00320c9c135934914c1318e53d8a7f14de27e45358a81061244aa630c5f5005651a495f4c5f839e051c3984c59879a1112627c5bd0c4131361138049013a32a42b0852a989729fc1828a6a98930e1c1938480988f09144aa85c492e725cc4c34af986220c0c57c4bdd94f62f7453e4b3996b62ce44ce40f388c603cc924477ba84a50243bd8a3a98871bec1224c41839e034a604c60101ea0a2a126cc091ae609641268e1c987b146422080d2977f2efc7ef4ba184ce2e82337c27b1a2d165e24085970cdd30de00d819b10c130be5c6827b18e9309e14a829f01d20a2a612c03700f1010601b80411b0d306e7599003058e3e32609cf611b5609447804c099c6a35d41288e14980f087c14f4bfb813e110259cc46f16712fe61478d2a8ec33fc412b8dc48c8b19143b04bf385aa3f2a5f7c71b00312fae04e8be984fe4e0a5efc2c51fe92f7653a89f927be29ca5ebd41b1b9d2f56430924897a706ec430429786de0a5a5e8cdc90d623732555c71b0a5920be2c582b2885b10b45558fd886eb188c22e41e783ce20ba14bc375052b0a5c14a4bcf85863e4a5e4cf9505863afa5b2c2d527c116a673085a916c92f1e23b8bf893632f1c23a846713612f1e84489b896cb326c830842f1c952a4e30d917127410d0e1a18a9293432d944d04ba18c4e12da1bec9b306fa2e821f5c3eb14a92f16588860916812f0e82a82c51f3d2eee83182c51f412ee6741824b1dd52ede7dd861a97270a54925829e852f00ac14b4a3185aa0afc7d142d185a22e4c1a88a3085a30d2c1684ba5974a0a2a5dad39908c12e968ad93ba90e321c42224b91878a0fdc1224b8f88de2c3a55bc1fb156d07360e681c304192e2e0e481bf041920ee37b892e8eb3119c59b458b82561d62257c44108c6497a24fc58b093e12bc41d4b3b85722cea477ceb305863e32476c8ed11de108c21a8ec8970b2f442ab8e7697074ee43178a89825e04ac54482ae9703171420549c784aa4fa2441c7191105172695886288b8b17142e449c5938e27125bcc4d5092d271e79989c708de2ee24c2d48308ea11cc4c24b718ad64e525a5cb4b132524461b98910918f4bbc4634b578a22077a15ac32b26c20ad2435c54f0a8e155c435466d8cda49324e2c9c5176e11c45ea437996520de45934b4b968211e45a14a6191b61202013c551004d29364d983e513b525ae526896b08de298259fc62308c52ad6378846295672ad44bc847915652cf65e28aaf0b4e2f0a597cb2f05a60afc74f4b2f9f320b0c7614b15965a2c9c50a875315fd2bf65a0899308de2cba55bc1f303ad0a8e2b282a2868f142491141b1868e06c235cc3510d710dde25383768d571c1c355492d886a2ada413c099104d1ab60a386ac8e3b086c38e450b8a02142a102c20512591ca62b8851e8bf300f439444658bf21192576c70d1b250e7621e839c95cf11c49154add8c6e2d5a24dc4d50872151c20580230a92126a276c22f09d92b6e2ce8480872b00dc1ca4ab78b7a5252556c345258d2a961a391fc9537086466f49af84a2348a480c9af12022e3a548c97b1565290e23780fe947b14145324a35869a142c52a4a2d85a60b5475b4a0b96562c9c4c78b23163e085c2378094918f103c46349ffa21e44624f0c9e1084e3fa24f0cfed08223fca4a7cbc1176211bc4e0477b884e2cf238ac7150ef516b63d885ac902b028440a494b929e4c6a4a0cfd91d5a12c47fa4931945a1112485c2f925721a3a484c1470d9e232a436c94b044a0bd2186c86d061e0c3455b486d953a0c445c8483b8946242c82e47158e2a10942158fe08a37006c12043e78a36079491983e70b1520be5d2835114691c567f98fd908623fba216caab0e2a10b4716482388363faa3bdcffd1fba109c7f74759825e083227acee9096242621f3c3e709e9021e0a380868ce736fc21a8dcc8b6319cc2d8471595563f72339ca91069e0d0454d45b194162e044ff450b8a0e142c609436d86da2e122d7c5570b96255424045ad8d7625022d1c6650d01162e8ed89092406127a1a6cbfb054a13ec27e8a42867f0d3454042e18b6249fc58e42938fde0884430886d04810a460249362847717dc2cc421186220c3458d4133814e101a087c8610481020e2da824481032bd41188ae680570a4c108808114de00ac041834b13f1020e1b9833d0f62043c0c693048057020453d8081052629bc535802b13f229fc1848715228a1e643f4823a80570204108829314de0d345408a6b052229a419e813314e60cfc1808a6d228a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa543028003081e09342f7821b033a2a744ff8445198a2efc64d88fb04fa469401e844d0ca61f140a7815d1086125c6e38bff1b0d0cfe49485ef04360744a278a83125217bc0ea80030c0a0cfa494c36f0bde086c63681c30e36000c19648c9859e04822f7c0030bde2a1c8a48a608c83015c2c48ca28bdf17bc32082950e2e000c92546418bde19040018da51192234e71b89789193088c38b89ae90bf142450348438202502a41bca85158109361268cd08edf266405a8a1e8bdf1dbc147871b10be210c3208003005614748b888c9106e0f842f7824d1b4e10dc21a905f049e3cd2464cda514e1217e001864110be2a1c8a48a831085217e111871b135d21461a6939b17b1210e42886411086217c28e842d14e1217e3208003005618142078ab911cd214632080031b4a2144216844b14e1214628e800304461c6c32089ae9087000c6d246418056190402492bf118a02643bdc2971191190600186410ef6206e38b8cbe8ef719043b7c003150e45246d28c628c83000c0fb871b00562ecca209171158d16be537830f14fd100658b8b5b06122bd21cdc6950d990bde2b08072858f23848a4414d9656263c5918b0d029a2c82155c28f150507ce3b785d8814315848df400f801e2df2017c0a110a1006600a8ccc8007000c30c86170b421ec430285b5052a00648f691490cd61bbc47085b903e6513c09392e710160bdc5d0828b005e050c0fe8339067a0d943548f4909ca28eca068b55152107ce01587b10b6a00648a488e10dde217c8f683d100060a5414b86190c2e07c40fa821b05161734271825b14b6254461e8a8f118e0c3446940f1959a2a545678aa080330a5c00182950c32185c2d0802b0f62181400c81f305560574541825b07360b1c200828b197603c43bd871d103510062d7827d12890b1e01582ab00061ec430b83d1052a0a5c0f9815d15060e6c30c825b00324bbc2da85b30b42181452194251416329c2a985b90b7a03b46238c891262190413742ab83e600641e88003052a4bbc14b85b50b66186430b802b0f6205e443a814f0516248446385af048a18a43758a83009e31cc2b080a90aa62ec44e08bc108de2f7a0f9c01907a2000c14a82970b6a16cc30c86170f6207c40f981f502d2086c039828b0b5e091431486eb0c6204d4027802d04ca0d6c85d4019852e000c14a802b0f620064155815d08921fcc38e80f10a550aae00c83d100060a5497782970b6a16cc30c86170b421ec43028179239a21d40a7828b124216bc04e859b048a16fc2b0925d0c521bac3208a8318e6278415586a925d228ea155c3651aba032c1638843178100660018295052e16d42d986190c2e16843d8860503e207d410d828b0b5e09142df864106ca2a0c3548a3a8007088c1478c6d06de186430b802b0f6218142d985b504b6000c8f69149289e054c4eb866b0556202c093894d071e006418f8145125224bc9c9851d080216a452087bd215639c48318dfd125a3e0a001c00314c32be462549e78196030c2b0465582ba11263f992be800731b42d0860500061aa42244003800616d4636836f0c32185c015865511a633b40698c650e2a073c49087bd18e6373ca0d8aae91a738dc3de8ff51c7240147f18dcf1e3a04044f34525824e1d3a001c6050b42000c3548c6d08930d6451d40038b6a16cc111828f18da186430b87b1000647b48a4944f13ae18cc093876d10160064494400386de18642da86170caa088c2d98c6d0f621814001801914c2112422581cf0196030c2b081788893103c0ea850f19761dec2924003851e31b41b7802b0f620d8c263869f048a1bbc00186eb19ca146422584410892027c46992bf23993396495861f24b9097625586b104b9338e2138e5f094e382a66fcebf084e3b1266ed0d7223114965358a8114da29d453c852514ed32fe0158b928fbf1f7c28c49afa2e232fa19fcda5052a0cfc13989ae867f0cfc5374cdb963a03fc5ae498994f603fc5374977943e256c2378a1688931e1c30f844884bb097440c4829930625dc4c4882912e9256666d8a7a91cf25dc4c18959131123964738ea711ca3ada4e7cca9139e16fa339c6731ae933466688e34987f16f461f4c138fb24b4255cccdd198927fe3028cc513fe2a746aa897893ff326c1268bbf182615bc4ff90ac92f300ac3028cc519ba25e254ec02b0c0a331466e897707ca260a1a1ca9d15724bcc1a14b7d88de2df266eccdd19be3342670c5891b35337e0808dbf20d2366a668cd751c5a00dc6688e1499bb372c0808e3499b711bc5394cd18b12334266bc10112e1334671a88af1c5926be7e88fc70ad226ba163cfff1d620b1c7c545ef94fe29a453d89710bde29ca665d0031e3a09446e74cc78ee642b2662d4071fe23f6478a90691c612c7e5938b1f08de263a65fc61b0be2111465f80a7126132fe1e4832c993311149b98931067123ee47d844a948729bc53d8971148629ca411ccbf193210c44114cc38f1e00b265fcfe11ffa10647f649af9fa236f44d78f10865b186c1ef878f1f750bde133891111c20cb417b4c8b94de451c53d439987560e64457477b991619443bd4cbba00a3d8c7f18dcf125a38e2658c7b10d3e1bbc979477ba84a1dec2de8c889523509462e8a9084bb443c12e4b55a84a50242138a91a2ee2d524bdc97b1521293e4b6846f149d) (ReplayFast.packedGroup 6 0x4ac41b8436b84e60fa21a2c5a908962c9c56f8b29142a2cac5778aff164a179c3888667068a0daa099c4d9026506460c8831686c3155c2cb4325864a393473984311cd90c9619290650866429a192c437086a417a190d0111bba104c796419580e60d820c8c35b064a06440ca832112a642a2561c1ff03fa162c9dc488991120b3c5614b4587060a52581c8411606076c0ff882e960706fc43982ae856b08840158315051a0e2c15a4925852e249256ed08f058a3eb2396cfa7058a41da15ac2b515ba1cb23acc11501d20a52262cb1b14462d7c59584c516b515062a0807e883b509c20e875916b10ad6106858b05692b0e7c582c31d6113de97f84f695673be41618fbe94cb2a042818a7a94632acc4fc49e98e265102040c08114f514de383853689d729e453d84eb150122a64548b17190e287a245cb5d0916267a4dfc0d30396228a497ca31125d194e329849e927327a42378bf0911b399c16c8e0a8fef1ec401689390199038e0718825137d0dc61b8888c89bb1fdc26e4a5188de2b0a4b7ca5114ca11bc4b74af195e22d145a38d0516052e1e5c78b168fa3262c4cc898d133e1f444ce4adb813203da4e2cdfd058a36e242fc9c510be2b624edc5f723251a9e1e5845e849b34a499a824c8b3308fc2cc86a715b527364e689db08d62f8a4e6c46708ea27325bdc49f03c92dd66c482571d852db67d982bf20412d9674082491b1902e6856842901712d56514847506811d863b0825304aa37c25a7c25304aa37ea44bc28b112e2192591c275191d2be61e28b3e95473b041618f9692731c9409a4567a49e24e2127c24f0acd0ad605282b4854710bc151419383262a8a57ac35324ed220e1b78882913f0d548c342898b8e0a223e0c229113d114627285a884a309443e0421d843a114249cc1f712711fee12b87fa90af012442b48fd86de23f23f7c7ef02f1192e54089f90c9629fa27bcb5d16a213dc50f4acf88c62472565c8b30cbe42ea1f6cfeb1fce3d7c1f68f1688c70f1c231496b8a062d022d7ccc9012744d4049899888db25ac2d7847912d611b42d74ac19af6095c7314ab986a22d1a559c35115012abe1a28a6c91f32fa4240464b8c9623e254eca1f06962c5a494c12712512a5685e8fe29253197c49482ac952302d4538498193020f7a516cbb518110de61bc8a2d08ea11cc4cd4a8f85620abc09791a885130a248e5429b850a0a6a516c99908ee2d622b3c6750acd19ae2a8866b02ad046e08e811b1f6122ce5428a2d116508060448200817300f405c4a8995120b3c9bd49c393863692544cbf326f52a1616682c9059e3b1a52ecdcf1b7e12946e349a786260c2c4d349ad8b160ab21a0d22527ca26b41a0896e94a73b0416c903093ef4bcc980486f90de390a444c8891df52606546929a8c47188c8784975930626048a5897488d311a418b4131826200b24ebc2eb064612023a0c9d708e611d44fb44638e82118a525ceb905b2404a1b8c3710559247601687411239290e689881a85ef0bdc0164a418cca470a51dcbc905a60afc74d49c594a6206a33ec70d0cf9246e8a887891236051246fc2e71a61234e12b93e8907b172432d43eb907a234c1f5446991c21a32199c9c511be11a20f3c1e706da0ccc24f4a3583fa07d40eb4a2f845e08f463e8bd322a1282e50582d5144f38041248f5094170b544ffc257049636a24eac2571ba1274e1258d8286db289c517836c8f8f1f1c45d4469978e274c23489d4930b261455949d793e611dc615474181de1d024b0c42d101617ba236c46d12c11a3634683168cd32ddc5bd8669184517be2f793bc838f071c0de820c91f30d4447c49c19b160c0460a8e7e935f0b4c16a8ed492f3367c1258de4929b3cc41248de0928b162438f492f9f260b1480949298c6e4bca197c20d065e20ba47dcc390aea15ac83348f9a7d2404a47ac2571bad206e5c38ac887d720f41f58a40866b086c40d4333a77e4f1c19a83330c6a438a307c5a70c1d234e52084ef0a0e2972447d091213212948274885a482245a421cac915422b2c4218aae854b28d4152484388e603fa40dc1df234e202a406d3bf25b51cb639687c5855e4ac4424472d86722d3c0fe92b118f51c563968b2f0e2a1f12396cb2f05a61cb238ac2c31f261c5478547c59cfa1c5475c472d857e39e474b871584964fa2329c1e1117517be16a93c48b5f25ac4b484711495138e54482b0885b2d944474211842216ba1e4c6cf237d0cfe39685d6861f08fc276869b061d0cb62a2854f0aa2202c4a4430f845e31f411f823d122e13b400d801d11090c06a2292011de6129476842ab901a40aa126c69d09c5061658680ff164d000e00185ef030a34f440d41d98ca60c3c1808b74830b06140ec80030bde0cfc1e4821b18da1c6c0dd832c830b17bc0ec81430282093410d800300560aac0c2842d28e2208a0c2c6590f7a332c8028fe320063c746e78565006e015c0c242ab8f620f241ef844b0372030c66141d983b217bc10d91cd03ee513c2f7821b00060cb415583a98e360a520ecc7b10bde46fc10d824d239a07644f380030e2a19643de8ccb1fc63adc78e8dcf07523ffa24bc49711e9194e5b683051745125e47c8e491ca111362138415200d0936494824d067f000c543914915050936126833f00063694469424d867e24a427285ef0a1e)) (q (ReplayFast.packedGroup 6 0x31e04e878717fa296202fcba30d19002e11080e9021a002c14b86ec801703a400583d7021a031c015802703ce0f4402f822103ee04b4a2784e3032231cc59d8c5a832303e462d81b712a61e9206bc02b21fa127c2e9840507d6076441180d6818f03a4005810d044200ac0b183d707a20a5c01388330322079c063831509c622ea0f3c02b03cb009c94c40c7832200ac0138221021a0a5c096831703ca1f1c14a8221052e1fcc086802b184e4edc85486f10daa20bc06389f683cb0bfc369849f03ca0b843e381dd8ab60b6425e41918442043414b802b004e04b45a283830056009c08680f9148e4a640c8835b0f92031c0cc90a90a2e0fac8f1849f17762714396856312a5037e7e78f97057a40c206bd41510d9002e074810d03ce002c02488fc81831ec4393400b8016079c06085c101bd0306005822102f2513c07480c107be079c14689c3021a00ac1c381dd0cb20d8c0f4822909c6081449e855101ae147430a873483d324ac28c8a43111107760f38387001608848e6944f01d203041ef828d1a56270c14b810d005603e41aa89ad004a24f44e083c503ba134c8c686bf09be0fac559887f1dee183453e41dda6a603e42bf86950d96145c0ee84d5049e29d20eec0f918b610cc43f8411084e2b72012c55f004a134409681dc83cf03a400580c1052e043411081e703d101c61128071005907a61ef8221289e05e40a88295151a2e9206fc65911650306060828d01d20434149800b01bd04ee5ae8509143d037e0258221005623f4a2780df1b4a2702060c29701d2012c005810d04420a5413983e9027615f4875893d0182215a09dc29701d20434025800b027608843c488b282770a5413983e9052e03a4086800b044204ec0f3c15d10ad04ee0258221127a43ac2a485ea81bf089402582210f3a24f449d400b82c6088407482970fe6043441981e902de00ac0f384d302760f7c0058315051a0e2c32c8a8d158647c406f819b1302508c10485c90d7a246422c8715082a0b4c5b242099b4610ac38a419b955e27e206fd1f10e2a103c6d8819b0d32462426c82aa80170a541ef829705fe0434110802b0cb2002c18b80df09ca1b0c35e890d18124db49a6840f04122a741f28b1914de32e494d4209a6a600ac07c8f2b1ada40246928dd681bf0c5c32c863d041247c406f8a11288e4bc43ef834484130b9c317828b065e471206fd0a914762cbc551920b04122dd415a80df095a275206fc0df246e2cf215ac42b0a7d037e5cf80df0b4e303c54d8c0284130824163860d1d8a12b4808420995422b145668a9b159104ee14b80e9021a08840f384d303d205bc5f09337052615f497381470cb2002c9d191f10d2a46240158345160a28ec597813b16ea0b0c12b8db4827704ec163860d06e63b120f3c0e9021a0a5c41981e902c605bc1908297021a08840f3831504120ad44d688ba856b4efc44242098da60f7c18a8a8d07160a3411082970fe6043445d865306760ad4406858b15720d9c1048da31405079e086829503ce0c5c2bf814711760b9c24c8c090516170c37486f10bfe0e6c9c382e1081e3cac32541e7862e1b4c0f388bb05fe0b9c24c8f2b16f50c860b1822101d20a5c3f9810d106607a40b78be10796012c149892507620a5c19082b511750c860a38221062e20ec3e393b716910aae51d8715089a3b14155832086e7128c815434595462db477b8ab30c1a28aa19dc2210fe600ac45d8a53082620342c58367041107a60b182ff01d20434056822100560cf41c18a4706e621cc3f98b4503220d6c0bd8011002a031c0cc820903d10b1e56a8aa7240a2822149cbe10d4d08262d2833b07d507a62628bab115103a61109179022a0a4c1a28b8923e60f5c2d080e901ca0824920802b004e2ac45ea91bd058e4a645798831111e10240f4488f805614344478bdd169e3a14188864f17ad2d3e5ae8b5b0c920c445eb48319062145a579c44b0839223e015941690db223c59042c7a8122f72149c221022a03a4073834522f200ac14983df26da270c90585450a9e155416389c085270d14110811501d2039c0728b8923e60824920804d0f822bcc14985450442245c149854f10d92bce110811501ca2e248f980e7009a1f048bc802b1b4a0bd44e0ca7b14ea27e453f8a771ada29841098c6a8f3b08bc63e944f239a1e7249fc31922051f3e5a78af28e6b2a0453a8a7b13f229dc60e8a7883bb0774127400b8a8a002a2f5d44f239a138c2f542dd8d324492127ce7f18e6362c180807f0e6a1cf486987fd1382093c16e87ce91af42ac21a90628c072d048a38b108b9319642e4865b0d7a151430188d6832309cc1f481908a830c046c581dd0a8239fa3efc4fd14250d1614b8bb1071600ac3ef83450cb21af449f828d044204548bc80e717422b1a442c89f0a311f7e1a28bb107160e0c1468315052e05bc110802b22f222ec3e2889f0fbd0d164428bb1070619641c5828d0da218ac32d857d0d361a6418a802b068922165d8828d062a0a5c110888517620e0c0b7822122f200ac2168d6d083a112c1eb8a0b1e552ec61108758921b0a0c4864ba3814a0cac9d6882e974315f432c86c310792a3e3178a8e8827162c209495380b2254a5a4d327169123d647a9022971f0afc16a8dba95df10c498f4953984a00dc9af443398b634940db441398f6) (q (ReplayFast.packedGroup 6 0x1ce2204c04707df0b34751439f8f96439c3ff839e840f15ac12b820703410fae2b583e984ae016409d43c7844a0a541e38dbb249a4c942a2854f062a25221e3c3c71f8634ac7d481a11ace1d9407c8723078e3f0c12b856b1a563ea445b829887cf002c32a43c7878e0f260058298878f0f1c715924900d201b400d8cf100562ecc2958b8b11750f1e9278dbb004b3f142b883c7249200940288f9104a63ee40809136878f3f14139827b1eae466c7dc43c58e86200a012c59500490e962b78427067d0e7e1518fb886e70114681811f01321ce21b3c6e70e361a321b0c86128b90cc62bc833129010d169f18ad086771b0c35e86fb0b6d0cc636186bd0c52310a190c9af14950c0e02b824902750bd62b88c90858f1ec400a801d18ca1d7a15ec54f0a8e4a9c44a42b5a6524a0428f42ab9e5e0b1478542939c660b3c738428d8a0e14045a042318a92151424841f582b62ada07fc183244102f605e8a1e81d7002c14f40bd8016256c05e80eb08f2288205ec00b12b6085c05e8a250a6e1f943c1828d01fe283450789f90462286c511830b260d03fe0fa8a2101fe0a3c509428d94460a34509800b12b6085c05e8a250a6e1fb43cd8ceb13f10a36005895b042e02f451285370fce1d240fa8a2104461c6c18a838d051e27e419e8a0d01b6042450d8a1914461994324805f23ce096447f40bd83ea2884005895b042e21644fc80bd01fe284c1c78315051e283406d8a23194a1f9c3a4810900ea18fc8a8832d0482502207fc9f901fe0c4c51140bd941e27e40fa8a210e2e002c4ad80bd0606288c65287e5103a50f41f141f583ea1aa4511800b12b6085c89187e7101e216c4fc860f0b4e391437082930bc2178c2b68643223d07d65128a230016256c4fc85a70dc2192450c40eb805602f4075897682f331d432c40bd944607d40058977143e285c4ad80dd042e05e405e810683eb17d4300912d051902f610b817922da037438685df194a31443f087bb08aa016465287e50fa60244018885b143628643328293017a120c39f41798e921f9c65240eb943e03ac0fa8179144211e4146c00b12b507d61468a1507ea287450c83cb07ae51d44ad8479144215648b88a23144a1c6c34482e10e6d03ae50f80eb08ba256c23c8a21079605e650f802b12ee17d41468a1510b228640bc84e509ce017c50e89e9097105e65118a1b0cca287c3868a190bea00ac4ad8217142a14cc3f287e1103a1f5c1558559144a315417f82b521e250740fa820301de0f4c0bc92bf08890ad61f083f5143a1a2426642aba54216842d983d107ba1a0442982ff0482000a149c28d13f20c4450d8a4114310a362398475144200ac4ad424f8e1a1c1c5b140a5905a0cc405285c718dd035e06b848084433cc470c8f38843b4b7447c42098b7a098a07ec03d01fa49ca102c295168a34f20fbd0532082107c82741e9886252720f3d4bf1d6d076642f881a836f433408241a58c924ad4898415189020bac424413b806a4d0a08ac51303bd018603080f681cf0bbc11f40e58dce18ea06ac70d01a9035e2e5826c81ab1c445af40c99dd60b6484e408b8dba4a12038c2e91746083200bc8791635002e14b801700561e2c038808b0016032405f80c504421cc41e486d701ce215a038c00b0192005c110802b02de058c0138071021a22f458181e7117501c600580710193005c005808b1712490437f800b01164904110811501ca24245c4802b0f16035c1e440878376122200bc08b002d01c60b188f0804b0a5418a823e802f002c1108017028605040128c5f010d009611087b110ed005e038800b044203e443a813b0ce2005c112854d045243ac012407182de01c2043c8570eda021a038c00b0442054406280c9021a01c487585490a9a15f43988b8b117a2c0c45d407187be002c0a8810d02c62e2c45e821d078e02fc0628833031201c442080c90056107494d80d50323306451d41518016088408a80d7146904ee00582210d4903a617a866d24b5035e1c1875881ab069421640a5814a19e42e58886818f0244a33406f8266105a005c08b0015017e09d84fd09f62892005c05f01d2002c654810d04421bb202fc06f01d2002c04e82270056017c36b804b018e0a343c38ab107bd031e06380e900160274113805f0dae012c0378221289e00ac1ef802725322b2a063c22100be002c074809d044e1b5c025806f07be4b7449e91cd289e2fa4654810d00560d940ec8027156204b44aa86c101ad017e074800b19520434419805f062a0a340c888db0f0d017e11080e9001632a408688331746017c467806f00560f7c01392991175017e074800b013a043465488330056012c25980d50762233c1cf822704422e8c02f846911764a1c63c406f879603a4005809d17d232a4113810d044206dca278179239a24f40a880c707a209cc146827b1b4a07a40378221005603e4541884303ee46eca45865910120f9a0fbcb8309321502037d1a504de43c403741e99b4a2fa496e833d0442513c01580f906ca2a0c52d8843058e076460d89410c1a32ba0ecc6c5123106de074800b013a2fa465481b7062a0a341c58787074a0d820dbc0e900160434654883302c60f2c1e88221021a233c3e18ca917460c5c9868295036e02749a6936d07de1a8451641b7881e1c520c8c09d17d20a341c583a50cf1) (ReplayFast.packedGroup 6 0x43ba0ffc29704f60c9c14a8385070e07fc642426d852e09b215ac03b0ae20ad2144c2970512035a36ac67503cd1a9694885ec883f10e420f46a18ad242b234cc5bd067d1a269a08bd488d72f2c4f2846b17d9184e92f84468847108c88e45f9a67e15622f3cb79004633620d5c1ab2061158e4b1895d12ce25b44b4914b12c90bce17991d6898b1924a2543bf843e075a0d5c1ab034e39c21cac8ad223501e636c889d137d00c608080310e7a1d1403c800910050dbe18d85da855b4d241b741ef86a22cb20d1c0bf03721a3c44e419f80560ab49c787c502561d3208cd1910bf21e349a840fb811e15bc1df83910b7a068c0cf803118ba0cfc40883950e0a1e7c07d90e70f96179c309881303de046402a807a893710fc6764467878e10bc1e5906c883f126c8758013002a2e121e3ce63085639b41e38e750afa463497384c4878f0f1c16c8e0e878f103c90b8e7502de0b3c71a42d7883a00ac23340cf8ac60b5c20d80cf082a4142067c3c705ae105420793370096354c84e82d91dd6074406743c785ae105420f909485af41f420790470ac610ac8439337211a1a241e38ee105ae407a0e5c1cb02591a5600580d28d13158c2159087081e1a060058cec8ac7158c2178a488ac7158c7314679a6e223420ffc1fd03fd0e7e14b839e87df0a5c1f744f38ade526a231c56926d503fe27980fe83d3109c0f4401f803e118a197c6f5065d19c60058c4c8cdb0a5c41344138dee104a32ac069124d194e1aa8d468c9707c45614643809203340e2829710a912be0fe84ae873315941cc433f8ade0cfa2aac43519c50dbe1b78c4888c70044231432f8c6e0cba224c29708910cb62aa832c84bb10c412e439b828e0e6a31dc00b12e1185612283fb0b59183e0f58d3a84db00bc13645ff94ee29fc332897114fe29ec53883c314e917ae02690ce8bc702f45488970895312a47a745e18eb62b4202fc0bd00be25ac5a345dd84361d7a2e9c035007e363a2e3c56b0aee41422d2c8510549079e77785c71b2e3bfc2d28ed5084e174c77e93e90492094c74481e71d6d174e2d288d31da916961eb85a50b8e365a2d2c5d31dfa169477745d39dfa174c12b8a7c8ba73bbc2e38d970bba3b5401b8eff23061ea43b5856f0ba608b22eec5d30b8e365c01585dd1c26335c77745dd80561774748804b196a3bfc20785d308763b942dd85c71b2e181489345dd9dde174c77f85bd0b8e365c0158605224e25c423a8a7a8ba7171c6cb85d304a63ada2e9c5d31dfa171c6cb81e704923a222e9c5c704ae365a0f3c3dd1b2e1774139827b1d223bbc77f85bd2336384c01a81e704be1ddc3d385d28bbb2d142ca823f06b70b9c45d41e78bba165417f8ca106321784141828106b6000418d81e686b70b9c9d88c67003a1efc30c91e283cf328476381e717160d6a2f0c23f05ce000418d8b451d8d174e1eb8eef23063b52081c00b02050b2e04b82ca8b9715ac306842f0b9343cc31045c78b8e0f6476a45c79dfe0f7477e85c704aa05dc75b45c780164fa402e840f0836384c77285c3808a51c22d2c60d1dfd15b615c80008ac7108c83e455fa71a35c22a0c005000514fe71881a91d590b2e87687ab00b2113c16583c08943128454a8ffe894312847fb84a51fb9128685e84a11fb514ae35487288a0304a465644f189f613fc98f428b853e0a542fb828a89a3212c2788b5c899b130c9e344c59c520afc71f44bd84361ec4044808502be07343af44b984fa2d12233cb1f097226642338990897311ac23a8b3489674bcc251c27d052912462898c648913108c88e80912655120e22e828908bd116669f844483ff07ec0ff88cc88ab373c1628db2889b00ec9a84433805629f2028c00900a20984139824081cf1bbc37384ed01cd104e37382eb06e11046636829888131c3c189944280db09ec085829500d201b41c288cc87df07441cf43cfa54e1f721e3c00b18fd0f0e23a91c28523082c480831312f50996011801304ca2192067c00b02d20574067413189622172012c1a7017900067dc81311f860094787824b0b1200046dd83c30e7a1ff462b8fc480033f1414881311f863ee401d8e2b007e3a8c0218fa3001633c4434843b1f5e00041e78fa88523009478781311f861624125856b1f723f143068b710b55089621481010f6504c609883dd1b7504c61f780251e1e015c1248fb926b2109c7e24025844a3f0c1e3827b1eae0a041398cf105223f142b880251b760f6c0988fb91f4638ac1f3ccc70f9500961e382251f860a442ee8281004a38ac204800b07ce026c67881030a5622ea204c3c7044a3f0c7e2803504f63d5c2de86051f720e941f7c3d71f450f9e678889d1d320832148c3c704f63d5c13983e71c5610246dd8fc51f22094c85d80350ae216f411687630ed2439c3d387eb04c23ebc046841105220fba208c03508763ee48c18fa288130f9c715804508210f9e1128fc3078e09ec7ab8273004a36ec1ed8fa31f8a1f2c058944d0eed009611280251f850e7e0b483e6844b08946dd8257078e09ec7ab827303421d8c873856b1f8a16f41308009027508961e3827b1eae0a041398cf11f8a1024098839f1c5504c60328225008a04440b5815f02e222b43fb8131041910267e283c704f63d5c1398f9108120e7c71584119f220f1c1408cf121760b3475181111a06)))) (q (q (ReplayFast.packedGroup 6 0x1ec448e4095812a2c4a321c6e115dd15ce01a94008a831ccc28c453f9c6604047f744ed9bea1ac46f941f7859a1bca0f4c1e903ed1246392874c80d305740b487310f620e7c32180690d9d121621a931e875f212432c42fb8ae60eba174c09d25bd0af68878728831b002c15886c9031a16a42258151057a459455642bd86aa0ac40c686c9089616a418682b10d9206340a886c50c7a0d5422585a9067a12141438b0d16560b5c1bc867f0b4245c2158c62f25110a6e29f8fee831b06341aa829f043b05440c6801917660d5436286bf172618bc158831f045215e430b86f9101e0bc441d8be10a810636317815100320aca0c4c4ed04810546317822903120d6435f86c50d920d5c8b2910305660abc011801d02aa08740c6879d053622440a882f105d249c415e42e9928e2a1a15ec2bd081908760c4862f06ae0acc157801d00461b1435f835905d2150c1758151043a0a2c14dc285113a0a6a174c62f03120d5c15782b302aa0d64248889105d20bea248c18906ae18bc1598023055e05540c6879d04d231943648229107615f4220426984fa09a20c6c18906ae440c31786c90566005400e82290bb90626317818d05660624881821b119612440ed489d8bea03da0c6c18d25164b9c2a3821b241a21cc5c146bb8f621aea1f8ca7116562c341f88b2681f7521c07d46e3a90e1b8a448c6c50d7e12023b6c76d04852036a278153008a2032447c1530dad22260058998848b15e43148244910f00d4124822c8edf1dbc5934335a20618bc3ba833506ae1962442c1cf073d0cbe01e856f26e90be6377832f05f10ab63458b7e844320cc110426b84d60ab439c854f0aae516a43ccdcd1b8a10bc6ba4877a7d236fa436ccbf01d521a6a20912890c3086c0058141058d217e0c6835303b5102610a840890bb0854a28485b8f62050c0ac86d690b30f441eb80f307ba000a42bd2ad182121564b18a4508de2952428cb871319212e0f288498e2e096a423c60d040d210e2b8923904591f6e3ed81e7058600023edc2c50fb520fe3ff880721ce1dac3e58f61034236aa143c287017920f64189436906720cc21484351e8920ce70f84271c3520c612382551e8520be88d809b8132026c3c44297a50e486422e88830f49068e14b81a280f30a5c03c41cb852e072a416c2971155067e14b819e897b0a5c25e4827852e22b21b9c29706e5029614b80a4805f0a5c0174179852e05e2198c29706610cee14b833a80db0a5c0364361852e0d8210ec2970439054614b815080e30a5c0384823852e20f240dc2971745205614b8ad690270a5c486480f852e275a406c297137d043e14b810e8b330a5c2cc41c7852e071a404c2971235200e14b8c948fef0a5c45e47f3852e228a3f5c2971909165e14b85968fbf0a5c49047c5852e20ba3dfc297186d1e9614b8b808b170a5c2c541cd852e07323cec2971715171614b85c48f1f0a5c563478d852e23c2360c2970d811e2614b88a68f070a5c48b476d852e21823adc29711391d6614b878e8e9f0a5c40a474d852e211a39fc297107d1cf614b88328e730a5c4164735852e1d3a398c2970fe518c614b86308c530a5c314472d852e1e22393c2970e711bee14b86fa8df30a5c37c44d3852e134a375c2970dd5018e14b80628a530a5c2944123852e048a240c2970901083614b820c8e2b0a0c7ad470f852e23da382c297121d04b614b812c8dff0f2c22045038a06084c481916303651b8625686e08def0ae41668e9e8deb0b3474b419380464a9c32d819308191bce16781e68973004c87242e985060a52043c297070612e40b38a47010e233c4394289824e104c0b3828905d11bc66c082491c410ba6378838b062d0a2614b82e900e200bc906827d0512186455846f18cbe19e430b80268db315ac4a246d7852e086c45046239722188a292c21b0d59106614b86e70dde1bdc19c852483d307a483f8419212d0cd619a87748caf4bbc14a4483a5de187c24140f38bea4bbc079451f887651c2215c10b1d7210ac1eb8ec288573afc28f8d890342168428f8b751d8a195c760842b0c1a15c43b38765221a1c8c88c8c350bda1b5a32bc5a10a3e2dd47628ebf0cae38142e5c5cb24ea4fea32bcebf0b42147c5ba8ec50c1a195c36c8ebd02163ae4005804b28e11b66762860d0b42147c5ba8d890b761054893465782163ae4762840f087210fc75e88911c09147e08583d91d71042e7628ebf0db23b0c0858e050d421e8c88682a31d1a1834213851f1b121bc4032805d0bb2095413d86a91d4a090499285450aa20b9c32b88ba82171b647618ec51d7e1834213851f1b121bc4032856f10f61e8c886911902163a321f3c56f07cd1bc673e8ec50db23b0c75f855b884e156a36cc51f07ba36222adc60d147d147e28f807516ea1b6228fc03700ea3b142b78cdf1d7e460c3d1910d0a3e181430b86190db2094c2ad8ea501ae446474640d7852e2e3413d801b01ce035a12dc29704b51bb637989ce8a3f3b1466f8ebf006e460c3cf90e70a3e3b049f4807500163b142ad829904e609ec7468ab107a21f2c3f592ef1c0a32f475e451f9d8a3afc01b91830f46443466f80750ade002c36c855b0532165413d91591d1a079c358851e8dc312ac0f346d99d8a4fa42138ebe8af715ec87546d79cfa3aec3e18e8c872b0a5c1ca43278016) (ReplayFast.packedGroup 6 0x4b3c85d41bd831e06ec0de81c702de2c2c10884d11f9d071e0b7815d0282050c10d800b0f6234f414a829f0c4e1c742fb81510e2e08340e3801b0eaa06ec0c786d3253a4a1c42582f904de0a2c032852104ea2c143e7410f8376073c0e9821b145e1bcc0874615838a0a522e2c55712aa17121fcc3f9088915ce38b86ec86970d2c05e40bf887e02fa271c63309c515162fa867e80d3002c03443c78ae244621abc545078d05461ab81508ad3010c2b945518afa4a52187c1fd061d007e00e801e8a9300ac353425180ae0942297c7b10c29146e2b48690849b521412644db84961b62074c15301d10f1e2a88af8861f07c440d411386e20bc408942bb83ce000415d87da847f0c3c11f4325816a2672191ce73078e0c92137c27f04de1a5c24042918e32227c94f86cc82a34ba4015815111e508be1eb876081c7038c1eb83d90ec229c2071c02b07ae0f6454394410f66177c37485f30bea17dc4bd820b0646369411781890476146c008801d02ae1edc875854901c61de43c8849909b617e4899833d052214bc48044dba70e136c42287ce8f670f5c30d871b0796195c16b478d813a4e9a285c3dd0d1d042e16682c902150a962858a3d0549020e2d980828f17185c122456d8ada2f7a3c1c0430076391a28dc5f70be617d428d93a08eff49245e640a7a62e029c10646e3939a253a353c5f70bea454a208cb19005626321ddc0cb009d0bb66598cce828f051c4f49188814b19bc13d8295077609d417682ef05ce0e2c1c4802f014a45f21ddc29502d6071600584108373051c8e7809d037207143e0802d077609f409146a18d9e0cd21bac3f706e919c621582cd27b919766498ff28c6b18bc0c6865c8bf708c48f145bf92663dc22a6c1df1afa02f205ac0b501791416005851e89bb1a74401441d93ba46fa20cc42f078d0c8e4d189a0835706ac0f3420389b627ac29d41a39bea41c41f4909c80f3012c3db807882271204191873480f3012c99985470a9a1a5403c81cf0226068c0b790ba8347073c0dc892902de10640d180692291072e0b78a88822748343384079822610b403c93330a8e453c05f86950226230435382d682271a5403c93330a8e453c2a4804b0b7e080c35382d70b7e002c63285fa817f01e428b8079076e151c8a7804b0f6e0f5c1e581d5017e145437e933f08ba107205fc04b0f6e07540e8842c80f3002c05f804b0226080c03c412d97b611e45ec41138a3e02fc8808695039607540258cb5277e1edc1eb86a7270a51041998960821b489c56c8505159102fe31a83d700960f2c99985490a9a02fc28f80d110722e9c92280992882301c09640bf831e043408980bf025a27ac55a84dc8c6b012c9f780d3269a2f84086811309c22e9c31a812c8bf71ebc491894a8b7f1e340e487f28b330b4c16a81e68adb0b3c2b644e385e2138a003c03b000d1346268884d16810a864b989a70541147e025851e899b4094212c6b120410e9600c90fb10c90cc63c1818f0b310a864c389bb060e26a2112ce0b1d9610d4776411990b6149208bc1172231025e3bf86e2812744642fd87ca80db3ab40368ea707ae01b404b8ea680db3ad421380930232183475986050ade361c40887a90ed60e840368ea505aa221c0f38e7b0af2478a049c1190c1a3acc302800b05320f54977809282333ad41508e8b044a380c21380430232361c1d293e90b7209243ee8e7a8233089470182a11d16010c213809d044e011408892df067e16e408c42a180863ad4134c4270d3108961348d87044a3a2c4968eb4844b09a46c38101044a3acc21483a10f6621ec0368e7b0f523a942ca8745057e0b5405d8e9303ce22d47554269844a0f74759422587421a843d1910d04d23ad415182251d1601946188eab01524e7a134cd8704ae15a408084291a490896753855b1cf5046690688b10b7d031612b85ca812f3ab475a83d91b0e3acc306820707963aa2036c1191d1601b47538eb5018a025a08ccea7006e07fc73d82491d6a3a9c08c87a90ed609a2036cea7006e01d403686050006186430b87b11d6a16547568245084e16e419f406d8af23a9c013858f15621e2c8f18ead066239ec1128eb11c063a9c2bb80370af23ab41e8842507563aa43cf87a90f46434c3b5910d00da3a2c15091e30c0a446475a42a19d4e15dc4438e7a80db01d40368e7b000609245588c9f1a2109a63268ea6823315bc08c83aa845315c4443419f843e217a08cc11907ae0f641e58eb31b0e3ab44238ea882333a9c062c4271d59025e0f385750fb6025c63988e5099a1eb4755409783ce3a9c02187db05420e9c3d487a30e8a443439486b11d62046470180c5012e3aaa062c43d1641025e0f38ea704d23a2c2de80430aea1f6c11488b3012e133461f83a70c0a1e7c3d190e7221a08241308729063209cc35486b1052a0a641b18eb1043e0e1c062819e899b194463984cd0f6909a645987db02ab0c7c2df809d1286155c13482b30f921f1400a81550eb61fd22a0c16f11750ca62a0851c847f08fc3c1832913a1203e0fb8c96878b04042b88c3b226e1da400483c48eeb425c35990988d1f0f5c00140c58382031405f868f0eb51d3635e86c309011cce36f82768e4f011c088811f1a06026439346f395ea0cb2367d217009a18bc3ba85131d391b165ac9147163106de0db8ca48cff)) (q (ReplayFast.packedGroup 6 0x88c00580bf000e056c5d9814718e251043c793a702c61cc20a3c00b0032050e30b825b004b0dc445d400782de02fc2078177051e0e0c38d8315044618140a181672882186c1ef89d10be2058c13680070d52051c2fc802105624a6c79594230d06152c2ec80250ffe201c8738031216a3612003c0bd0cb20bb40f38007034e1bc451841678706185c38d825b062a059c2a0414387a21c6c1118c710c3617c41e58bb7003624c43ac40bf82ee0a3c1c1871b062a088c04080bf077e28d479d811525f2063c0c5833102860f2c1e88870828702043d882f707660eea05fc08102ee0a3c1c1871b062a088c00587b113ce032c0e080bf0c360ebc0b388ba817f185c2fa823b07be050c05f88c100e5070638d83d118e2186c5db85f10eb207040c7925f0dfd0016002934681071ec404140b19c4e02c47db41eb887611720efc081239d076e8ab8798838b30441898ac883632aec1898be6833f277c4d9831312f9060e184823282ff17943888c5080df01bc2d44165a712093428a41598af20cec90840f39a5603ca0a5c82725bd05262c485871e7d03fe07f8177200903fe0b681f6808f02040b28159008e002c39880cc816b15c478c40b3824e02040a240af96b202bc5a1800b13362d3410b837901662d8489887e10fc61fb43eb88170f3603fc05e814916125244345837f16a62c6428780b5067a1aaa0a4c0ff017a2d0c005899b042e2d340598b6122621f843eb87e50fa602bc2d7837916be19940a48b530a1e1b6a07fcb430016266c10b80b316c244c43f287cd015e16bc1bc80ff16a60fd40a5817f1611052e3838217036102ce00580af0b5e0de405980bd01fe2d4c28683f525860b749d1862d0fb103fe5a1800b015e16bc4cd846f08ea085c5af8183169a11fc27e8aed0cca452c44d87e50fc20ee43e987790fae4bbc25f84cf01fe2ba40f6882b0e6502ce00580af0b5e0de45a68b431336085c10f923b07922d4c977847f0772226c5af40af80160a7c5a180af017a2d64059835306b22c245528b6081672d345a180af017a2d64005899b16be199465287e50fc21f4c3eb80b3165202d42878b530292144c5b0414988fe13ec22140b596be2d640408b43169a067c0d98b09031e452c5a940b3969a2d7c332800b13362d6410b80811686103c1378b6103b631548e481b303be0bfc8df818b195502be5a1800b13362d340ce80af165202d45ac80b302922d840ed8c1d038a140c5a9833d0f022c22057c0af16c20526005899b041e2d0c5ac84fd0a621f943f1881d22c202cc11192d716120e3c1aa91b90cd20bfc13b8b5e816706740f586c4815f002c4cd820f16862d3445f850916b2240c3f287e70fa620743a48b5f0cca192494282bb23ce07b40a4814b25c2042405980af04b21c8215dcb4d16862d6460e8b530e0e1424005899b041e199432491e7098212fc1a485a1077211f4584931324ba10e41fa8b37251e3032152c623167d09de327867c84df002c4cd8d3d16be0bfc18a8b770785087e27d84e716c248ec5a941eb86962c620edcb610a3a2d7c10b80f90102087c1bc8907154a2bdc5848315101a213a05ac0b51651073e3ed82cf0575066e1a682a50b4905f63df8188820f1394083810d03360d640be8a7909d229ea0cdc19b14e906ce04092a48337041c08684e509f213bc569800b081e2694471818f0102086c92a81db013e08141de829f10c21c5c3ef417d843e063c04081da820f041c0be8507159105f65038107881e2802010c4e514f6066c083817d14e2143431d81b3015a2a0453d817d14e202f4109847912b229f41fa941d00421fb43cd8aa914de1c6c8b883cd233106ce5408a7514f605f453880bd0426002c4b8895907ea00843f287e30f9a45840d98a6d02ff497423e834682fb11d4239843312e1041e53d84e5020e29bc09cc2110c11041e0cd80bd14f6084c00589710272143453885e314ea04f40be810703d6036c8a18a690e220a3c53e417d8e921f9c5768a7e8273002c4b8819b098602f453d821311021394540870712061f843f187e70ef21eec8b088170e920d443a98139038a29c453a86b90ca204f48c586df0d0e149c6b281eb02fe02cc084817d14d2073c91b8a72839f114c4fa946700b24aca0bec82502fa09da0e2c7070c1e4b8a0cdc63b14f613940cd8a7d230a1fb43cd81c514de08442ae41c788c229ca0e2c4e514f602f453c81830a3229d40cd8a7d08f246140e2833d0fca207453f85c105fe0c543278a6b0cce43520e2c711027a182a0cdca7b09ca066c53791d5069629ba0cdc51914f229ec05e8a75027a060c147819b23f629fa0cdc223067a066c34d889f071e4a9c9728b832039059e3d886170c321bac04184c7055d056e005816702b611220dec2c31b6906ee1cd81d51129050e3d8849082831334813410f80f20f7a003ce4310de3cbc6ef8007206902060a0814302ba05bc04088410c4e0a541a981c4810305040ae816f037a050c10d81bb041a189c0e3835d021e09bc0e781d30e7206741c6865905da2bc47b190051e3a3ffc71c877d010213ec15a438d828205740b781bd0286086c0dd820d0c4e071c1ae810f14c209be9699148837b057410d8141028606ec106862702de18520ddc16f0286086c3d881bb0e4a06f40e2838d0dce09bc11c914884df071c0dd865902de) (q (ReplayFast.packedGroup 6 0xe0c0c68b3080b7016c7ec82cf0572021c13b905480b7016c081408d80ee3db405b900902aa3e7c16182b9011902de16482d3011b3f640ad8eca80b702dc02b905100b6378412b860500ee3db414a861f0e3602345f5861a816f015c828805b1bc2095c01a85c700ee3db4139827b18d23cc202dc057150e00ac30280771eda016c8d280b7011a2fac04e89cf008a32ac2b9871b088232dc4759008816f015c82880771eda09540f18fd904f649343a7827080b701d402b802b00ee3db411380b704e609ec13f827d04ca0a3c79881e314fe016c02288b105d1016e02b90510b12414c723878327f629bc4b884db0ec6016c8698183096902de302805700ee3db430f82950e36186c5f58a9f03c6023682990410b76391c20b8620810f01dc7b682c90572402418f8f9e80af0f7407790550aea378401a80570a9e16042c985951e7a3cc44a6808d04e61c7a02bcde1006a414c077905500ee3db405b86050c2e186409580d71e62000c02b812f04e6070c8048087043d070e2ba86b30e3e14f417a412fa0a603bc82a808d168a151c804839b0d662a0206bc6190c2e03bc03b8f6d04f62e340ff80d7052a006c8048aab052228c2095cde100ee3db4129894d01ae3f6205bcde100ee3db42db8547185e3cc407790550aea0c0a046c0771eda187c3c38445082e29c203bd053011a402411480771bc205ac095408d80ee378409580b70ae2023472387831982439c3b1822d02d63f6412a82cf20a203bc82a408d80ee3784393812a80ef04ac05b85bd0ae200d40978e4703863f64129822d0ec61da4873873b04c600240468233201201dc08f4233838608a61648fd8812f025c13c41c3825604bc0ad8e46825f00d405b85711982439c3b181a1110e08b48288f3104a603bc7ec905517860b5452b900882573b2c0958ecb025e41440e18de1034202dc2de876321ce097c1398b4504d904be077812e838705dc11a412b859a3f6205bc1c3016e391c09580490165087e16c8eca82573b2c095812f85b24152095c1c3016e391c18c857101de440c31790511d9600fc10f8fd90a860acc1578f3103c604ac09782db0b1208b43ad87630eca434c391823304e60c54352421f83860c64881821e83873e7c0e182c31d95070e05b8e470636221480440b7815a08a482a80ef20a202dc7ec825527f61d9c88681c3231a16a42958658846b3f6410fc2cd1d95070e05b8fd90592402205bc22920aa0c6405b900906363e7c88182d31d9502de82a80ef20a2023c01d8383016e09cc3e5877721ce1d0c3b181a1097637840f1816b0e2a01941408ecb099220b414f81c3043d02de82a8571046a3b2c05b88df05863e7a05bc38301de4144047803b0ae23cc40f193fb0ed21d943a18723053e1b241af819d016e03e414c86050bd90a7e01d80ad209e16a48844235a0aa03bc828816b1bc208d41288f30846b415407790511a560fa481d4229863215c416c8ecb058a3e7c093829f08260acc967863705b60b9c798816b1bc2253402b8229046a1d8c13990d3182a414437c829901f244da14fc2cf1fb10a5e3d685a884ef440c7cf426f815a09bc22585a9165909be5ae82ff09ca182458e8007150202bc8c287e5103a0bfc18a8b6315f6169c1f1425b95ce4b548c2409b81364b7a045c08b10cd091616682b91d4108863b8873b052d08662e684b6832b07ec0fe819483cb155c315862f18dd067e4f0809f1c6d05965b983071735053e0cf8165029d07165aa904883631c3433d91e10a69056610a8219133104ce241859a81df0f5c1e8800b01de15e412d815922b248442c884410896027c099416586fa11bc0e2414f83622e52099c7b102661c4c37c41338b1e2ac414c829f25de220c20640ef87a21ec4077813302ca053c28e85170d7a1b0c26a84650df609142fa81e4829f03bc1108c791a521ec40a7815884430f44077813325de0a5469e800702b105961e8813325de51f2099c0ef02660564077857902ca185c425413385ae03bc09982bb04ee03bc0ac85b3001609bc1ee83d701a645340108253049238dc11086550e7909de07781590b661ec42888276857703bc0ac800b04de0f741eb863d0b4214542029169080e14a48a6801b0cc20aec12982491c6e132411042bb94fe29ec4d88970853b135474a8023080d0a5e79e807c81df03bc90885b3057603be077825b8f62096a077c00b04de0f5c2bc82970e3245642c780ef0b5216440f48883013e1e9214bc00b04de0f441eb8ab10b520a74977833322ba07a2077c7190f620f442bc91590b1e0ccc2c88357112203bc14b42bb8f6209de63c814e84df1ee412d81e484db0b4c804425b8c2e18642d992a7048909660018f9d0475093649f8db2847702048df421f91220d7a0f6c0810a4907066eb8f25204600d402b84da835702042f5418b91aa399a0adc08102b5059e0038294829f18643c54119810a022408c414789da37ba0a1ced71dd60fac6c74135850221cc3b640bf829e04d2012cbe90c35001e1c1871b062a002c003802501a631940408143017d00960b7800702ee0e0c38d8147009e02fc2d985b50c2e096c1cd80250a4a0b940cd85a90f7a06ac05e4025817e0e0c38d861704b60c5400e8024828f0f5c05fc00702ee0a3c38d831505fe002c638944113a20b5c94d85fe800f05dc1c1871b062a) (ReplayFast.packedGroup 6 0x87c397813b025607fc47a82bf1f4a3ed41038db683f318f40c28009005207e43b08a7f00ba334a0fcc029030a005c00486050162039c16a80f3968a23d2073c5770c0a30ec02e8765213607e483740b18aee0ee4695929b187601743b2909b21be0a7a014c2710c7a15dc004803b030a005c30280e707564fa416a87a3058a443401491af05ce3e540ff80b080532afc88c82250051039e1388577074206148a68e5501ce0c0c41940e78b52103c00b80f301ce135c37c42718742061400b80032492007413882cf1c6d09c631e82d50742000c9f480b70ada185c30c8112844b2d1421682890bdd06161ee8185002e059a0e1c5bb0b7a0b9483e4185802e1814004818500ee0e842bb8435122a38dc12a864d0eca1c8c1124185802e00240c2827127d2070c41e8a890e2a49342ac8d2884e318140648271213618842dd861f20f909c62b5803b09761d9c3b2910d0e4617b42d5853d0b02175c9268f44830b005c30280090076061406482711ef63de42b584bb233a1882138c271189e426a138c56b18761d9c3b2910d0e464464112d36b0bda0a7a0c2c57707561ea43d1876b221a061488c909b1fe6095425d41859ef2271c7ae413b886a00f434c405399ba1f2a00bc01707ae005c1e892ef07ba03bc02988c3067a1c5c2d9802b0f6216d444a8057051e002409d8185086a299c16c822502de074c04685e2830b0a3c00b80ef00a6230c19e83dd07a24bbc09d87170b6600ac3d885b5112a17dc36086610b4229c44c78b0d08122caa09dc7170d5245cc3c180570c0a00242078d490fb201f41d5807f0f46322c301910d0bb22724327893680fb304c222405380a6005c0778057001201f4176807f8c0a427c6fa892d1ef901f600b83d125de014c30c85b50b6617dc147827b118e1a3c17f807d030a11148e892d1234a1bac28784212915014e1ee801780a605dc00b4053851e1814004807f1fe600ec0298057052250d419f883d0b7a09ec7ae407f851e084200bc5f70ab20a3c00b87611312322c54181530476320200bc2ff0bee156414780531312005c03ec5a90896061200bc2ff002e336c2728bc50c9219641174053874203244c44009853a399c1a88053056e0024302818b0c9a1d94391846304e1014e09d8e3100120adc302818b0c9a1d9439187690f4e1cec1d087831af601f403f8be50a72014c22886771cde29ea09dc009056e181409d818b0c9a1d9439184631ca61da439d8e3b1cca15dc1d0878305fe05dc6bd807d00fe0c0c13180531c361abc42e8bf914dd0ade14e834d1ccd04ee14e8e6700120cf409d8d7b056e0ccc30887150ab2196215bc29d1cce0d440c5864d0eca1c8c14e8e670012399430283a10f06098c130c6a90cb104ee14e8e67027601d40048261051e322a14ec2cf1c6218f415b400980120f22130c18b01de398c6bd857707d60c0c7298d2b1c3504ee03a80ef1581002614e8273015e0f441e98ac11af6398c0c585771cca0684181813b27d21d8c70d80090ba2439c3e182611c450a7614e833381de399c1678e31056f05bc446429da5de062c1d083df02ee3994731818b074238c412a848f27d20ccc2078e550b520a740b6855484e30f4c729418b83160d4c0a28e4704e205bc71d8e27056e38c21a9ce471c16062c2be92e70586389a0c5ce47031608d4446435181de398a1a6c0ef1cc62b0412a81771c610d2e0a98007051e1c6c4898480869303d4604830f10e50d1e040841c8677362c0808496866738c41678e668663252c2b68a89024e044a183c3071b810c6e5648abb08de25f2184ca4f14c507666d281d907d90c1e2278dc2860b294456c42f78ce20b24179c2d300d9061e4358186816b15d405a42e9814e1032172c61f1ef10b7625884a51dcd0aee179842a8567186437c85b509b9091e1238da8855f0b64776429fa0de34ac7a2429180ae38dc9f4427f9ef610d47114279806e0eb213bc7a116b909c602686a084db40941eb90230aca0f646eb83cb07d24052131c56521e60bd2125c221084a409a0e5c145039508ce2de8f7283971aa432c81ca84431ad43ba414582de015c110804d016602040b481450e7e008c119890b0b3a1952119c08102d2013439f9151050208f2110c057019208cc0b782211e2a3d1c2be92e705723c32110c16f07ae088484e8ff10afa4b9c15c8fb4844305bc1108237809a02cc2b6422187b205bc2be92e70442371415c8db6844305bc1e5822114fe15ac18283e91fc9088601a85890796088411b423382de08ca11ac04d016508ce02b804d016618f42b642278caa1cb2064c0c900ae05bc113422fa13a095c6fa422787ae05b43b040c980ae0f6402b822f00ae078c11480c905b237d42be8226819308a494d825705a60b0c8118fb5019208c431a42299b1e095c775422785864b9c6db421fa47a426a0f1c3d700ad02c60588fb7078e3d520e1c1ff168a20f20c1cf7904963c12097c76101de021a095cf7904ae36ba06bcd8f04923a0a05bcf851f9502364e48ff2810f37d41298ff480ef0f6402b405b98da0a52012c2950e36009202bc05720a2016c12b82551bc205dc7ec405ba0a6023472393fb0ec6434c02b905100b6402416482d305aa0afc7ec8ecb20aa3e7c317865f0e5e0b6c7988c1502d6378202dc0771eda016c76582cd05860b647ec8f9f20aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2c0ed80bc80f700cc147800714f6032403d809700fe3fbc04388c2812f02c43b0407b8c7a03bc058812e806700cc003803300f603bc1478a7b16ba032403f8ff31fea1acc7e58fef010f00a41d080ef005607545d9924912960dcc001407f94f6185c077871b07ba0cc46d0407b8e36009430d80071fe229ec41887150ec100ce14a80330d262c5a019cb170066005c056802b13322d74384885d01ba2cd41e892ee8067005c05680250056510484a924b0e022d6c58b8a7b13320564189885d070203743cc8b350e96118408287f1087a500c81180d304f64bcc13b4025805618142d08025051e17dc00b924b0ab202b43808033042201ec58b8a7b133205641c082571bcd01ee30480e680d310440708b1c806701a42d08025002e02b42fb8559006600ac35b8b6315022d744cf8257036d01a603485a1004a492c3808017015a17dc2ac828f04e600ac302809701e601fc03a82570342070403d810d0ece09ec02b910d010d01fe2d08025051e17dc2ac8017015a00ac9258701012e01a46eb83d900ae01ec12a807e812f2d6c58b8a7b0626095c04b40f3a45a039e5378411163a095c070c105042e433493640698b4200949258701002e02b42fb8559051e5104015833d00d2015c03d825704aa01fc04bcb171332379c1bd407f8c0a451c58d8411163a23fc588407b94de29ec54084f1245901a619e83a10096147c24d80c9027629bc53d84eb2459009601985a10c0a01fc0c2802900ae0324073807f0052015c0c280330c0a03cc012855f040e0f2c76b402580fe002401980f3086e18142b58029019230ec3b3910d08461d94391876321ce015c01d818502560bd40128cc10f960da434580691bd237bc20f8ded072e047403d80e10bda16ac29c85830b0a1c0c04b406981e601fc01480c90b4201a4019402580fe00a406485a1004a061401980691b5d04ae03f8009005203242b58c3b0eca1c8c30290f281e701fc0048029019215ac61d87650e4600cc30285c8810f168437e80330ad65104015860502560f1c29d843b06863d9203fc5a1030601fc0b3876080ff021c07980570c9a1da43d3802b0ad601fc0c1860500661d9c88684f3004a4fa42188043081e31940d185bd04c20bd20d1c0571ee63ddc6d78e9504f2129c7ba41838b4202b403a80f30162015c302864d0eca1c8c231802b052a25c4534871b020a45c43a3920f14e502c614a871b0c361c54003883c80ff168405882950e36186c03f82290e2a2ee203fc07f02b61d8203fc02b00fd02c60798057006602c49f480570056103c21881e928e63ba2058c0f300ae1814019864d0ece443427985a10056060c2078c7f01623b720c1d3e900ad04ee3d884e1248a2eca095d11d078e3dca079c3a10192021c2be93370056147c05680330b4215aca208295110225c4534871b01b6186c8b88a7b0bbe1aec539821725c2187431692650e8e1d2410185bd0ef21f9c53c882526164c240d6408781e60f6407980570256015c019802b27d2103c20d85c301a607a40e880868257010c07980250066168430282950e36186c38a8183107a16f41ca840f067d03ce01280330b4203cc095813b00ae068c11782d90451068e32184f5091d04ee09585d3006618141d080c9027616f417a8147224e103c03c413b9d1e0b647be412b806600ac302812b00ae03240e581450a3e09b409d85bb046504ee17a803505aa37d2095c0330b421814021813b04ae04ac1178def0b7a097209dc043006600ac302813b0b7a4fa417a840f1882092a09dcf7d1eee10c4358839881e70fbc2d085d3004a00cc0158605085a126c6768057081e0cfc9f485bd025502c604f83a91525021e9da82d9210101fe040866d25bd00962d0807f013a009203fc0330b4215ac3028009030a00a402b80c918761d9c3b2910d0e46108c05885ab039614f42eb861f1dba37a4034c07f010d00ce01980691be501de040839e806700cc03b40698066015c302820701e500ce01981a305fe0e8403483d3000501a60198069034500ce0fc8ff30b4215ac09d8f450052181451f840f072a056c6f980331dd907e683781a31fe618140bb87fb1be5068e837856b0c0a09549b587fd0ed61932034c0290b4204ec16680691dd904ee5fc8ff302ee087c4c440f3879641ba019c0750b42087c01986050c81039e0e580b0810f15ac09b9111059a252c169865d0a7e46347e5407f8c0a00a40c280570162072c03f8086816300249fd87650e461d9c88687630f5615c401d82630bb217546f8840f08ce033c29e85bd00b20f0445c8f78810f00249fd87650e4615c40c280170c0a363c77582070bda3b5c6958e8280ff0b6416982c3010e03bc03f842c810f00a4064800927f61d94391857100ae005c30280871a5602c42f68f4705623c32058c5e905624272043c1850c0a01fc80a9023040e375a03fc017168900a60c28017010e00a403f876104520b4c079407f801201740148185002e426c6f980e71a5609447a24029805203bc0c2801700fe0022043c185002e00240fc80b101de01fe84f805d00fe089404340b183f215dc1d08185002e181400480b10ec2017484d909f18764fa43b187651caa16a487387230c3e16ac13f853d233e463418c902522060afc7db40e781ce0022058c1f9030a005c00485770c0a02c407381a32536) (ReplayFast.packedGroup 6 0x741ec900f1c7e10a402380430aee002c1d5879f0f46042c59790e7221a3f440498f6910d60c3c906882c808f00740b580b6806300c4023801c8063007401881771fa100c600e83d90216403a00ed033003a014479580b10a0a01447958031015e408c005863b08e2071c14c4051803a15c40188ddb006a408c005808d015e027c8778f690b7a08b43b190e721da014489b847708e2029204fd023078a38fa046c08d04ea00c400590ef013d029600593450a3e407a04fc42b165e0b641738231206a2a3c4f1401d8ae2376c811900f084e20449f4879f0f463cac87387ab221a027c7b485bd078e014400e84710d0900767958275014a405c1e08581011a2cbc06b82e726fa40d400e93b8814b3cac13a916b01c1014602c80510b3e405a04fd00f2046109c9f48f2b064e00c66ed8035204618148198571013e403c213881127d21ea43d18f2b221a0cfc88c85b91ed21f74018409fa066408c00580cf01ce027c2dd901f0a3e218c71f8f2b01b5027e00590232066033c073809f0c0a376c8938f2b014a2cba073c09f206618146ed8f690b7a449c070c08d165d027e00590232066033c3028ddb013e407c28f8e3f01b63cac4318f6923024a041e3409fa06615c43028ddb204616ec88e91270ffe09d4795809f22d63da41659016819f106428f80ce81b702b405840d785b210aa068cb210f5a111205bcfd1059e084481a85c10cb102c68198e3f204602c41ec83c51bb502c671f805d201d027e173866e813301240dc4097857a2062018c0311c7d02360b7827480b70234016840f07b2016a016c02d011b2984044808501021ec4447894728822a1c1a5914905020a52016c08d002e021401587b101121c9404083d907ba0f4c3c49317005a15242ac861b0cb21c6c14a8853039e12646398afc811b00ac046804501a2170c04c9477012b0b5c00b408d811a0a3c5938b0d228a1e643f48b270056263c10b821b01021ec404280890ebe13942998b2a811b086c040802b0f6201d456f8b27131e036c10b808d05ae4a84044875f0d5a2cac272833d040a468c596408d8056263c10b8109063a1d2458687e718da0d6429b8b2c810f2e744de846f175d01fe41b807b82ca0c2c1898b6a80d32ea44da846f172d016e015819f195638da01bc7170fb100ce111826a80530b7495b402583fe05541b3401780d203bc03f8a89005202b400b803709ca00cc01582ff0c12001c4c64017806e139400b8033042e49b43f3874900fe025c082807500b60bfc003803709ca00cc3048025012a2c6a02dc0b7025e1acc0464017806e139403d8033002e02b402d81391639016e015899f051e2bac1279296802f00ac01b84e500f6267c03f809701920e84004801704de016a03fc069012e032401b807f051e0e0c0434029812e00a4064407f806e1394019833d245a01ec0158605052a2c7420880170e0e02b43f88e6f08c20374587403780d203bc3d8807f01620cf404f803701c22d748a38b1c816300dc03480ef0da62a2417f800719b5027e01b806901de027c17f80b10da6001c04b80c9005202b4015899f020a1d243cb8b1d228a2d72058c09f05fe025c0648029015a00dc015833d070602c44cf8b1d020a08540d740b180d203bc3d8807e813f01a404b80c900520e84077809f00d203bc544409f929600ac08f8bfb188100de03480ef006e0f740a34037813e01a407780b1012e0324302803701c20a5400b80d702b6189427f84fb01ce0abc84f40e78d521ac461f8f7d16621eba06bc07501ad038603a809701920e8403486190c2e03bc00383310005035e097808d0d62094c7f740b18442050204fc069006603bc04b80c90d52017c5a080810dc1025e03481e300d2025c147800718da021c53f809714f61c340158971051e29a406d83a1013e29c408385a9015a39ba04fc0690056025c0038c6d074203bc2258441013e047c4a5409784222622034c0d7012e00940158069002e103c84a8c7f1dd633b4169902280d3035c0198025212a025c00b80ad0bee1564147909b0c0a02c417f8609082229bc58e8b1b161a01a410b80c9087a00d40d28c5320f9035e04b85f70ab2005c13980252882139406b80b101c23de413d827d01ce29ec5408a6509d629c427880bd16d210ec02b40e7813a00ac3d880c925360e8402283950296110445891a481c3009484d8605078e1ffc402852321ce1e9c06487f905f6196484e40b1812e0a3c01282111fe1025e012909b02ce3fc404b80b101ae070c012909b0c0a449c31082c9059a37c400490230e4e3baa06bc0252136033c012909b0056139421b84310646147c02b40b1804a42547f8809700420a5455581d3059a3baa03dc717004a00ac03d90951726001c38b924b1a7a025c010407b8e2e1ec4077807b052a001c2d985b507ae230c44a808700ad01ee07787b100f601fe389912880f7005c077802b00f6103c67688c280f701ec147807f0a260fc203fc0ef0d52181401080c910f61e8c88685d9213e0b3c7f9407b802e0a3c07787170d5200cc012802b0f62181417f860914de104458d85b30b6a1c4c46180c9042e06ec44a86f902b633b40a58bb30cc2132402180d7081e06c455f84b103e500ce03d80330e2e00ac14a8b93002e03bc056871700561ec458b8a7b133205642d985b511862d6c0dd833d0626)) (q (ReplayFast.packedGroup 6 0x6649e4815d00de0c34590851709410576040915102da0f5c0b780030b2a090c077807702d209041478135002606640ae81fd05f2168400b844b0a321be44a88661067a084413482891a4209aa009c3d702da05bc001859500ee02040b4822722a2090409a8015002605ec2228eaf089504d60b4813482f705bc0b4816d07ae000c2ca808122a2090409a816d07ae05bc001859501024544120828f00ee04dc2d0801702f601bc1868b21017a41240e381b123f611ec12242278b2a089a007ca290382003c2d8429d88b64e8214ccbaf185a11ec610410b82160b4c1668fce82173b3c085806c84030afc74b41bf8206005c5a28695037e1cf407a82d6819f1ec4100400b8016033a04cc00b0131021e005808680d3002c03442918f620aca145c00b12710a260058b38850f002c184413b801604ea13fc00b091509e6005831a82b3002c0ac41958f6206520e2c00b0389053e005814e84ef002c19242718f620dd2137c00b0f1909ae00588508407002c10140938016024a09fc00b027d09a6005828684c7002c3b742618016215a12ec00b10a9094e00585e2849f1ec436b40a18f620282125c7b10549091e0058562848b002c235423f8f6221f2119c7b10bb908c6005828a845f002c9d3422980160b1a030c00b00c1089600586e28443002c3e8421f801625ba10ec00b15f90856005882884171ec4567420780160de2102c00b169507e6005897483d3002c3a04019801600620f1c00b11cd077e3d88b9083b7002c15041d38f62279a0a6c00b029907263d889ec838f002c10541c380162eca0e0c00b068106f6005837c83771ec448841b9801611b20dbc00b130906c60058900835f1ec444541ad8f621a7a0d1c7b111c106860058904833f002c462419780161fc20c4c00b0b5d06163d8869c8307002ca37417d8f621c92055c7b10155059e00592ea819b002c06640f7801603da0b2c00b12fd055e005899282ab002c4cf41518016262a0a5c00b1355051e00589f08283002c4f241398016260a095c00b132d047e0058994823b002c4af4111801626e2086c00b1375042600589f2820f002c4e54105801626da07dc56106d60a5207cc02b04ae007206dc257200502e66d280ef2836091c6e74051848a2372015c02b01de377c06d8051058a36d2028c02b00a237446eb8ddd084e02e46de80ef1bbe0b642158d770aee03ec3cf87a90f46439c3a2910d051236b422680f9012503f631c91c681f701446e88dd713b235da06dc02b017236f40778ddf05b2056c21540b980560b3c05c405187ae00ae6eb8051003a00ac06b8d768057036c02880fb005600140ef842b05b2377c2be82c313c636d2015c02b01f700746eb8ddd0c1a02ba028cddd1bae3744021801d0ab63674213860d00a1036e00e8dd71b5a036c6e880431bba183413440f380160e7206dcddd1b5a375c2de80f301b6007440083cb1ba503ce6eb840f085e01e46bb40e98086039e213851a81c30e448d0832e81af16841ec80d70b96031406dc27507b2036c6ef816f056206f421540db87b20b64162842b046a36d206bc56b07b2377412b81012221034e13983c8817303bc6ef40a584aa08b2022c7b113d1004600385c1051e0114003818d014a03a41478045031a001c052866b06aa1afc1c28d3d0e2e4a24001817d0fd606240cb80110cb6454424e40a5808a03bc54380071a7a1c5c1478385008a1afc3648005005612042fa8017017a298416b8afd08960ecc404813d00d90116022828f113e1c5c0038c6d044634f4052823f0162159a052c0070a1601160038d3d0446029438b80071a7a088c636828f047e227c022863f016345441968240814b01146d2802110d1011638b9171000a05841ec801710d20b5c2868445014e21c2002c0a500560014069843f1766011405880b92492059c00140b9808a16d42d980a5005600143d889e90e2e034c286843d176617dc07789510172142c0ff85cf0e0902e601585f70902034c21e828f17661ec426483a5017216b42e786eb08d1033e18d885706fa102452640b98946236439e40b187ba0116052802b000a1ec44f480d3087e2ecc38b917124961e3c56d8045118a1e22052c0050a2602941ca805a814b02940038717000a075414a924b01de230a052c0050a2634f414a80790bee000c14087f71f3a1562002c005243202c43694005800a00ac069802b000a02e438b8151040a07240df8c650bee02dc39a887302a60a0417e80a51e9102e6002802b0172016c06940b9800a1c5c01580d3040a01e400182810f3a3e7492540b7800e0c5a058c0ef0ab1001638b87b113d244a400280ef249500163d889e9225203bc38b802b0f6227a436882052252029410e833d002e45c45438559052a177c2f988851766006432981570312001401580031b4a15441018a7f063602c450389fb13fa28143868b66816329fc09e8a9700da47ec54540a58e2e03bc9258b44813f054c02d823a813719243328c82811b044404d405187420cfc2de8dad0f860f7a018c08f086a15bc07d80fc803b00741ec900f008e00c47e88081021500c60238081006238fc8118047033a00741ec900f0aee02e40478f6901ae28d459790350c5e0232023d023003a0f6480780311c7e10a40238051017a10ac09e8b20811b05c4416832b0f89014601890332046) (q (ReplayFast.packedGroup 6 0xb54886802b21ee0c7c8d28dc2807b00346e48431008600f401586b700822bbc04b81f31b560b543028327017101061d0809c807b2214020400d80820e8406380d11b86106c00681d101d2010c6e783a70f3e439c16a802b027e36ac04b91950d520c641b1400d818e03446e185bb08360e84020808f033a373c6ba88350f4644348bf8dc701221e7c87683f309964ddc3d48745007a139409b81ad01764ce418380dd0019034602083a101e6034c0ce8dcf05aa04e49d5802a818f023c1d08a5d01d2039a047c3a101c219cc0c18dcf011e03446d982c1018e00aa070c5010081023e1d08183038a3714020856f074235d407e8dc30b76198c6e083d1237a372c30e860d01c2023c6704183874218f407480b10225039e07e8dc30b7635d401e83a101ce297207ec3a1008202c4089863d14ba03f409c41139aea02e402e40c79aea20d43d1910d0f3e0e84339856f072206b443b80c70162370405c8dc31b3616342dd86451865031e069867310ee02c405c82c5275636ca020c3a100da36fc0208d75018e02c424282d9017101066df804100da15bc0d981831b9210c42568c8d0f460b4c161910d005636cc0ff8dab223218141e480eb0502044c1c2858a830703a416c8dce81d303bc0d78dbf030603a46e24183887a03cc036868105a600aa074c0ef1b960f3c074409d9b7e060c04e8dc8830712b403b806c813b07140778dcb1b7e027403682d3027a00ac0ea80bc813b060c079809d1b8a03a66bf80e8838b36fc6e784b1095601b41f78dc8836706bc0778c9683630b6403641af9b36372c6df855b1b8906b63398dbf01624c7c1e88da4833b03bc339887701623692063cd751b7e00f42b786730962129c2568dcf1b8e372431683ab0f3e43b424a93550986031c6e140d39aea36fc01e8dab0b7a034c6e780e781de372c0738dc481a735d46d58dbf0ce602c40d1800301a502c66df86731aea023c30280b101de373c0ce8dab01a6068e3e5877721ce1e9c3ff83a70ca21ca20cec1ff03330b5401540b19b9618346e2408f8ce635d46df808f1b5607fc01580b10bb2445c35486591b9d02c652f8dbe811f00f42b7808f2232045c61f87ff033a04f4873806d0f9608248a88273063202c411e419584ae3cda0c9c0a31059047608e8a3708de11e451980491471054e22b80028233054c08c410783d2041a0c3c0810eb905f600b80ea82f702044654155832619620a9c16b097904b64ac863a820f04b40834139957a1152050c081014104ce040823281db0cf40248a7f14ea005c0768155042a13ec09c40ed860a23fc3248345162d00be0bb821b010203ac2d985b50c2e186414a802f05221c3c40187df0c621bbc13e852f0b5a4d54114402f8102086c18b815301d600bc00b804907ae03bc24f82d707ae020410d800b0a2604ca017c295002e186430b85b5009216cc1e883d7062e03bc17f822500160eec22c80ed005e06bc27288130d9612040dd819506ba0bac13386a2804b0c5ca208cbf052a0094243862682bb084c107888882270e1c1418112825711e48d891ea825309dc595411f87c20fd40958c17023d04961e992ee81e34bbc6b640df8daa01b2024c0490bea00442ac829507a2214a024c0490bea007c00b80df024a2a1ca208c71025221d48bd94770bfa0f2c00188630fde086c19491cd052a090c139836524b60ce41708499003a10ac26f84f71f9e40bc80690291ece0ed42b283e7094e03c41bb4129824a31c414a885302ea51042fa861b0092196418b81290f860b9c5fa88ba82530d241b3412590b2001c1e8865681bf01240bb80df07aa251c8bd40df98e20a541e98852814b1864375404982fa05ec38d87170bea020402480df126a17d400f817b0e2e037c0c380a50e3605f402480810dca005c0cd857b01ca071411f80b3066d039671e80d70039037e052817b0e2e1c6c0be804901021b9437385f5003e005c2a283b1024a04a4093865901ca0cdc12583d906da03d401580df02ba007406b825723f2390a06fc6590bea0edc0f582031a5613dc34680de814b05ec38b8081014a31848cc40a582f61c5c38d817d009202042fa8187126a02920c3c0810a3902960bd87170e3605f404085a9030e0b4471e900d205e186401e832f0ade05bc00e87a91f9e1dac05241878102066a024c081009201348cc819b0a3a19642d487bd05a240c20bec17b0e361c5c040836482f717d4009861a82bb16d4041827107ee316203ec005088a029c0278295000a111438b87d90bee214c360880300fa10342e282eb05de225a099c5b5000e16cc30b8b450266057432a827d06ca0eec44b82eb016d05760e6820d24de1462099c6170c3206b41ae402f8b4206bc09a400b8c2e186407788c302c605d4009800707ae0f442da85b302ee0bfc2d08017005e061437c86610266155c5fb83fb224a09c4297948909ca128c005836d0e1e0aea099c5b503460c5a017c6170c32230c00382ff100600bc24f813309ee508209ac00b0cc21be2099c441089606cc1dd88c102fa12bc14a8133096e08e418b402f8c2e186446185b50b660bfc2d080170a320a54429802f196204d2017c27d005e1fdc0c3413584fe087413582890c92512c110401382de2164009406f888a029c498401380ee05b41eb816f0006165404080ef22a2090414781350026) (ReplayFast.packedGroup 6 0x139401680170092003c51481c107ca2df201dc3d901f100de3248086806700b41b2402f805a0d94005802d002e0124001805f04fe02f4135834f01c9006600b804916de076c237807a802700b4045400b801605dc017400b87ae004c00c800b010600bc0038025005a000c222844b07fe146402780fb005e03bc46180250006112c00383d102ea01f200cc00b0106009400183fb0aa5002e01780250092000c2ab800b02d60f6c042815f011205c422281c9014e20b400c840d0926152405280be801703bc0198037005a00bc0038269004a03bc17f85a1002e0124001801300160f5c054833d089623a46c584970176040408881090282026c0a340338aae00bc012804900060f5c0b1817505d21112017c3d70b4200b401280170092000c222844b00660f74285801301de4734017803b0a1a135401e403b80660f742858025002603bc8e6802f0c2e1864001844b09ca1684016801700921464401804518e604d2017c6170c320094001844b088a16cc2da802d002e01240a7802f00d61464968804511861be40dd833d05e21a8c01d8803067500ee0248017029e00b4123807300d200ec902814680d3005c024831300d204440a5914b020901ce53f81f902c901ae0c283fb037500f663980a880670094001844b088a00b4008828f0446146426c86890a1500be00b80490802076c237807e805b01ac1eb8025081e00bc016806b0766000c0c3823b068e10e4055803d052a2fbc019403d804a00bc035840f005a000c0c383b304760d1c21c80ab03fe369453f8049002e09e4287851309ca0cf4050809f0bee0a3c13285e101da07e420089570e6e4754156402f800e000c024802f00e6463448f92a7007901ce0178081004a000c08a8658805f0204012806b0766000c01781f503da28d40bb83cb00e60d6c05b402f852a0cf410d8081005e0bfc0018017009217dc925855904d6087413f82890e0205641c086490f26320c1ae88170dba226427282de80d701ac046802f800e00ba035c025011a000c22280490896143c968808f012a0f7c003821b02c6029c851806b046102560bb808c811f00940468003088a01240478065043604640af80a7050203da047c04908ad0236012840f005a02341ef809f011d0236012840f005a096201bc0370049016e4ff8a26807b07f40fd80250006063c0e68612804b012404a40198326033a002cb8f0055000e001800500b60232002c1770007009400c8049002e000c07785a105fe0014056809d007a028c009800b07a20cf405480bb0166139421e80b105320bfc05d8269018e047401d8b990f0a199432485a3207e079c41084a70eae1f5495484be818f0bfc04d881f050e1e643ab813d036902ce00b82ff0b4202a405980bb84d2021c0d284fb19aa00ea043c08726ca087a059c2ff0b4202a4058829904d203bc9d782ff0136311414340b180d202c40a08c1f098a3082058ccd509f60a2a054c26104f209740de81a10812199460294bb1801028e001802f003100f6001803d003102761eb8018807b00bc34a4025800e000a00cc00302c6001c002803d003206fc9d2879d0196009200cc003007a001c18b82db2882058c0b78019000a18140518b0b085600ac00e856b13de1f1c04e40a38966210201ec003000e001417080050006001c1b2831705b605bc00c8605085600ac00e856b13de00f404ec2d91e5d00f61b2816f0f8d006600286588007006404f80190102086c11d91cd03a601e40018a8d06c2043a00cc03d00320014045c017009202f413f826b051242bc1a787950f26207440b808b0439023e1e58a8d000500f600c8695081e070c002871b051e005c3bf800304de141401e83d70796076200cc6950032070c047871b051e005c3bf8003009615141eb80999b4a04b2047c39f000a023c024800308ae03bc1b28a84811f005c00c81c30d2a00140258505007a15141eb9441027613dc021c7cf0259010605080cc807f028c07b403d887e1a5201dcbad1852043200fc18d0cb100366e2800d003e00ec0548dcd1b9600f409f85cb1ae90036036800d1b7e00fc00f803b015237346e5803d272e0f2c6e0403d83fe369201dc03b1aea007c01e888500d900f60068dbf007a15f416192e71b6500f609b880e807737342b88dab0082372401e803b008601b40d482b5022e2f443068dcf01de372a021c00d1b7e0f5c0068dbf1b9a36ac2de803d1b96183415186210ffe20fc6d290e704e606ac695919f1b8e370418c83970b0e123430e82a7101636ca00fc01f0332373a00fc02b05e600346df803d0082010c0478dcd01de372c30685651b86372401586b7003e36ac1b7824d0bb5007e5f58099015e007c002827e811f111c90b854c808700ac020800d1b7e023c036804d013a10ec16a8dcf066a010a054c00d07ae36fa04ec0411b9200346df8dcd00561adc01e80e3242e1b4c083408f808204dc0068dbf0a0a1532020c03d001a36fc6e68041266e03bc6ba8dcb0aca1834047806d0072027401581a7022e12246d58dc30152173421c840b017a2d5c32c409da31a010204bc2c300d9023e020808f231a00aa047c00d1b7e01043678043857e36ca020c80f001a36fc02680b3027100f60068dbf1b9a105443c85051b8500366e683a1007a034c6ba800d1b9215bc058811317a2191c16287a31b66)))) (q (q (ReplayFast.packedGroup 6 0x3f3408585e72185007e003801f004a00a4009801112960e1c01c802d0076118430083d1032e1bac2bf80408053009402280290046203c0fb804f04ae092403682d91c72342478e803103fe3d8a014c577004615a4116848f27d21da43d38047052e00a2023c8ed02620482022c1f703624d9a014c029215a125a01ec2c900a500de37b88ee804300841698bce80430804215401981b221d403a812a802f001c45940159d0e09246ca400991760784022400782de001c01c8009010212e403b8015024e126400b80190b52008454486c7006e00f44648e2e807b0e4c14e877a806f1cd41d180108043145c8c69103008e522200cc081017a005424c8017051a05bc0038039001201dc32c82ed0a3a235c1494017800e00e404080bd02d205bc09b8b27002e00f428e81ef162a019c9898b24802b05bc0038039001201dc0b68014802f00e40a68b21164e46e41d1803d09fa0cf40c08afe802b00e402b90b90ada18f48c6812f0b524fa2004d217046d001e0b780130012001c026823500be189c14092d914c1001e0048063002602048a884b900ee112c00c840f00ae05b40038015050236849f4401582da1dec498854f0a8e086400b936c800f112c0b4816f010246641fa805901ea001c00a877b0ada224c544401980320c44010400980c6004c207807702da05bc040800d00ca112c004802d006e00648cc92ef0c9e001c1e8805c801309cc00480571fe643842b783ab0f3e439c3e58f5d04f60c0c78a406580c6004c0b4816f009a0ec411a805f0872189c02c8155005a15b2031c01300ee05bc2228461074208d401681452171018601f8a7b0c7605fc539405d801a38e48028fe301b6017202fc08102d2205202cc0f50c02048c10540558e42015402c946280a70b34215404f83ee06c4802404b85022e0a024c3150021011e003851c808b166415d404384fa004a020c1df088100ce3b9832e804700cc1ee8177004620f41e9801300774bbc016402382da004c14081770e2a0194008802307b202240b081730f12093c060819f05c61464222800723721b0427181ce806700cc01f807514e618ec06e812b14f500d601f80130c764bbc6af402380460b5c019c1250025008e0bb817d105e00240118d3d006602f401a816d053500d61298311025100ce0b680330d921702011c3d900ae20bc1ee816d0112058404281730026008c28e938903ae07341408659107a4fa48fc8a668047002409981290336094c84a85a7007d006e00d83d9004601dc2e94023807600d4011801b056228ea01dc0350036008c2be92e7004a21fa01ac02307b2006c07783a1019201e421d840f02de072c0a2826d006a0b247f94035908616e42dd85bd20fa37a47b982510fba3d02011c3a10036032403c843b081e008c840909f0b7600ec0b681cb1bea00d4421403b8046079c00d82d3204e009400d894a804701dc011403382ee252a011c01b055e01e421f801b0742032421d840f0c4a1ac401185bb10860f642e9402385b23b7200dc0790796006c016843b087e07ac5de92ef08be1ba411782951182056c296401b8796008c03c83b107ae0f6410e801b00220e0c38c83590132221401982890c9e04f431f81e702f20a0c01d401b87960f64012802307ae01e410e843f0082030c00d80428083012c0204023a5de004a00dc0330a1209fa003c0ef00261b2436180450a1a001c21c80230d7a4a9c436801b0c0218a42cb83150b81006e206801b0f1d008e1e98007808e011421c8513087a143435e86c909ca01d495383e1000e02f40ae804f16822d4401183f925de014c58381e523e2012464e4053a4a61d4496b4023881a00b464c802309720642027c15d000e0f8401e921b0fc21f8c3eb9161009e055c08f92d719320542027c7e10fae00fc12d872b009e4bbc5998c9924a62c02027c7e10fae2b845728c1715c5011e022843907bd011636186c9008a455434a80450d861b248aa86bd0c7a011c027874d00721984272803f017a00240ae812904c6479c2d38020809f0ef400940498552033a023c02308064dcc25c8c1905ae28ea022d2a70d92181c8a7817b0a2d000e00180f0807f000c057403d8006035201dc003104500e60018206806f000c1024033800606e2013c003004d00be00181b6805b000c0c440258006040a00cc00302cd005e00191e28027000c1e44011800603aa007c0030bf5002e15f8000800f120c96840038016000c38b8011197d000e00780070016003c38d861b051e51040168003002627444ed91510c7d004e0058003002e012404c400387b20094005800f0e36186c2f880490006004c0f881fb00dd004e0078025000611141478049010a00fc3c4400f804a000c007844b088a00b428c84d907fa00bc024801305fe006401987890502018200cc00b150e0bfc8a48018805f00b40128003001e112c474800b0cb2111428c84d90092005c13c8a7f11f6103c302802f006605b40b983d300c61e24180849718e6037c01f8675007209cc13e828101fe052402988af0b7d00ce005804902a500be32c800f0092009400b8279005a000c22588e905fe05dc0b7833b03c5003e32c8033001e00b4012802f0a3210e4a44400f8066002c0168017001e011c06b803b001e000c0198e43005e1394005802d002e012413c8a7f114a00dc54c400f805e) (ReplayFast.packedGroup 4 0xe0c20780090006009c07793e9125d009e00883830006103c0b7801e8007004c00483cb000e000c51d400d8046095412b800c803f00240108b2f11a6003a00bc01700121bd47c3401d8012073c0778036802f0ae404b400f8012008c01582d3057e3612005c00905aa002a004c0090036003c3178016801f0024007801f001208d400483d7016a003c01185990056007421582d906060fac797916b2031003e00880090706001c007401f846a22ca00ac03b05a6005200bd2890011003e1eb8023101e013c0fb806d12960b6471c80c520050026004801f001e002400b802701de007c014802d0092197a016c0230b320772014c02309520b5405c400f801e00b200bc00901de007c009801701de05bc1e8800308590026009801f004600a400883890716002401d80310066432433c8283141500ce169859900960052018c01f001200ec16982d5005200441c4801304e6008c1738039284600c400a805b0d06056c88185bd0a960c64019825e801300a4008801f062a00f40038008807b004418a838917064cb4325804323521962004c009091e0c8201dc02301f1005601180148053007c0038028807309f40384031806209240ca4031804625e200ac01504ae274a016c0ef002d00a6011803d00da0b4c7e3827518ee2c8c25384ad081e)) (q (ReplayFast.packedGroup 3 0x5a001c00100060036006800b800e0072001c02300360f5c1d08011070a004c004803f14fe0f2c38588810c7600d453d92ef14ee05142e9818b042e00640308a730cca073c0a184d30122303408d8054800300442078383000201dc00d8003000b002445d800f01de095c5974003870600249f480208003008c00a8c0b000600441c1801304e6103c004822b003e03bc005892f000a38941d582490f3e1e8c15590e7221a09ec00082c51ed6024c81b4001801200047cd81a31ea5007e00a80110706103c003801e802b000c008801307060ecc1eb803b00160e2c94486590c5618a46b48285050623f400a40038022) (q (ReplayFast.packedGroup 1 0x24003800b00a2183443f4001800200441c18007000900060b78001001200bc0128a3a800300240008003000e0bda001c001081e000c006800727d2) (ReplayFast.packedGroup 0 0x3f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32791 : (runProg 6 (evenMask 217) (s32791,get4 s32791 0) p32791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h76 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R Z7685 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z5064 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R (R (R Z5839 u106 106) u107 107) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6882,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7802 u104 104),(R u76 Z172 76)⟩,⟨(R u88 Z1161 88),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2086,Z6112,Z2086,Z2086⟩,⟨(R Z3096 u44 44),Z7060,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z366,Z4542,Z366,Z366⟩,⟨(R u26 Z1395 26),(R (R Z5355 u22 22) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2363,Z6480,Z2363,Z2363⟩,⟨Z3264,Z7295,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R Z4779 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R Z5659 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6730,Z2594,Z2594⟩,⟨Z3572,Z7478,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7714 u104 104),(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5085 u22 22) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1933,(R (R Z5859 u107 107) u112 112),Z1933,Z1933⟩,⟨(R u49 Z2921 49),Z6931,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4270 u22 22) u86 86),Z7839,(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5261 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2142,Z6166,Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R Z7105 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4634 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6536,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z7344,Z3319,Z3319⟩⟩,⟨⟨Z678,Z4804,Z678,Z678⟩,⟨Z1712,(R (R Z5734 u106 106) u112 112),Z1712,Z1712⟩,⟨Z2647,(R Z6772 u104 104),Z2647,Z2647⟩,⟨Z3633,Z7593,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3988 u22 22) u86 86),(R Z7741 u104 104),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z5161 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5960,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2968,(R Z6990 u118 118),Z2968,Z2968⟩⟩,⟨⟨Z277,(R (R Z4304 u22 22) u86 86),Z277,Z277⟩,⟨(R u26 Z1295 26),(R (R Z5290 u84 84) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2214 u44 44),Z6290,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3213,Z7124,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z486 76),(R Z4692 u107 107),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1503,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6600,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z7370 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z706,(R Z4869 u106 106),Z706,Z706⟩,⟨(R Z1788 u36 36),(R (R Z5798 u106 106) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),Z6820,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3686,Z7629,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R Z7764 u118 118),(R u65 Z115 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5187 u112 112),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2027 u104 104),Z6026,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,(R Z7018 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),(R Z4456 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1363,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1363,Z1363⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7149,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4760,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1550 u86 86),(R (R Z5416 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2540 113),Z6670,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z7431,Z3465,Z3465⟩⟩,⟨⟨Z723,(R Z4888 u106 106),Z723,Z723⟩,⟨Z1871,(R Z5818 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6841 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3758,(R Z7650 u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R Z7690 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z5070 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,(R Z5844 u106 106),Z1920,Z1920⟩,⟨Z2862,Z6893,Z2862,Z2862⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4220 u84 84),(R Z7813 u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1171,(R Z5242 u84 84),Z1171,Z1171⟩,⟨Z2096,Z6124,Z2096,Z2096⟩,⟨(R u63 Z3127 63),Z7067,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4600 u107 107),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1401,(R (R Z5360 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2367,Z6489,Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7320,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4783 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),(R Z5707 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),Z6737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7571 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7719,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5134 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1937,(R (R Z5869 u112 112) u124 124),Z1937,Z1937⟩,⟨(R u113 Z2940 113),Z6968,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4282 u22 22) u86 86),Z7850,(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5266 u84 84) u124 124),Z1273,Z1273⟩,⟨Z2146,Z6246,Z2146,Z2146⟩,⟨Z3177,Z7109,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4648,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R (R Z5387 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6556,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z7349,Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z4836 u124 124),Z689,Z689⟩,⟨(R Z1734 u36 36),(R (R Z5739 u107 107) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2668 u36 36),Z6778,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3641,Z7604,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R Z7746 u118 118),(R u65 Z66 65)⟩,⟨(R u18 Z973 18),Z5167,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1975 u118 118),Z5982,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2977,Z6995,Z2977,Z2977⟩⟩,⟨⟨Z288,(R (R Z4312 u22 22) u86 86),Z288,Z288⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2303,Z6308,Z2303,Z2303⟩,⟨Z3222,Z7129,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z525 15),Z4708,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,(R (R (R Z5403 u22 22) u86 86) u107 107),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6620,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7387,Z3395,Z3395⟩⟩,⟨⟨Z711,(R Z4874 u124 124),Z711,Z711⟩,⟨(R Z1817 u107 107),(R Z5802 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2743 113),Z6825,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3701,Z7635,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R Z7768 u118 118),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2033,Z6040,Z2033,Z2033⟩,⟨(R u63 Z3037 63),Z7023,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4488 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R (R Z5324 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2350,Z6428,Z2350,Z2350⟩,⟨(R u127 Z3250 127),(R Z7154 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4764 u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5484 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6700,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7441,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R Z4893 u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1887,(R Z5822 u106 106),Z1887,Z1887⟩,⟨(R u63 Z2820 63),(R Z6856 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3762,(R Z7660 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7695 u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z5076 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1925,(R (R (R Z5848 u106 106) u112 112) u124 124),Z1925,Z1925⟩,⟨(R Z2883 u24 24),(R Z6899 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4232 u84 84) u107 107),(R Z7819 u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R Z5247 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2108,Z6136,Z2108,Z2108⟩,⟨(R u63 Z3138 63),Z7081,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4610,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1409 26),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2384,Z6504,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7332,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4791 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5723 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6742,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,Z7577,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,Z7729,(R u1 Z36 1)⟩,⟨Z922,Z5139,Z922,Z922⟩,⟨Z1941,Z5890,Z1941,Z1941⟩,⟨(R u113 Z2952 113),(R Z6975 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z251,(R (R (R Z4290 u22 22) u86 86) u107 107),Z251,Z251⟩,⟨(R Z1285 u90 90),(R (R Z5279 u84 84) u107 107),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6256,Z2156,Z2156⟩,⟨Z3194,Z7114,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4658 u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R (R (R Z5391 u22 22) u86 86) u107 107),Z1493,Z1493⟩,⟨(R Z2476 u44 44),Z6566,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3335,(R Z7355 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z694,Z4851,Z694,Z694⟩,⟨(R u100 Z1750 100),(R Z5789 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2673 u36 36),Z6790,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3661,(R Z7612 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z4034 u112 112),(R Z7751 u104 104),Z88⟩,⟨Z980,Z5171,Z980,Z980⟩,⟨Z1989,Z5992,Z1989,Z1989⟩,⟨(R u26 Z2984 26),Z7000,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z296 u86 86),Z4352,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u26 Z1304 26),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨(R Z3227 u118 118),Z7134,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4720 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1519 26),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),(R Z6640 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7396,Z3451,Z3451⟩⟩,⟨⟨Z715,Z4878,Z715,Z715⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5808,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2756,Z6829,Z2756,Z2756⟩,⟨Z3718,Z7640,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4168 u107 107),(R Z7781 u104 104),(R u65 Z130 65)⟩,⟨Z1075,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1075,Z1075⟩,⟨Z2040,Z6080,Z2040,Z2040⟩,⟨Z3073,Z7033,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z343 79),Z4504,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1382,Z1382⟩,⟨Z2354,Z6446,Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5606 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6713,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3505,Z7452,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4899 u112 112) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R Z5827 u107 107),Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R Z6866 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3767,(R Z7670 u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7704,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1929,(R (R Z5855 u107 107) u124 124),Z1929,Z1929⟩,⟨(R u88 Z2903 88),Z6922,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4254 u22 22) u86 86),(R Z7829 u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5254 u84 84) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6148,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3153 127),Z7098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4624 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R (R Z5370 u22 22) u86 86),Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),Z6522,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z7340,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6764,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7585,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7733,(R u1 Z40 1)⟩,⟨Z960,Z5145,Z960,Z960⟩,⟨Z1955,Z5938,Z1955,Z1955⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z269,(R (R (R Z4298 u22 22) u86 86) u112 112),Z269,Z269⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5284 u84 84),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2203,Z6272,Z2203,Z2203⟩,⟨Z3200,Z7118,Z3200,Z3200⟩⟩,⟨⟨(R u26 Z465 26),(R Z4672 u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1497,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,(R Z7360 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z702,(R Z4855 u112 112),Z702,Z702⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨Z2700,Z6814,Z2700,Z2700⟩,⟨Z3670,(R Z7617 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4126 u22 22) u86 86),Z7756,(R u1 Z92 1)⟩,⟨Z990,(R Z5177 u106 106),Z990,Z990⟩,⟨Z2015,Z6008,Z2015,Z2015⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z7013,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z300,Z4424,Z300,Z300⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5309 u84 84) u112 112),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z7139,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4751 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1542,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2535 113),(R Z6652 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7423,Z3458,Z3458⟩⟩,⟨⟨Z719,(R Z4884 u106 106),Z719,Z719⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5813 u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2777 u22 22),Z6835,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3735,(R Z7645 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4176 u112 112),(R Z7797 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2050,Z6098,Z2050,Z2050⟩,⟨(R Z3092 u44 44),Z7055,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z353,Z4524,Z353,Z353⟩,⟨Z1390,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1390,Z1390⟩,⟨Z2359,Z6460,Z2359,Z2359⟩,⟨(R u127 Z3258 127),(R Z7168 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4775 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1627 u24 24),(R (R Z5648 u112 112) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),Z6721,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7471 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,(R Z5832 u112 112),Z1901,Z1901⟩,⟨(R u127 Z2846 127),Z6873,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,Z7677,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7686,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z5066 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R (R Z5840 u106 106) u107 107),Z1912,Z1912⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z4192 u22 22) u84 84) u86 86),Z7804,(R u100 Z174 100)⟩,⟨(R u88 Z1162 88),(R Z5236 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2087,Z6118,Z2087,Z2087⟩,⟨(R Z3097 u44 44),(R Z7061 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z371,Z4550,Z371,Z371⟩,⟨(R u26 Z1396 26),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2364,Z6482,Z2364,Z2364⟩,⟨(R u63 Z3265 63),Z7296,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4780 u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1643 88),Z5660,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2595 49),Z6732,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3575,Z7485,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7715 u104 104),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1934,(R (R Z5860 u107 107) u124 124),Z1934,Z1934⟩,⟨(R u49 Z2926 49),(R Z6939 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4272 u22 22) u86 86),Z7841,(R u65 Z233 65)⟩,⟨(R u26 Z1236 26),(R (R Z5262 u84 84) u107 107),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2143,Z6168,Z2143,Z2143⟩,⟨(R u127 Z3165 127),Z7106,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4636 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,(R (R (R Z5384 u22 22) u86 86) u107 107),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6540,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z7345,Z3320,Z3320⟩⟩,⟨⟨Z682,Z4805,Z682,Z682⟩,⟨Z1729,(R (R Z5736 u106 106) u124 124),Z1729,Z1729⟩,⟨Z2654,Z6775,Z2654,Z2654⟩,⟨Z3635,Z7596,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4004,Z7742,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z967 u84 84),Z5164,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1972 u104 104),Z5968,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u26 Z2969 26),Z6991,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z282,(R (R (R Z4306 u22 22) u86 86) u124 124),Z282,Z282⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5291 u84 84),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3215,Z7125,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z496 76),(R Z4694 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1504,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1504,Z1504⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6604 u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3378,(R Z7380 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z707,(R Z4870 u107 107),Z707,Z707⟩,⟨(R Z1789 u36 36),(R Z5799 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z6821,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,Z7631,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,Z7765,(R u65 Z116 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5188 u112 112) u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2028 u104 104),Z6028,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),(R Z7019 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4470,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R (R Z5321 u22 22) u86 86) u107 107),Z1364,Z1364⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7150 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4761 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5417 u22 22) u86 86) u124 124),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨Z3488,Z7433,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z726 15),(R Z4889 u107 107),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,(R (R Z5819 u106 106) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z6842,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3759,Z7651,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,Z7691,(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z5072 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1922,(R (R Z5845 u106 106) u124 124),Z1922,Z1922⟩,⟨Z2870,(R Z6894 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4224 u84 84),Z7814,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1181,(R (R Z5243 u84 84) u112 112),Z1181,Z1181⟩,⟨Z2102,Z6128,Z2102,Z2102⟩,⟨(R u63 Z3128 63),Z7070,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4604,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1403,(R (R Z5362 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2368,Z6492,Z2368,Z2368⟩,⟨(R u63 Z3269 63),Z7321,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4787 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1650 88),Z5717,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2608 49),Z6738,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3591,Z7574,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7721 u118 118),(R u65 Z32 65)⟩,⟨(R u26 (R u18 Z879 18) 26),Z5135,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1938,(R Z5870 u112 112),Z1938,Z1938⟩,⟨(R u113 Z2943 113),Z6970,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,(R (R Z4284 u22 22) u86 86),(R Z7851 u118 118),Z244⟩,⟨Z1274,(R Z5267 u84 84),Z1274,Z1274⟩,⟨Z2153,Z6248,Z2153,Z2153⟩,⟨Z3182,Z7110,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4652 u106 106) u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6560,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7350,Z3325,Z3325⟩⟩,⟨⟨Z690,Z4838,Z690,Z690⟩,⟨(R Z1735 u36 36),(R Z5747 u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2670 u36 36),Z6781,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3642,(R Z7605 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u106 106),Z7747,(R u65 Z68 65)⟩,⟨(R u18 Z974 18),(R Z5168 u112 112),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5984,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u26 Z2978 26),Z6997,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z291,Z4320,Z291,Z291⟩,⟨(R u26 Z1300 26),(R (R Z5295 u84 84) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2313,Z6312,Z2313,Z2313⟩,⟨(R Z3224 u118 118),(R Z7130 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4710 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1512 26),(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2528 113),(R Z6624 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7392,Z3397,Z3397⟩⟩,⟨⟨Z712,Z4875,Z712,Z712⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5803 u107 107) u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2744 113),Z6826,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3703,(R Z7636 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,Z7775,(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2034,Z6056,Z2034,Z2034⟩,⟨(R u127 Z3057 127),Z7026,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4492 u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z5326 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2351,Z6436,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z7155 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4765,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5600,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6704 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3496,Z7443,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),Z4895,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1891,(R Z5823 u107 107),Z1891,Z1891⟩,⟨(R u63 Z2823 63),Z6862,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3763,Z7663,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,Z7696,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z5077 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1926,(R (R Z5849 u106 106) u112 112),Z1926,Z1926⟩,⟨(R Z2884 u24 24),Z6900,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4236 u84 84),(R Z7822 u104 104),(R u1 Z211 1)⟩,⟨(R u88 Z1228 88),(R Z5249 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2128,Z6140,Z2128,Z2128⟩,⟨(R u63 Z3140 63),Z7095,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4612,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1412,(R (R (R Z5367 u22 22) u86 86) u107 107),Z1412,Z1412⟩,⟨Z2394,(R Z6508 u104 104),Z2394,Z2394⟩,⟨(R u63 Z3273 63),Z7333,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5724,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6744,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7578,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R Z7730 u118 118),(R u1 Z37 1)⟩,⟨(R Z939 u17 17),Z5140,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1942,Z5906,Z1942,Z1942⟩,⟨(R u113 Z2953 113),Z6978,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,(R (R (R Z4292 u22 22) u86 86) u107 107),Z258,Z258⟩,⟨(R Z1286 u90 90),(R (R Z5281 u84 84) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2157 u44 44),Z6260,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3195,Z7115,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4660 u106 106) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R (R Z5392 u22 22) u86 86),Z1494,Z1494⟩,⟨(R Z2477 u44 44),Z6568,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3341,Z7356,Z3341,Z3341⟩⟩,⟨⟨Z695,(R Z4852 u106 106),Z695,Z695⟩,⟨(R u100 Z1751 100),(R Z5790 u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2679 100),Z6806,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3663,(R Z7614 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4036 u112 112),(R (R Z7752 u104 104) u118 118),(R u1 Z89 1)⟩,⟨(R u18 Z984 18),(R Z5173 u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2001,Z5996,Z2001,Z2001⟩,⟨Z2986,(R Z7002 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z297 u86 86),(R Z4356 u112 112),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5303 u84 84) u112 112),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2319,Z6340,Z2319,Z2319⟩,⟨(R Z3228 u118 118),(R Z7135 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4724 u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,(R (R Z5409 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2532 113),(R Z6642 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z7412,Z3452,Z3452⟩⟩,⟨⟨Z716,(R Z4879 u112 112),Z716,Z716⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5810,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2774,Z6830,Z2774,Z2774⟩,⟨Z3719,(R Z7641 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,Z4170,Z7783,Z139⟩,⟨Z1129,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1129,Z1129⟩,⟨Z2044,Z6088,Z2044,Z2044⟩,⟨Z3082,(R Z7034 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,(R (R (R Z5346 u22 22) u86 86) u107 107),Z1383,Z1383⟩,⟨Z2355,Z6448,Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7160,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4771 u84 84),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5630 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6715,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7461 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z743 79),(R Z4900 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z5828 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R (R Z6867 u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3769,(R (R Z7671 u104 104) u118 118),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7705 u104 104),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5082 u22 22) u86 86) u107 107),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1930,(R Z5856 u107 107),Z1930,Z1930⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6925 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4262 u22 22) u86 86),(R (R Z7830 u104 104) u118 118),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5257 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6156,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R Z7100 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4628 u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1452,Z1452⟩,⟨(R Z2398 u112 112),Z6524,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3299 127),(R Z7341 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,(R (R Z4796 u22 22) u86 86),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5730 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6767,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7586 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3886,(R Z7734 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨Z963,Z5147,Z963,Z963⟩,⟨Z1957,Z5942,Z1957,Z1957⟩,⟨Z2961,(R Z6985 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1291 26),(R (R Z5285 u84 84) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2204,Z6280,Z2204,Z2204⟩,⟨Z3203,Z7119,Z3203,Z3203⟩⟩,⟨⟨(R u26 Z469 26),(R Z4676 u107 107),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1499,(R (R Z5396 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,Z7361,Z3357,Z3357⟩⟩,⟨⟨Z703,(R Z4857 u124 124),Z703,Z703⟩,⟨Z1782,(R Z5794 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6817,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,Z7622,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4127 u22 22) u86 86),(R Z7757 u118 118),(R u1 Z100 1)⟩,⟨Z1023,(R Z5178 u107 107),Z1023,Z1023⟩,⟨Z2019,Z6016,Z2019,Z2019⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z7014 u118 118),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4436,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R (R Z5312 u84 84) u124 124),Z1341,Z1341⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7144,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4752 u22 22) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6660,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,Z7426,Z3460,Z3460⟩⟩,⟨⟨Z720,(R (R Z4885 u106 106) u112 112),Z720,Z720⟩,⟨(R u100 Z1860 100),Z5815,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2778 u22 22),Z6836,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3738,Z7646,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4186,(R Z7799 u104 104),(R Z164 u36 36)⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2053 u36 36),Z6100,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3093,Z7056,Z3093,Z3093⟩⟩,⟨⟨Z354,(R Z4526 u106 106),Z354,Z354⟩,⟨Z1392,(R (R Z5351 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2360,Z6464,Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z7169,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z4776 u84 84),Z618,Z618⟩,⟨(R Z1628 u24 24),(R Z5650 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6724 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3539,(R (R Z7472 u104 104) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z747 79),(R Z5060 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1905,(R (R Z5833 u112 112) u124 124),Z1905,Z1905⟩,⟨(R u127 Z2847 127),Z6878,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3799,Z7682,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R Z7687 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R Z5068 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1918,(R (R Z5842 u106 106) u107 107),Z1918,Z1918⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4204 u84 84),Z7807,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1165 88),(R Z5239 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2089,Z6120,Z2089,Z2089⟩,⟨Z3124,Z7062,Z3124,Z3124⟩⟩,⟨⟨(R Z376 u24 24),Z4590,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1398 26),(R (R Z5358 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2365,Z6484,Z2365,Z2365⟩,⟨(R u63 Z3266 63),(R Z7300 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4781 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1646 88),Z5662,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2596 49),Z6735,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3577,Z7567,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7716 u104 104) u118 118),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5087 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1935,(R Z5863 u112 112),Z1935,Z1935⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4278 u22 22) u86 86),(R Z7842 u118 118),(R u65 Z237 65)⟩,⟨(R u26 Z1241 26),(R (R Z5264 u84 84) u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2144,Z6242,Z2144,Z2144⟩,⟨(R u127 Z3166 127),Z7107,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4638,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R (R Z5385 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6544 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7346 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z686,(R Z4809 u112 112),Z686,Z686⟩,⟨Z1730,(R Z5737 u106 106),Z1730,Z1730⟩,⟨Z2658,Z6776,Z2658,Z2658⟩,⟨Z3637,(R Z7598 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,Z7744,(R u65 Z62 65)⟩,⟨Z969,(R Z5165 u106 106),Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),Z5972,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u26 Z2972 26),Z6993,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z284,(R (R (R Z4308 u22 22) u86 86) u124 124),Z284,Z284⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R (R Z5292 u84 84) u106 106) u107 107),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2300,Z6300,Z2300,Z2300⟩,⟨Z3216,(R Z7126 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4696 u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1506 26),(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z6608,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R Z7381 u104 104) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z708,(R Z4872 u112 112),Z708,Z708⟩,⟨(R u100 Z1797 100),(R (R Z5800 u106 106) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R Z6822 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R Z7632 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R Z7766 u118 118),(R u65 Z117 65)⟩,⟨Z1063,(R Z5189 u112 112),Z1063,Z1063⟩,⟨Z2029,Z6030,Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4480,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5322 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2348,Z6420,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7151,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4762 u107 107),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5473,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6692,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z7437 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4890 u107 107) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,(R Z5820 u106 106),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6845,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,(R Z7653 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7693,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R Z5073 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R Z5846 u106 106),Z1923,Z1923⟩,⟨Z2871,Z6895,Z2871,Z2871⟩⟩,⟨⟨Z194,(R (R Z4226 u84 84) u106 106),Z7816,Z194⟩,⟨(R u88 Z1216 88),(R (R Z5245 u84 84) u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2104,Z6130,Z2104,Z2104⟩,⟨(R u63 Z3136 63),Z7071,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4606 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1405 26),(R (R Z5364 u22 22) u86 86),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2382,Z6496,Z2382,Z2382⟩,⟨(R u63 Z3270 63),(R Z7325 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4788 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1655,(R Z5719 u107 107),Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z6740,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7575,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7722,(R u65 Z34 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5136 u124 124),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1939,(R (R Z5871 u112 112) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2946 113),Z6972,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7852 u118 118),Z247⟩,⟨(R Z1282 u90 90),(R Z5277 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6250,Z2154,Z2154⟩,⟨Z3188,(R Z7111 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),(R Z4654 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R (R Z5389 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2469,(R Z6562 u118 118),Z2469,Z2469⟩,⟨Z3326,(R Z7351 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z691,Z4848,Z691,Z691⟩,⟨(R Z1736 u36 36),(R (R Z5748 u112 112) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),Z6782,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3644,(R Z7610 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4028 u107 107),(R Z7748 u104 104),(R u65 Z70 65)⟩,⟨Z978,Z5169,Z978,Z978⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨Z2979,Z6998,Z2979,Z2979⟩⟩,⟨⟨(R Z294 u86 86),(R Z4344 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2316,(R Z6324 u104 104),Z2316,Z2316⟩,⟨(R Z3225 u118 118),Z7131,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4712 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1513 26),(R (R (R Z5405 u22 22) u86 86) u107 107),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2529 113),Z6628,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,Z7394,Z3418,Z3418⟩⟩,⟨⟨Z713,(R Z4876 u106 106),Z713,Z713⟩,⟨(R u100 Z1847 100),(R Z5804 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),(R Z6827 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3710,Z7637,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4162 u106 106),(R Z7779 u104 104),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2038,Z6064,Z2038,Z2038⟩,⟨(R u127 Z3062 127),Z7031,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4496,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R (R Z5341 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2352,Z6440,Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4766 u124 124),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6708,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R Z7446 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),Z4897,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,(R (R Z5824 u107 107) u112 112),Z1892,Z1892⟩,⟨(R u63 Z2824 63),(R Z6863 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3764,(R Z7665 u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R Z7698 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z5079 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1927,(R (R Z5853 u107 107) u112 112),Z1927,Z1927⟩,⟨(R Z2885 u24 24),Z6920,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4240 u84 84) u112 112),(R Z7827 u104 104),(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5251 u84 84) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6144 u104 104),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3151 127),Z7096,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4616 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u76 Z1426 76),(R (R Z5368 u22 22) u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6512,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3274 63),(R Z7336 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4793 u22 22) u86 86) u107 107),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6745,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7581 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3881,Z7731,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z940 u17 17),(R Z5141 u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1943,Z5918,Z1943,Z1943⟩,⟨(R u113 Z2955 113),Z6979,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R (R Z4294 u22 22) u86 86),Z262,Z262⟩,⟨Z1287,(R Z5282 u84 84),Z1287,Z1287⟩,⟨(R Z2158 u44 44),Z6264,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3196,(R Z7116 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z455,(R Z4664 u106 106),Z455,Z455⟩,⟨Z1495,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1495,Z1495⟩,⟨Z2478,Z6572,Z2478,Z2478⟩,⟨Z3351,Z7358,Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4853 u107 107),Z696,Z696⟩,⟨(R u100 Z1754 100),Z5791,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2685 100),Z6807,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3665,(R Z7615 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R Z7753 u104 104),(R u1 Z90 1)⟩,⟨(R u18 Z985 18),(R (R Z5174 u106 106) u112 112),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2002,Z6000,Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7009 u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z298 u86 86),Z4360,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5307 u84 84) u112 112),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2326,(R Z6344 u118 118),Z2326,Z2326⟩,⟨(R Z3229 u118 118),Z7136,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4728,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1530,Z1530⟩,⟨(R u113 Z2533 113),(R Z6644 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,(R Z7416 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z717,Z4880,Z717,Z717⟩,⟨(R u100 Z1854 100),(R Z5811 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2775 u22 22),Z6831,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3722,Z7642,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4172,Z7786,Z141⟩,⟨Z1142,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1142,Z1142⟩,⟨Z2045,Z6092,Z2045,Z2045⟩,⟨Z3086,Z7035,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),Z4512,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1388,Z1388⟩,⟨Z2357,Z6452,Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z7162,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4772 u84 84),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5636 u106 106) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6719,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3519,(R Z7468 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z744 79),(R Z4901 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,Z5829,Z1899,Z1899⟩,⟨(R u127 Z2840 127),(R Z6868 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,(R Z7672 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7708,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z5083 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R (R Z5857 u107 107) u112 112),Z1931,Z1931⟩,⟨Z2912,Z6929,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4266 u22 22) u86 86),(R Z7831 u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5259 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2135 u107 107),Z6160,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3162 127),Z7101,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4630,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,(R (R Z5372 u22 22) u86 86),Z1470,Z1470⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6528 u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3317,Z7342,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R (R Z4797 u22 22) u86 86) u124 124),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5731,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6768,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,Z7735,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5158 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,Z5956,Z1959,Z1959⟩,⟨Z2965,Z6988,Z2965,Z2965⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4302 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1292 26),(R (R Z5288 u84 84) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2210 u44 44),Z6284,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3209,Z7120,Z3209,Z3209⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4680 u107 107) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1500,(R (R (R (R Z5397 u22 22) u86 86) u106 106) u107 107),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6592,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R Z7363 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z704,Z4858,Z704,Z704⟩,⟨Z1783,(R (R Z5796 u106 106) u107 107),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6818,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3682,Z7627,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4128 u22 22) u86 86),Z7758,(R u1 Z103 1)⟩,⟨Z1038,(R Z5183 u112 112),Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z6020,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7015,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4444 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R (R Z5316 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2343,Z6408,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z7145 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4756,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5414 u22 22) u86 86) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6664,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z7427 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z721,(R Z4886 u106 106),Z721,Z721⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5816 u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2779 u22 22),(R Z6837 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3739,Z7648,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4188,(R Z7800 u104 104),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R Z3094 u44 44),Z7057,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z360,Z4534,Z360,Z360⟩,⟨Z1393,(R (R Z5352 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2361,(R Z6468 u104 104),Z2361,Z2361⟩,⟨(R u127 Z3261 127),Z7171,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4777 u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,Z5655,Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6727,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,(R Z7473 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),(R Z5061 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1906,(R Z5835 u124 124),Z1906,Z1906⟩,⟨(R u127 Z2849 127),Z6880,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3800,(R Z7683 u118 118),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3817,Z7689,(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R (R Z5069 u84 84) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,(R (R Z5843 u106 106) u112 112),Z1919,Z1919⟩,⟨Z2860,Z6891,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z178 76),(R Z4218 u84 84),Z7812,(R u76 Z178 76)⟩,⟨Z1167,(R (R Z5241 u84 84) u107 107),Z1167,Z1167⟩,⟨Z2095,Z6122,Z2095,Z2095⟩,⟨(R u63 Z3126 63),Z7065,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4596 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1399,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1399,Z1399⟩,⟨Z2366,(R Z6488 u118 118),Z2366,Z2366⟩,⟨(R u63 Z3267 63),Z7304,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4782 u84 84) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1647 88),(R Z5704 u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z7568,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7717 u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5127,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1936,(R Z5865 u112 112),Z1936,Z1936⟩,⟨(R u49 Z2932 49),(R Z6964 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4280 u22 22) u86 86),(R Z7849 u118 118),(R u65 Z238 65)⟩,⟨(R u26 Z1242 26),(R Z5265 u84 84),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,⟨Z3175,Z7108,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4644 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R (R (R Z5386 u22 22) u86 86) u112 112),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z7347,Z3322,Z3322⟩⟩,⟨⟨Z688,Z4827,Z688,Z688⟩,⟨(R Z1733 u36 36),(R Z5738 u107 107),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2665,(R Z6777 u118 118),Z2665,Z2665⟩,⟨Z3639,Z7601,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,Z7745,(R u65 Z63 65)⟩,⟨(R u18 Z972 18),(R Z5166 u107 107),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5980,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2976,(R Z6994 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z286,(R (R Z4310 u22 22) u86 86),Z286,Z286⟩,⟨(R u26 Z1298 26),(R (R Z5293 u84 84) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2302,Z6304,Z2302,Z2302⟩,⟨Z3219,Z7127,Z3219,Z3219⟩⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨(R u26 Z1507 26),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),Z6616,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7382 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z710,Z4873,Z710,Z710⟩,⟨(R u100 Z1798 100),(R Z5801 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),Z6823,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,Z7633,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,Z7767,(R u65 Z118 65)⟩,⟨Z1064,(R Z5192 u124 124),Z1064,Z1064⟩,⟨Z2032,Z6032,Z2032,Z2032⟩,⟨(R u63 Z3025 63),(R Z7021 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4484,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1369,Z1369⟩,⟨Z2349,(R Z6424 u104 104),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7152 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4763,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5477 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6696 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,Z7440,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z728 15),(R Z4891 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,(R (R Z5821 u106 106) u124 124),Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6847,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3761,Z7656,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3829,Z7694,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),(R (R Z5075 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1924,(R (R Z5847 u106 106) u112 112),Z1924,Z1924⟩,⟨(R Z2882 u24 24),Z6898,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4228 u84 84) u106 106),(R Z7817 u118 118),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R Z5246 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2107,Z6132,Z2107,Z2107⟩,⟨(R u63 Z3137 63),(R Z7075 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4608 u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1407 26),(R (R Z5365 u22 22) u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2383,Z6500,Z2383,Z2383⟩,⟨(R u63 Z3271 63),Z7331,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4790 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,(R Z5721 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6741 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7576 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7728 u118 118),Z35⟩,⟨Z917,Z5137,Z917,Z917⟩,⟨Z1940,Z5882,Z1940,Z1940⟩,⟨(R u113 Z2947 113),Z6974,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R (R (R Z4288 u22 22) u86 86) u106 106),Z249,Z249⟩,⟨(R Z1283 u90 90),(R (R Z5278 u84 84) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6252,Z2155,Z2155⟩,⟨Z3192,Z7112,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z449 65),(R Z4656 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1492,Z1492⟩,⟨(R Z2475 u44 44),(R Z6564 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3327,Z7352,Z3327,Z3327⟩⟩,⟨⟨Z693,Z4850,Z693,Z693⟩,⟨Z1737,(R Z5749 u112 112),Z1737,Z1737⟩,⟨(R Z2672 u36 36),(R Z6786 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3651,Z7611,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4032,(R Z7750 u104 104),(R Z87 u82 82)⟩,⟨Z979,(R Z5170 u124 124),Z979,Z979⟩,⟨Z1978,Z5988,Z1978,Z1978⟩,⟨(R u26 Z2981 26),(R Z6999 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z295,(R Z4348 u107 107),Z295,Z295⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5297 u84 84) u106 106),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2317,Z6328,Z2317,Z2317⟩,⟨Z3226,Z7133,Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4716 u112 112) u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1516,(R (R (R (R Z5406 u22 22) u86 86) u107 107) u124 124),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6632 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R Z7395 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z714,(R Z4877 u107 107),Z714,Z714⟩,⟨(R u100 Z1848 100),(R Z5807 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2750 u118 118),Z6828,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3713,Z7639,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u106 106),(R (R Z7780 u104 104) u118 118),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5197 u22 22) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2039,Z6068,Z2039,Z2039⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7032 u118 118),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4500 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5343 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2353,(R Z6444 u118 118),Z2353,Z2353⟩,⟨(R u127 Z3253 127),(R Z7157 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4767,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5604 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6712 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,Z7450,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z741 15),(R Z4898 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R Z5825 u107 107),Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z6865 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R Z7669 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,Z7702,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R Z5080 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1928,(R Z5854 u107 107),Z1928,Z1928⟩,⟨(R u88 Z2892 88),Z6921,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4252 u84 84),(R (R Z7828 u104 104) u118 118),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5253 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6146,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3152 127),Z7097,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,Z4620,Z406,Z406⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5369 u22 22) u86 86) u112 112),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6520,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),Z7339,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4794 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5726 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6747,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7584,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7732 u118 118),(R u1 Z39 1)⟩,⟨(R Z941 u17 17),(R Z5144 u112 112),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1944,Z5922,Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R Z6980 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4296 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1289 26),(R (R Z5283 u84 84) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2159 u44 44),(R Z6268 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3197,Z7117,Z3197,Z3197⟩⟩,⟨⟨Z459,(R (R Z4668 u106 106) u124 124),Z459,Z459⟩,⟨Z1496,(R (R Z5394 u22 22) u86 86),Z1496,Z1496⟩,⟨(R Z2479 u44 44),(R Z6576 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,Z7359,Z3352,Z3352⟩⟩,⟨⟨Z697,Z4854,Z697,Z697⟩,⟨(R Z1763 u106 106),(R Z5792 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6811 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3668,(R (R Z7616 u104 104) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4124 u84 84),Z7755,(R u1 Z91 1)⟩,⟨(R u18 Z986 18),(R (R Z5176 u106 106) u124 124),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2003,(R Z6004 u104 104),Z2003,Z2003⟩,⟨(R (R Z3013 u90 90) u124 124),Z7012,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z299 u86 86),Z4368,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u26 Z1307 26),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2329,Z6348,Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7138 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4732 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5411 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,Z7422,Z3456,Z3456⟩⟩,⟨⟨Z718,(R Z4881 u124 124),Z718,Z718⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5812 u112 112) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2776 u22 22),(R Z6832 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3733,Z7644,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4174 u112 112),Z7793,(R Z162 u12 12)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5202 u22 22) u84 84) u86 86) u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2046,(R Z6096 u118 118),Z2046,Z2046⟩,⟨Z3089,(R Z7036 u118 118),Z3089,Z3089⟩⟩,⟨⟨Z349,Z4522,Z349,Z349⟩,⟨Z1389,(R (R Z5349 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2358,Z6456,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7167,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4773 u84 84),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1606,(R Z5640 u107 107),Z1606,Z1606⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6720,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3524,(R Z7470 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),Z4902,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1900,Z5831,Z1900,Z1900⟩,⟨(R u127 Z2841 127),Z6870,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3793,Z7674,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7709,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1932,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R Z6930 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4268 u22 22) u86 86),(R (R Z7832 u104 104) u118 118),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5260 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2141,(R Z6164 u118 118),Z2141,Z2141⟩,⟨(R u127 Z3163 127),Z7104,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4632,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1478,(R (R Z5382 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2401,Z6532,Z2401,Z2401⟩,⟨Z3318,Z7343,Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R Z4798 u22 22) u86 86),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6769,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7590 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z3986 u22 22) u86 86),Z7740,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z965 u84 84),Z5160,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨Z2966,Z6989,Z2966,Z2966⟩⟩,⟨⟨Z275,(R (R Z4303 u22 22) u86 86),Z275,Z275⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z5289 u84 84),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R Z2212 u44 44),(R Z6288 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,(R Z7121 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z481 u12 12),(R Z4684 u107 107),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1501 26),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2515 49),(R Z6596 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z7369,Z3372,Z3372⟩⟩,⟨⟨Z705,Z4868,Z705,Z705⟩,⟨(R Z1786 u36 36),(R Z5797 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2712 49),Z6819,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3684,(R Z7628 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,Z7763,(R u1 Z104 1)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5186,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),(R Z6024 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7016 u104 104),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4452,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,(R (R Z5318 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2344,Z6410,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z7146,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4757,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1549 u90 90),(R (R (R Z5415 u22 22) u86 86) u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),(R Z6668 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3464,Z7430,Z3464,Z3464⟩⟩,⟨⟨Z722,(R (R Z4887 u106 106) u124 124),Z722,Z722⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5817 u106 106) u107 107),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2806,Z6838,Z2806,Z2806⟩,⟨Z3756,Z7649,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R Z7801 u104 104) u118 118),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1159 88),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,Z6108,Z2084,Z2084⟩,⟨(R Z3095 u44 44),Z7058,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z364,(R Z4538 u112 112),Z364,Z364⟩,⟨Z1394,(R (R Z5354 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2362,Z6472,Z2362,Z2362⟩,⟨(R u127 Z3263 127),(R Z7172 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4778 u84 84) u107 107),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1630 u24 24),Z5658,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6728,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3543,Z7475,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z749 79),(R Z5062 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1907,(R (R Z5838 u106 106) u107 107),Z1907,Z1907⟩,⟨(R u127 Z2850 127),(R Z6881 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3810,Z7684,Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32791 ok32791)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s22714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918817891967893528) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 103360469008444) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 909824988512075826) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672658288700)) (node (node (lf 5033271307) (lf 123157785034792) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 6124985639985762959368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 1098999263142838352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375385)) (node (node (lf 12013723795) (lf 9298140900131284402234) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 7305739392490930634764) (lf 101717107974297) (lf 101717107974297)) (lf 16040911047) (lf 3293529)) (node (node (lf 14698127515) (lf 76972189941772) (lf 14698127515) (lf 14698127515)) (node (lf 13691846788) (lf 9002812839971183280166) (lf 13691846788) (lf 13691846788)) (lf 9224480056519836713138) (lf 131952334995496))) (node (node (node (lf 1409359877) (lf 1008918476918194200) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 1004423676470984774) (lf 2751782921) (lf 2751782921)) (node (lf 44535388905489) (lf 101162318168120) (lf 44535388905489) (lf 44535388905489)) (lf 1007727)) (node (node (lf 5167620109) (lf 123159664312360) (lf 5167620109) (lf 5167620109)) (node (lf 4094074901) (lf 765686709349597192) (lf 4094074901) (lf 4094074901)) (lf 1567303803656044572) (lf 3260709)) (node (node (lf 10537345173) (lf 1008919579919499340) (lf 10537345173) (lf 10537345173)) (node (lf 138001394393267) (lf 909804096448970764) (lf 138001394393267) (lf 138001394393267)) (lf 7315742763) (lf 3482023)) (node (node (lf 103914386186381) (lf 1004418175557320724) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575462789254) (lf 9002920926362240368678) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2023543) (lf 1080966176089964602))) (node (node (node (lf 10134560903) (lf 7379535384781250838556) (lf 10134560903) (lf 10134560903)) (node (lf 892971) (lf 14965997648) (lf 892971) (lf 892971)) (node (lf 14698569875) (lf 945859283089244220) (lf 14698569875) (lf 14698569875)) (lf 8658067577)) (node (node (lf 5301985295) (lf 1008906384169156660) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 846751503984590856) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1826911) (lf 3522871)) (node (node (lf 14429642899) (lf 9150566962934502342742) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 765693307761541140) (lf 68723570860085) (lf 68723570860085)) (lf 7449731119) (lf 3391869)) (node (node (lf 270351) (lf 1099000915765919782) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 828755795293700138) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13872528070710259515480) (lf 1008892088101863440))) (node (node (node (lf 79791760605864921497911300) (lf 837768490630152232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 14966161496) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 1098987168515063878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3285391)) (node (node (lf 10035389081661512728584) (lf 9298239976024551850036) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107986675685277862) (lf 7305658327697637818380) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 13060808272824844976194) (lf 3211601)) (node (node (lf 88520954912905) (lf 891787499385962504) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 846758101054357524) (lf 516155) (lf 516155)) (lf 1657395039200706640) (lf 89620666974236)) (node (node (lf 1826959) (lf 122607492595762) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212746) (lf 945849386142416938) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16980599027) (lf 8043681215233716191248)))) (node (node (node (node (lf 9518817189505810874372) (lf 1080947480969150488) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368103) (lf 1004423675799896124) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 97863783350322) (lf 131405532717199) (lf 131405532717199)) (lf 141304224719069)) (node (node (lf 11476770955) (lf 1117002666804314152) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 666607517547266056) (lf 1482805) (lf 1482805)) (node (lf 138003407790235) (lf 134148204101720) (lf 138003407790235) (lf 138003407790235)) (lf 3522841)) (node (node (lf 14161436819) (lf 7896134315027861192776) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297241) (lf 828739304498331660) (lf 136901614297241) (lf 136901614297241)) (lf 15503777959) (lf 3277149)) (node (node (lf 8043618171440365453450) (lf 990868890211549196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 828753596807315494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13724918087124272316468) (lf 819754099167117364))) (node (node (node (lf 172037) (lf 9150548914451132366872) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 111057050402890) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 1098979471933505592) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 115457138689183988937637950)) (node (node (lf 86321394720901) (lf 138553498501160) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916265447603) (lf 801715507710803976) (lf 103916265447603) (lf 103916265447603)) (lf 14832853149) (lf 3375401)) (node (node (lf 10537312389) (lf 1008926176989364300) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 990868890010124300) (lf 102816351084699) (lf 102816351084699)) (lf 16846250187) (lf 3277173)) (node (node (lf 121506840682637) (lf 122605479493652) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535120453641) (lf 1098969576328790054) (lf 44535120453641) (lf 44535120453641)) (lf 16712130803) (lf 1080976071694614604))) (node (node (node (lf 13355835527) (lf 9298059818845317169180) (lf 13355835527) (lf 13355835527)) (node (lf 892989) (lf 14966161488) (lf 892989) (lf 892989)) (node (lf 1810643) (lf 990895279363031100) (lf 1810643) (lf 1810643)) (lf 17249050865)) (node (node (lf 13892722831) (lf 1008916279773954100) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 990866690986868744) (lf 65424633258023) (lf 65424633258023)) (lf 1843423) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 9298276023513268551766) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 9002812830075578630164) (lf 8389107765) (lf 8389107765)) (lf 16175194287) (lf 3359103)) (node (node (lf 778263) (lf 1004413778987139114) (lf 778263) (lf 778263)) (node (lf 113813212455051) (lf 846770193803214890) (lf 113813212455051) (lf 113813212455051)) (lf 13872528070710259286072) (lf 1116971880478474256))) (node (node (node (lf 84122371432583) (lf 1080962874132037672) (lf 84122371432583) (lf 84122371432583)) (node (lf 1974447) (lf 122610311331932) (lf 1974447) (lf 1974447)) (node (lf 999917328870719638) (lf 945866979670638666) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260681)) (node (node (lf 88520417976457) (lf 1008919578443104310) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 6789167508031340363788) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 3162451)) (node (node (lf 720660063086346376) (lf 122604673957896) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17248526521) (lf 990873288056635412) (lf 17248526521) (lf 17248526521)) (lf 7852679251) (lf 123156242333724)) (node (node (lf 2214797329) (lf 1098976173398679602) (lf 2214797329) (lf 2214797329)) (node (lf 44535388921869) (lf 9003001993354556440618) (lf 44535388921869) (lf 44535388921869)) (lf 16846315739) (lf 1008923973939544080)))) (node (node (node (node (lf 1335429) (lf 7379508360984463310872) (lf 1335429) (lf 1335429)) (node (lf 10847144912192706764806) (lf 1099000917242314812) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1071978770998018190) (lf 1098976173398786098) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1153060609606975676)) (node (node (lf 11476885643) (lf 1117004865827602472) (lf 11476885643) (lf 11476885643)) (node (lf 4094074931) (lf 6272640657369000624136) (lf 4094074931) (lf 4094074931)) (lf 9224371956933029609626) (lf 3522845)) (node (node (lf 10182836929063844724740) (lf 1008923977697640520) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 846753701128798220) (lf 16711622809) (lf 16711622809)) (lf 16712081609) (lf 3260771)) (node (node (lf 51131384569877) (lf 1004393986301149204) (lf 51131384569877) (lf 51131384569877)) (node (lf 113812943986823) (lf 846767994779959334) (lf 113812943986823) (lf 113812943986823)) (lf 136905641320629) (lf 123157383241780))) (node (node (node (lf 10000375941) (lf 1135030261601239064) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 122609103208522) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470404365078690807826) (lf 891816086218522684) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105567)) (node (node (lf 702640716170477700) (lf 9297969756748374245422) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573461) (lf 828737104132898824) (lf 134702322573461) (lf 134702322573461)) (lf 15101304989) (lf 3359023)) (node (node (lf 3691192343) (lf 1135030265090900044) (lf 3691192343) (lf 3691192343)) (node (lf 846779546229620890) (lf 990868891083964428) (lf 846779546229620890) (lf 846779546229620890)) (lf 68727060930637) (lf 3408249)) (node (node (lf 121508719730829) (lf 1004403883113906214) (lf 121508719730829) (lf 121508719730829)) (node (lf 13490512009) (lf 6789203553321033809962) (lf 13490512009) (lf 13490512009)) (lf 16577880279) (lf 131956429054064))) (node (node (node (lf 7305658333200028598407) (lf 9150548916650155622428) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 122609640079442) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728661) (lf 909835983628353606) (lf 1728661) (lf 1728661)) (lf 17249018081)) (node (node (lf 13892706439) (lf 9298077846437966217268) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 74774039166984) (lf 101717107957927) (lf 101717107957927)) (lf 140752589668572) (lf 3260743)) (node (node (lf 48929945329673) (lf 1117024664016584816) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 828743702544842772) (lf 12685107357) (lf 12685107357)) (lf 16040911023) (lf 89619861667856)) (node (node (lf 1319063) (lf 122606955888682) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 9002857878166480322602) (lf 129207314800843) (lf 129207314800843)) (lf 17249018101) (lf 7379508356586416799760))) (node (node (node (lf 110511187435657) (lf 927841584031383592) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 134155384815724) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1098989367538319434) (lf 66526426882121) (lf 66526426882121)) (lf 3457297)) (node (node (lf 720655664502898824) (lf 1135030263614505014) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772715033) (lf 765688907835981836) (lf 31339772715033) (lf 31339772715033)) (lf 893029) (lf 3293523)) (node (node (lf 828750302635262088) (lf 122604674023432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2105529) (lf 1098959680724205588) (lf 2105529) (lf 2105529)) (lf 16846332147) (lf 98966985670696)) (node (node (lf 15100813469) (lf 122607895183416) (lf 15100813469) (lf 15100813469)) (node (lf 51132727140365) (lf 828760195219259442) (lf 51132727140365) (lf 51132727140365)) (lf 16846119099) (lf 1135030261064368144)))) (node (node (node (node (lf 1204363) (lf 9150422813661565763608) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 945864779774967878) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843434569) (lf 9002857885863061717048) (lf 62127843434569) (lf 62127843434569)) (lf 1153060609204125884)) (node (node (lf 1155085) (lf 1080977167783411752) (lf 1155085) (lf 1155085)) (node (lf 4094107701) (lf 747672312182259720) (lf 4094107701) (lf 4094107701)) (lf 51133398229021) (lf 3522847)) (node (node (lf 10537312403) (lf 1117015866312949832) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 9002857861673805905932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16644882632) (lf 3375473)) (node (node (lf 85837127663781805736280076) (lf 1004411578487455764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 891803991053746214) (lf 118211393151111) (lf 118211393151111)) (lf 139104933028021) (lf 123157517459510))) (node (node (node (lf 2617319431) (lf 927827290380107804) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1099000918181838922) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698602707) (lf 103359999246396) (lf 14698602707) (lf 14698602707)) (lf 2023663)) (node (node (lf 918820095354028164) (lf 1008919577906233390) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859460757) (lf 7305757404690416893960) (lf 134702859460757) (lf 134702859460757)) (lf 16980353229) (lf 3309875)) (node (node (lf 10268893319) (lf 1080987069696573518) (lf 10268893319) (lf 10268893319)) (node (lf 1126002723126591642) (lf 6789167512429386874900) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 110016824881924623630630988) (lf 3539321)) (node (node (lf 8117414157133615939724) (lf 122606687289382) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081294923) (lf 801734199408476202) (lf 50033081294923) (lf 50033081294923)) (lf 16577650871) (lf 6641512492847125954576))) (node (node (node (lf 40134926016521) (lf 1135030261869674524) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 122609640243282) (lf 11745452199) (lf 11745452199)) (node (lf 16443482261) (lf 945864780647383110) (lf 16443482261) (lf 16443482261)) (lf 2105569)) (node (node (lf 44531361882121) (lf 1008926175378751540) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 6936642381429482881036) (lf 135802102669479) (lf 135802102669479)) (lf 140752589668512) (lf 3244363)) (node (node (lf 84628054252200188107210760) (lf 1004384089891045384) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 846758099175309332) (lf 12685058205) (lf 12685058205)) (lf 1657395039200723052) (lf 734172511369134104)) (node (node (lf 1269903) (lf 1004411580500721714) (lf 1269903) (lf 1269903)) (node (lf 1053962173398221003) (lf 93464394596394) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2056315) (lf 9297969740255699828752))) (node (node (node (lf 900803497552822404) (lf 1116992771199516712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816619602099) (lf 6936606350433440595976) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486510664) (lf 120952453791824) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3195157)) (node (node (lf 5570453523) (lf 1008918479199895610) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 6789203536828359393292) (lf 66524279119913) (lf 66524279119913)) (lf 1958119) (lf 3178841)) (node (node (lf 6107389979) (lf 1099000913752653832) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 6936741474914936373286) (lf 680003) (lf 680003)) (lf 16577880243) (lf 112161125400616)) (node (node (lf 1319057) (lf 122607895412792) (lf 1319057) (lf 1319057)) (node (lf 13758980237) (lf 8117414167024857743410) (lf 13758980237) (lf 13758980237)) (lf 68727329366077) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 90119) (lf 927825091356852248) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1004418178241675324) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 97862441107506) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 114852675792889672121417788)) (node (node (lf 5033517067) (lf 918844280247222312) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 6789068426640514777096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 134148204101712) (lf 138003542139083) (lf 138003542139083)) (lf 3408153)) (node (node (lf 14161207443) (lf 1008918480139419720) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 7453313345080875483148) (lf 136901614297269) (lf 136901614297269)) (lf 16040911015) (lf 3490139)) (node (node (lf 14698111123) (lf 122604942393356) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 6936804525309719674918) (lf 47834058006599) (lf 47834058006599)) (lf 2007157) (lf 136350381572136))) (node (node (node (lf 73733) (lf 7896134288639582126104) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 122608834936902) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418129) (lf 1098979471933440056) (lf 62127843418129) (lf 62127843418129)) (lf 974959)) (node (node (lf 86321394720907) (lf 123159932780584) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852236853) (lf 765686710691774472) (lf 7852236853) (lf 7852236853)) (lf 1567320846287716380) (lf 3309861)) (node (node (lf 10268876933) (lf 8043744298613848326220) (lf 10268876933) (lf 10268876933)) (node (lf 103916399583387) (lf 8117477196528920117260) (lf 103916399583387) (lf 103916399583387)) (lf 7181262891) (lf 3506545)) (node (node (lf 121506572230797) (lf 81370236518420) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865442438) (lf 91265371340838) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147479) (lf 1135009371618508858))) (node (node (node (lf 11208302727) (lf 7896107269240841109532) (lf 11208302727) (lf 11208302727)) (node (lf 7315365931) (lf 120952655151184) (lf 7315365931) (lf 7315365931)) (node (lf 16309182611) (lf 9002956967253887303740) (lf 16309182611) (lf 16309182611)) (lf 8658067569)) (node (node (lf 9731956875) (lf 9297978767246163886132) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520925844) (lf 9002857859474782650376) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 778331) (lf 3359035)) (node (node (lf 12282159239) (lf 1080987070233444438) (lf 12282159239) (lf 12282159239)) (node (lf 4094124061) (lf 6936777493816350752788) (lf 4094124061) (lf 4094124061)) (lf 16175194347) (lf 3416479)) (node (node (lf 778273) (lf 828755796300333098) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 828755795830571050) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13872528070710259515448) (lf 810727101253877776))) (node (node (node (lf 79791760605869319544422404) (lf 900818886352863272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 134148203995224) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 111056580640842) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 10035389081661512712200) (lf 1008916279908171830) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107986675685277846) (lf 8117315066942334484492) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1925351) (lf 3244369)) (node (node (lf 101715631349909) (lf 1004411577682149384) (lf 101715631349909) (lf 101715631349909)) (node (lf 516151) (lf 9002857866071852417044) (lf 516151) (lf 516151)) (lf 1974511) (lf 810737553593761820)) (node (node (lf 999887088542466190) (lf 990889780932476978) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1679437) (lf 990885382684606506) (lf 1679437) (lf 1679437)) (lf 16980599019) (lf 1008916277358034960)))) (node (node (node (node (lf 1106053) (lf 1116976278524985368) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 103361341546556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 1098976173398622258) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141304224719037)) (node (node (lf 13624254603) (lf 927853678659469352) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 8117233999950018412552) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675210) (lf 1098999263142969436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 8043708267617806041160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 9002839847275296391180) (lf 12416622745) (lf 12416622745)) (lf 16712081639) (lf 3318163)) (node (node (lf 1286173) (lf 1004423672578670604) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 8117396146029278461990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13724936101522781798452) (lf 837768497676632116))) (node (node (node (lf 9463472261) (lf 1008926173499703320) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 122609103142986) (lf 3959808043) (lf 3959808043)) (node (lf 12396716465226540220432) (lf 990893080339775544) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105595)) (node (node (lf 112709673787525) (lf 1135039055815114792) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 9002812823478508863496) (lf 101716973740181) (lf 101716973740181)) (lf 139103053766813) (lf 3457321)) (node (node (lf 12147990677) (lf 8855419052257054507084) (lf 12147990677) (lf 12147990677)) (node (lf 138001260109995) (lf 76973062357004) (lf 138001260109995) (lf 138001260109995)) (lf 16846250155) (lf 3309941)) (node (node (lf 103914386137229) (lf 1098959680724262932) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 91266713583654) (lf 48933166964745) (lf 48933166964745)) (lf 16712130791) (lf 123159128072270))) (node (node (node (lf 11208417415) (lf 1008918477186629660) (lf 11208417415) (lf 11208417415)) (node (lf 892941) (lf 134148203995216) (lf 892941) (lf 892941)) (node (lf 16443482323) (lf 9003002003250161090620) (lf 16443482323) (lf 16443482323)) (lf 17249050849)) (node (node (lf 11745222795) (lf 9298059832039456702516) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 74774039101448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827035) (lf 3162439)) (node (node (lf 1253401) (lf 1080987070501879898) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 6936804515414115024916) (lf 68723570810909) (lf 68723570810909)) (lf 16040943823) (lf 3383707)) (node (node (lf 516111) (lf 93464864358442) (lf 516111) (lf 516111)) (node (lf 129207314784459) (lf 846770194340085802) (lf 129207314784459) (lf 129207314784459)) (lf 13872528070710125068344) (lf 6641611572038928285712))) (node (node (node (lf 110510650499207) (lf 1135006070465789992) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174669969) (lf 1098999263142862940) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951382) (lf 111057922883658) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326217)) (node (node (lf 9731940489) (lf 1008923976489680950) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813353) (lf 6936741460621285212172) (lf 31339772813353) (lf 31339772813353)) (lf 1990819) (lf 3195219)) (node (node (lf 828750302635278484) (lf 945830694914506760) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548449) (lf 81371108868116) (lf 1548449) (lf 1548449)) (lf 7852679219) (lf 1080953531236483100)) (node (node (lf 10805813401) (lf 1099000916571226162) (lf 10805813401) (lf 10805813401)) (node (lf 59929625469003) (lf 6936804531906789441586) (lf 59929625469003) (lf 59929625469003)) (lf 16846315707) (lf 1008926172962832400)))) (node (node (node (node (lf 1138823) (lf 1008905282778464280) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1004413780866187334) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523156041) (lf 846777890384609336) (lf 44535523156041) (lf 44535523156041)) (lf 9445872513900345000124)) (node (node (lf 13624369291) (lf 1135019264605519912) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 6936723444023752441864) (lf 64325524299827) (lf 64325524299827)) (lf 9224371956382669815962) (lf 3408159)) (node (node (lf 10182836931262867980292) (lf 1008926176720928840) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116994424628740248) (lf 7748479264659274694668) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 136355549855944) (lf 3244397)) (node (node (lf 51131384569869) (lf 1004400583371014164) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 846767995316830246) (lf 127008023060679) (lf 127008023060679)) (lf 16980549875) (lf 1135006073083625524))) (node (node (node (lf 1155205) (lf 810733698323644444) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 1004423676739420234) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12470512451469747699730) (lf 891816087560699964) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056439)) (node (node (lf 7526974222789667537028) (lf 1008916279371300910) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447573) (lf 8117396129536604045320) (lf 103916265447573) (lf 103916265447573)) (lf 139103322218701) (lf 3457327)) (node (node (lf 5838675991) (lf 8043744299713359953998) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450858) (lf 9003001976861882023948) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 8389533805) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 1004406082137194534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512009) (lf 6936777505910978658346) (lf 13490512009) (lf 13490512009)) (lf 16577880247) (lf 138553498820732))) (node (node (node (lf 1122313) (lf 1008926173768138780) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852390) (lf 990907373118521426) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400341) (lf 990900775847329862) (lf 16443400341) (lf 16443400341)) (lf 2105593)) (node (node (lf 13892968591) (lf 1008919578308886580) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1098953083654438920) (lf 101717107957911) (lf 101717107957911)) (lf 123709958095008) (lf 3342663)) (node (node (lf 48932092846101) (lf 1135039062526099568) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091067) (lf 9002839851673342902292) (lf 16980091067) (lf 16980091067)) (lf 16040714415) (lf 810737552788455440)) (node (node (lf 1319055) (lf 1099000916034355242) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 891806191956049962) (lf 120410416439435) (lf 120410416439435)) (lf 16712114361) (lf 7527082309176361648144))) (node (node (node (lf 684626317392527492) (lf 963870381587218472) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284441139) (lf 6124949611188743929864) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106505241) (lf 990907372917112912) (lf 48934106505241) (lf 48934106505241)) (lf 3490065)) (node (node (lf 1204243) (lf 1008916280176607290) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 7748398199865981878284) (lf 66524279136297) (lf 66524279136297)) (lf 958565) (lf 3342675)) (node (node (lf 1269787) (lf 1004423672310235144) (lf 1269787) (lf 1269787)) (node (lf 140750106329248) (lf 990873289130475540) (lf 140750106329248) (lf 140750106329248)) (lf 16443662547) (lf 100066497314856)) (node (node (lf 10805780625) (lf 1004418177973239864) (lf 10805780625) (lf 10805780625)) (node (lf 59928820162573) (lf 9002839868166017318962) (lf 59928820162573) (lf 59928820162573)) (lf 9298289549712696230074) (lf 7379400274593406222360)))) (node (node (node (node (lf 1335435) (lf 7527172385566955733016) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1004418178912763974) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523123217) (lf 891813888537444408) (lf 44535523123217) (lf 44535523123217)) (lf 1056887)) (node (node (lf 1946296333) (lf 1117005965339246632) (lf 1946296333) (lf 1946296333)) (node (lf 64325524332597) (lf 6789167505832317108232) (lf 64325524332597) (lf 64325524332597)) (lf 68725718605853) (lf 3178789)) (node (node (lf 12147925139) (lf 1135030264822464584) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 891789697402585100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16644964552) (lf 3408241)) (node (node (lf 85837127663780156267462668) (lf 81370236452884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035945575865450695) (lf 891803992932794406) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16712114357) (lf 1080963977066709046))) (node (node (node (lf 4764803079) (lf 123155771621404) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 115455096930384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309215443) (lf 990895278289190972) (lf 16309215443) (lf 16309215443)) (lf 2023647)) (node (node (lf 918820095555379332) (lf 1008923975952810030) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 846777897163571348) (lf 846751502105542664) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738461) (lf 3359031)) (node (node (lf 12282175639) (lf 1117015866715603022) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 6936741465019331723284) (lf 1548349) (lf 1548349)) (lf 1957999) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 1004423674323501094) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385855918146) (lf 9002812842170206535722) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 9150697582724241866934) (lf 7526956208386795044880))) (node (node (node (lf 40134926082057) (lf 927837185984806952) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452175) (lf 1098993765584724050) (lf 11745452175) (lf 11745452175)) (node (lf 2007189) (lf 990900775847395398) (lf 2007189) (lf 2007189)) (lf 3162371)) (node (node (lf 10035172900632860393480) (lf 1080987067951743028) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 666609717912698892) (lf 135802102669463) (lf 135802102669463)) (lf 942181) (lf 3260747)) (node (node (lf 84122774184073) (lf 1004393985495842824) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091061) (lf 7748479269057321205780) (lf 16980091061) (lf 16980091061)) (lf 1657386792662171728) (lf 89620398538776)) (node (node (lf 1826971) (lf 1004413779524010034) (lf 1826971) (lf 1826971)) (node (lf 981897982156300426) (lf 990885382684540970) (lf 981897982156300426) (lf 981897982156300426)) (lf 8389615707) (lf 1008906381753237520))) (node (node (node (lf 900803498022609030) (lf 1135007169977434152) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 100617462112403) (lf 630578720528236552) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549287205854838808) (lf 7248478288) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277077)) (node (node (lf 10134659219) (lf 9298077849736501100602) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 8117369110137863028748) (lf 66524279119897) (lf 66524279119897)) (lf 2023655) (lf 3211609)) (node (node (lf 10537361555) (lf 1004400582834143244) (lf 10537361555) (lf 10537361555)) (node (lf 1679561) (lf 7305676356389798494246) (lf 1679561) (lf 1679561)) (lf 16846315731) (lf 117658683621416)) (node (node (lf 15100813457) (lf 1098979471933562936) (lf 15100813457) (lf 15100813457)) (node (lf 14832738445) (lf 846774593728774194) (lf 14832738445) (lf 14832738445)) (lf 68727329235005) (lf 810731499300388888))))) (node (node (node (node (node (lf 155655) (lf 963853888912687128) (lf 155655) (lf 155655)) (node (lf 434217) (lf 122608163684412) (lf 434217) (lf 434217)) (node (lf 131405532717255) (lf 1098976173398556722) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245789)) (node (node (lf 9597722763) (lf 927851479636181032) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 6936642379230459625480) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 1098993765584830546) (lf 138003407855819) (lf 138003407855819)) (lf 3424537)) (node (node (lf 12013756563) (lf 8855355999663247949896) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 828739302619283468) (lf 12416639129) (lf 12416639129)) (lf 16577781959) (lf 3178845)) (node (node (lf 14698111115) (lf 1004418175020449804) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 7305739406784581795878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 68727597867061) (lf 138549404860456))) (node (node (node (lf 1409392645) (lf 1008919576429838360) (lf 1409392645) (lf 1409392645)) (node (lf 3825541129) (lf 1098987168514957382) (lf 3825541129) (lf 3825541129)) (node (lf 62127843385361) (lf 945857084065988664) (lf 62127843385361) (lf 62127843385361)) (lf 974943)) (node (node (lf 112709673787531) (lf 131956428636200) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299797) (lf 6789203534629336137736) (lf 64325524299797) (lf 64325524299797)) (lf 14832853197) (lf 3326245)) (node (node (lf 12147957909) (lf 1008923977966075980) (lf 12147957909) (lf 12147957909)) (node (lf 138001394393259) (lf 945832893065330700) (lf 138001394393259) (lf 138001394393259)) (lf 16040943819) (lf 3539313)) (node (node (lf 88521223348365) (lf 122605479329812) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 990883183661285414) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 123158725419080))) (node (node (node (lf 13355786375) (lf 1008916278163341340) (lf 13355786375) (lf 13355786375)) (node (lf 7315218445) (lf 122610311200848) (lf 7315218445) (lf 7315218445)) (node (lf 133605361377491) (lf 103361341489212) (lf 133605361377491) (lf 133605361377491)) (lf 8658034801)) (node (node (lf 9731956871) (lf 7379535397975390371892) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 891787500258377736) (lf 1499191) (lf 1499191)) (lf 778327) (lf 3391803)) (node (node (lf 14429642887) (lf 1117015867252473942) (lf 14429642887) (lf 14429642887)) (node (lf 8389107771) (lf 801722102901522452) (lf 8389107771) (lf 8389107771)) (lf 16175194343) (lf 3506557)) (node (node (lf 221207) (lf 1004403883382341674) (lf 221207) (lf 221207)) (node (lf 120410416455883) (lf 828755797172748330) (lf 120410416455883) (lf 120410416455883)) (lf 113643749955258445950812216) (lf 918813493921382416))) (node (node (node (lf 79791760605869320014209030) (lf 927840484519739432) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071952929991475342) (lf 134155384815704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 111057922818122) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 9731956877) (lf 8855337975369133785142) (lf 9731956877) (lf 9731956877)) (node (lf 1107986675685179542) (lf 747674511205515276) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1990887) (lf 3260753)) (node (node (lf 101715094446217) (lf 1004413776705437704) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 909808495837659156) (lf 516143) (lf 516143)) (lf 2105585) (lf 819744752848519196)) (node (node (lf 2214830105) (lf 1004423675128807474) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140427) (lf 93465736839210) (lf 51132727140427) (lf 51132727140427)) (lf 16980599003) (lf 1008918476381323280)))) (node (node (node (node (lf 1138821) (lf 1134990677302902808) (lf 1138821) (lf 1138821)) (node (lf 30239321546759) (lf 122608163848252) (lf 30239321546759) (lf 30239321546759)) (node (lf 999912930287337614) (lf 990889781804892210) (lf 999912930287337614) (lf 999912930287337614)) (lf 139104664395965)) (node (node (lf 11476787339) (lf 123158993141800) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 666607518889443336) (lf 3825639475) (lf 3825639475)) (lf 8191345281055680184474) (lf 3473693)) (node (node (lf 1220629) (lf 1008919579651063880) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 7305757406889440149516) (lf 16711622837) (lf 16711622837)) (lf 16175128777) (lf 3514795)) (node (node (lf 33537050976269) (lf 122604942622732) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 828753598149492774) (lf 118211393167559) (lf 118211393167559)) (lf 13724936103172250566708) (lf 963869287243235380))) (node (node (node (lf 10000343173) (lf 1080987066072694808) (lf 10000343173) (lf 10000343173)) (node (lf 7181131819) (lf 1004418179181199434) (lf 7181131819) (lf 7181131819)) (node (lf 1728595) (lf 1098979471933669432) (lf 1728595) (lf 1728595)) (lf 2105591)) (node (node (lf 112710479126669) (lf 7379508373079091216430) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 6936804508817045258248) (lf 134702591025331) (lf 134702591025331)) (lf 15101305037) (lf 3522857)) (node (node (lf 12147925125) (lf 1080987069562355788) (lf 12147925125) (lf 12147925125)) (node (lf 138001260109979) (lf 76973062422540) (lf 138001260109979) (lf 138001260109979)) (lf 15772246187) (lf 3252619)) (node (node (lf 121506572181645) (lf 1099000914557960212) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852041) (lf 1098969576328855590) (lf 48933703852041) (lf 48933703852041)) (lf 16712130775) (lf 123159664943190))) (node (node (node (lf 13355901063) (lf 1008919576698273820) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865924620) (lf 134155384815696) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 14832787605) (lf 1098981670956924988) (lf 14832787605) (lf 14832787605)) (lf 2105597)) (node (node (lf 13892706443) (lf 1008918478797242420) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1098953083654373384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827031) (lf 3211591)) (node (node (lf 48929945346057) (lf 1117015867520909402) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 828743700665794580) (lf 8389107741) (lf 8389107741)) (lf 16040943791) (lf 3408255)) (node (node (lf 86441664369572614215221262) (lf 1004418177033715754) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410282221707) (lf 8117414162626811232298) (lf 120410282221707) (lf 120410282221707)) (lf 16712130805) (lf 1008901983706660880))) (node (node (node (lf 110511187370119) (lf 900819985864507432) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974417) (lf 1099000919389798492) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 1098989367538155594) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375377)) (node (node (lf 10805715085) (lf 1008926175512969270) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 7305676342096147333132) (lf 31339772813337) (lf 31339772813337)) (lf 133056612319394) (lf 3227987)) (node (node (lf 828746454143238280) (lf 1004418174752014344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2105533) (lf 1098959680724140052) (lf 2105533) (lf 2105533)) (lf 7718199347) (lf 1116982328255512604)) (node (node (lf 10805813393) (lf 1004406083345154104) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 828760193340211250) (lf 59928551710733) (lf 59928551710733)) (lf 16846250203) (lf 1080987065535823888)))) (node (node (node (node (lf 1204359) (lf 9297969744653746339864) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 108858027147334) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843434573) (lf 846777890921480248) (lf 62127843434573) (lf 62127843434573)) (lf 1153060609606779068)) (node (node (lf 13624500363) (lf 981897974504865832) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 747672310303211528) (lf 3557187605) (lf 3557187605)) (lf 1810525) (lf 3440927)) (node (node (lf 86321931657363) (lf 8855419050058031251528) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 846753701665669132) (lf 1531963) (lf 1531963)) (lf 16644964582) (lf 3260781)) (node (node (lf 85835946946058649289785356) (lf 1004403881905946644) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118210990497927) (lf 8117414160427787976742) (lf 118210990497927) (lf 118210990497927)) (lf 16443662517) (lf 837769597188259894))) (node (node (node (lf 1220741) (lf 837755296490520604) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422562) (lf 122609103372362) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668770955282) (lf 9002920938456868274236) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056431)) (node (node (lf 918813498284261508) (lf 8855337970971087274030) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859493557) (lf 828737105475076104) (lf 134702859493557) (lf 134702859493557)) (lf 123709890863261) (lf 3506479)) (node (node (lf 5838921751) (lf 1008923978100293710) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486450842) (lf 1098955282677858316) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7584194637) (lf 3473785)) (node (node (lf 8117288054694580748428) (lf 1004411579695415334) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646729) (lf 801734197529428010) (lf 1646729) (lf 1646729)) (lf 16577781975) (lf 138553498501187))) (node (node (node (lf 22541666230281) (lf 1080987066341130268) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142328850567594852366) (lf 1004423677276291154) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2007261) (lf 108858899562566) (lf 2007261) (lf 2007261)) (lf 17248952545)) (node (node (lf 7600842263877932630150) (lf 1008923976355463220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 9003001974662858768392) (lf 135802102669491) (lf 135802102669491)) (lf 1153045214564941984) (lf 3162443)) (node (node (lf 48932092846089) (lf 1135043460572610680) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916399665309) (lf 7305757411287486660628) (lf 103916399665309) (lf 103916399665309)) (lf 8855513644349823500462) (lf 819744752043212816)) (node (node (lf 1826977) (lf 1004403883919212594) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 9002902914162754109482) (lf 129206509461643) (lf 129206509461643)) (lf 17249018041) (lf 7896017190651223769104))) (node (node (node (lf 7379382255801213173892) (lf 123157516566568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11289920813158069854226) (lf 6272523563778688778248) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 66526426882073) (lf 115455969345616) (lf 66526426882073) (lf 66526426882073)) (lf 3522833)) (node (node (lf 3422724115) (lf 8855337977568157040698) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 765688908372852748) (lf 66524279136281) (lf 66524279136281)) (lf 1892455) (lf 3424599)) (node (node (lf 3959660571) (lf 122604674187272) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 1098959680724369428) (lf 581699) (lf 581699)) (lf 16443662515) (lf 102265520603176)) (node (node (lf 1319065) (lf 122607895248952) (lf 1319065) (lf 1319065)) (node (lf 59929625468941) (lf 846774591849726002) (lf 59929625468941) (lf 59929625468941)) (lf 2072701) (lf 7895909108658213191704)))) (node (node (node (node (lf 1335443) (lf 7600959361861928157208) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 108858027212870) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434513) (lf 909828287046959160) (lf 62127843434513) (lf 62127843434513)) (lf 1056879)) (node (node (lf 42333143965709) (lf 1135020364117164072) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639445) (lf 6936741458422261956616) (lf 3825639445) (lf 3825639445)) (lf 68725718491165) (lf 3195173)) (node (node (lf 86321931657349) (lf 9298239987019668127816) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648939) (lf 891789699281633292) (lf 103916399648939) (lf 103916399648939)) (lf 1925227) (lf 3441009)) (node (node (lf 85837127663781805736230924) (lf 122605479264276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 963883583378350214) (lf 9002902911963730853926) (lf 963883583378350214) (lf 963883583378350214)) (lf 16980549813) (lf 1135007172595253302))) (node (node (node (lf 4765048839) (lf 6715425576528734748700) (lf 4765048839) (lf 4765048839)) (node (lf 499755) (lf 122609640030288) (lf 499755) (lf 499755)) (node (lf 14430134419) (lf 103361341423676) (lf 14430134419) (lf 14430134419)) (lf 1958111)) (node (node (lf 3154255887) (lf 7379517383576880857140) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520925874) (lf 846751502642413576) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16980353181) (lf 3424567)) (node (node (lf 14429659287) (lf 1135030265225117774) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 765693305882492948) (lf 4094124085) (lf 4094124085)) (lf 7584211023) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 122606687453222) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99739700883462732043010058) (lf 6936804527508742930474) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 1008889889078575120))) (node (node (node (lf 79790579942186610048679940) (lf 123156979630120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 1099000918718709842) (lf 16040452267) (lf 16040452267)) (node (lf 134155184259220) (lf 108858899628102) (lf 134155184259220) (lf 134155184259220)) (lf 3187075)) (node (node (lf 10035389073414974177288) (lf 1117015864970772532) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135801968418983) (lf 6272640659568023879692) (lf 135801968418983) (lf 135801968418983)) (lf 942183) (lf 3490127)) (node (node (lf 101715094462613) (lf 1004400582565707784) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 846758099712180244) (lf 16980091037) (lf 16980091037)) (lf 13577380161132323242064) (lf 810737553325326360)) (node (node (lf 1237135) (lf 122607492530226) (lf 1237135) (lf 1237135)) (node (lf 1053955576194228362) (lf 93465736773674) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8389615675) (lf 7527172381168909221904))) (node (node (node (lf 900803498022609028) (lf 918836583665713192) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 133602810945683) (lf 8117197971152999383048) (lf 133602810945683) (lf 133602810945683)) (node (lf 12691900403601495359512) (lf 134148203937872) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293461)) (node (node (lf 10403094675) (lf 1008923976758116410) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 9002812825677532119052) (lf 66524279021593) (lf 66524279021593)) (lf 1892551) (lf 3227993)) (node (node (lf 10537361547) (lf 1004403881369075724) (lf 10537361547) (lf 10537361547)) (node (lf 1646725) (lf 765703202024013862) (lf 1646725) (lf 1646725)) (lf 16846315699) (lf 119857706909736)) (node (node (lf 1843361) (lf 1099000916973879352) (lf 1843361) (lf 1843361)) (node (lf 120960038027404) (lf 9002857882564526833714) (lf 120960038027404) (lf 120960038027404)) (lf 68726792364093) (lf 819738698689347608))))) (node (node (node (node (node (lf 155659) (lf 123155503185944) (lf 155659) (lf 155659)) (node (lf 1315106070263562244) (lf 990895278490615868) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 113813078204559) (lf 9002956961756329164850) (lf 113813078204559) (lf 113813078204559)) (lf 139105067245757)) (node (node (lf 10403029131) (lf 123158724673576) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 666607517010395144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 1098999263142838360) (lf 138003407855771) (lf 138003407855771)) (lf 3490073)) (node (node (lf 14161240211) (lf 9298077857433082495048) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 828739303156154380) (lf 16711622839) (lf 16711622839)) (lf 16577781927) (lf 3244381)) (node (node (lf 14698373275) (lf 122604942458892) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 828753596270444582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13724936103172250681444) (lf 123156980588590))) (node (node (node (lf 106501) (lf 1008923974476415000) (lf 106501) (lf 106501)) (node (lf 1333096278779019272) (lf 1099000917913403462) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12396716465226540220488) (lf 101162318233656) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 909407)) (node (node (lf 112710479093899) (lf 136354475212840) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852171285) (lf 801715506368626696) (lf 7852171285) (lf 7852171285)) (lf 16980353243) (lf 3162407)) (node (node (lf 99516339626117) (lf 9298122895628379537484) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001394393243) (lf 76971720179724) (lf 138001394393243) (lf 138001394393243)) (lf 16040943787) (lf 3178869)) (node (node (lf 103914654638221) (lf 1004423673115541524) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933703852103) (lf 91266713518118) (lf 48933703852103) (lf 48933703852103)) (lf 7986667575) (lf 123158993854540))) (node (node (node (lf 11208351879) (lf 9150485866255372320796) (lf 11208351879) (lf 11208351879)) (node (lf 499725) (lf 7248535632) (lf 499725) (lf 499725)) (node (lf 1089990970954113170) (lf 1098981670956761148) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 17249050873)) (node (node (lf 11745239183) (lf 1008908583192444980) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 74772696924168) (lf 31339772796967) (lf 31339772796967)) (lf 778319) (lf 3350935)) (node (node (lf 14429905047) (lf 1135030265761988694) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 801722103438393364) (lf 4094074909) (lf 4094074909)) (lf 16175194319) (lf 3539325)) (node (node (lf 221199) (lf 1004411579963850794) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 9002839863767970807850) (lf 129206509478091) (lf 129206509478091)) (lf 13872496543863466033208) (lf 123154966315024))) (node (node (node (lf 79791760605869320014209028) (lf 123157382332456) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1433745) (lf 120953527591004) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951430) (lf 1098989367538090058) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211529)) (node (node (lf 9731956873) (lf 1008918478931460150) (lf 9731956873) (lf 9731956873)) (node (lf 1107986125593821334) (lf 6567806579146423091212) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892515) (lf 3342673)) (node (node (lf 101715631349897) (lf 74773166686216) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548473) (lf 81369766690836) (lf 1548473) (lf 1548473)) (lf 1990771) (lf 837759151358033948)) (node (node (lf 2214830097) (lf 122607492759602) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162635) (lf 990885383758381098) (lf 59928820162635) (lf 59928820162635)) (lf 16980598971) (lf 1008919575892967440)))) (node (node (node (node (lf 1204357) (lf 6715425574329711493144) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1098981670956818492) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998050958) (lf 9003001997752602951730) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1153060609606975708)) (node (node (lf 13624270987) (lf 1080976068271767592) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 9002677715489687502856) (lf 64325255864371) (lf 64325255864371)) (lf 9224371956933029675162) (lf 3490077)) (node (node (lf 29139004497941) (lf 8855365006862502707272) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614280857) (lf 7453331359479384997900) (lf 136901614280857) (lf 136901614280857)) (lf 16711999689) (lf 3162467)) (node (node (lf 51129237020685) (lf 1098955282677751820) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 9002839861568947552294) (lf 127007486189767) (lf 127007486189767)) (lf 16712114419) (lf 981883685752750132))) (node (node (node (lf 1122437) (lf 1117015863091724312) (lf 1122437) (lf 1122437)) (node (lf 129204361715851) (lf 111057050468426) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512453668972421186) (lf 891816085681651772) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105583)) (node (node (lf 112710479093893) (lf 1008905284254859310) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915996995733) (lf 828737103596027912) (lf 103915996995733) (lf 103915996995733)) (lf 16980386013) (lf 3457325)) (node (node (lf 6641530511650192507012) (lf 1117015866581385292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001260044443) (lf 1098955282677694476) (lf 138001260044443) (lf 138001260044443)) (lf 1126030764498567338) (lf 3375481)) (node (node (lf 121508719730837) (lf 765703202493775910) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646791) (lf 1098969576329019430) (lf 1646791) (lf 1646791)) (lf 16712130743) (lf 123159933378650))) (node (node (node (lf 13356032135) (lf 1008923974744850460) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 115455096979538) (lf 1433647) (lf 1433647)) (node (lf 2007251) (lf 909835982286176326) (lf 2007251) (lf 2007251)) (lf 17249018097)) (node (node (lf 11745222791) (lf 8855355988668131672116) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 945830695786921992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827023) (lf 3227975)) (node (node (lf 31337759285257) (lf 1135030266030424154) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 828743701202665492) (lf 12685107381) (lf 12685107381)) (lf 16040911055) (lf 3539327)) (node (node (lf 1319067) (lf 1004423674591936554) (lf 1319067) (lf 1319067)) (node (lf 129206375243915) (lf 846770195682263082) (lf 129206375243915) (lf 129206375243915)) (lf 16712130745) (lf 6715425569931664982032))) (node (node (node (lf 84122371432581) (lf 918834384642424872) (lf 84122371432581) (lf 84122371432581)) (node (lf 16107552912) (lf 134148204101727) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 990902975944425546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440913)) (node (node (lf 10805715081) (lf 1080987068085960758) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 7453250294686092181516) (lf 66524279136309) (lf 66524279136309)) (lf 7852630117) (lf 3277139)) (node (node (lf 828750302635278472) (lf 74773166751752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515681) (lf 81371108933652) (lf 1515681) (lf 1515681)) (lf 16577896691) (lf 1134996726765027356)) (node (node (lf 1319069) (lf 1004411580903374904) (lf 1319069) (lf 1319069)) (node (lf 59929625501773) (lf 828760193877082162) (lf 59929625501773) (lf 59929625501773)) (lf 16846250171) (lf 1117015862554853392)))) (node (node (node (node (lf 1335431) (lf 1008906382290108440) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 122608834707526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523155985) (lf 846777892263657528) (lf 44535523155985) (lf 44535523155985)) (lf 1139548161054572732)) (node (node (lf 7453250302387237781643) (lf 123159127375912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171315) (lf 747672310840082440) (lf 7852171315) (lf 7852171315)) (lf 68725718605901) (lf 3473695)) (node (node (lf 10268876947) (lf 1080987069293920328) (lf 10268876947) (lf 10268876947)) (node (lf 94902964506261946789871642) (lf 846753703007846412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16108011720) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1004406080929234964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 846767996659007526) (lf 127008023109831) (lf 127008023109831)) (lf 16980582645) (lf 981884785264377910))) (node (node (node (lf 1105927) (lf 918820090991149084) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 1098989367538212938) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 945859281344397372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2056415)) (node (node (lf 918820095555379338) (lf 1008918478394589230) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702591025301) (lf 9002839845076273135624) (lf 134702591025301) (lf 134702591025301)) (lf 139103322218653) (lf 3162419)) (node (node (lf 10268893331) (lf 1008926177123582030) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486385306) (lf 6936723450620822208532) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 8389501005) (lf 3506553)) (node (node (lf 8117414157133615939732) (lf 1004418176765280294) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 801734198066298922) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 1135039058432458864))) (node (node (node (lf 40133852274697) (lf 1117015863360159772) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 115455969452114) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810581) (lf 945864779305205830) (lf 1810581) (lf 1810581)) (lf 2105585)) (node (node (lf 1187857) (lf 9298122882434240004148) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1098953083654602760) (lf 101717107859607) (lf 101717107859607)) (lf 1153045214564941984) (lf 3195211)) (node (node (lf 84628054252200188107210772) (lf 666607518017028104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 7453331363877431509012) (lf 139100906021021) (lf 139100906021021)) (lf 1974385) (lf 123156242235408)) (node (node (lf 1269911) (lf 1004406082942500914) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 909820589123387434) (lf 129207314768011) (lf 129207314768011)) (lf 1153058410315284664) (lf 1008905282241593360))) (node (node (node (lf 900799099506311300) (lf 1080963973643681832) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920815357093109778) (lf 6789032397843495747592) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 66526426767385) (lf 1098993765584617552) (lf 66526426767385) (lf 66526426767385)) (lf 3178773)) (node (node (lf 5570207763) (lf 9298059835337991585850) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 765688909715030028) (lf 31339638497305) (lf 31339638497305)) (lf 6912794663) (lf 3539287)) (node (node (lf 6107144219) (lf 1098953083654496264) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 6789167522324991524902) (lf 614467) (lf 614467)) (lf 16577880275) (lf 109962102112296)) (node (node (lf 15100813465) (lf 1004423675531460664) (lf 15100813465) (lf 15100813465)) (node (lf 14832738507) (lf 846774592386596914) (lf 14832738507) (lf 14832738507)) (lf 68727329366109) (lf 1008892088638734360)))) (node (node (node (node (lf 729663413244969092) (lf 1008916277894905880) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3825541159) (lf 122608834773062) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418185) (lf 101160975990840) (lf 62127843418185) (lf 62127843418185)) (lf 1056863)) (node (node (lf 5167521805) (lf 981902372551442472) (lf 5167521805) (lf 5167521805)) (node (lf 7852204085) (lf 7305676339897124077576) (lf 7852204085) (lf 7852204085)) (lf 1567320846287716428) (lf 3227941)) (node (node (lf 99516339658901) (lf 8043708269816829296716) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399648923) (lf 909804095912099852) (lf 103916399648923) (lf 103916399648923)) (lf 7315742795) (lf 3457393)) (node (node (lf 86322065875085) (lf 945837291984273428) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177416278150) (lf 909818391442309158) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1135043461982863540) (lf 123157785894970))) (node (node (node (lf 9597689991) (lf 1008905283046899740) (lf 9597689991) (lf 9597689991)) (node (lf 352269) (lf 6376063056) (lf 352269) (lf 352269)) (node (lf 16309248211) (lf 1098981670956695612) (lf 16309248211) (lf 16309248211)) (lf 1153058960071049438)) (node (node (lf 5301739535) (lf 7896026217641687826484) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 8117414143935113560072) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9298167940976811278492) (lf 3473719)) (node (node (lf 12282159251) (lf 1008926177660452950) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 765693306419363860) (lf 33539064504349) (lf 33539064504349)) (lf 7584210991) (lf 3375485)) (node (node (lf 270363) (lf 1098969576328912934) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 7305739408983605051434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66528305946681) (lf 6641530507245635469328))) (node (node (node (lf 79791760533807327459983364) (lf 819754091852234792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745419407) (lf 122610311200856) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 1098987168514900038) (lf 48934106587207) (lf 48934106587207)) (lf 3219847)) (node (node (lf 10035389081661512728588) (lf 1135030263480287284) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 828762948696850582) (lf 6789149493632830849036) (lf 828762948696850582) (lf 828762948696850582)) (lf 942187) (lf 3178833)) (node (node (lf 101715094462601) (lf 1004403881100640264) (lf 101715094462601) (lf 101715094462601)) (node (lf 1135011022429913244) (lf 8117414150532183326740) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1657395039200723024) (lf 819744752580083736)) (node (node (lf 1826967) (lf 1004418177570586674) (lf 1826967) (lf 1826967)) (node (lf 1053962173263995018) (lf 1098971775352045610) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 8255135803) (lf 7600959357463881646096))) (node (node (node (lf 1138699) (lf 927843783054671912) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 630578721870413832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 120953527566416) (lf 51133398278219) (lf 51133398278219)) (lf 3326229)) (node (node (lf 12013707411) (lf 9150548933142830039098) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 6936804511016068513804) (lf 12416639157) (lf 12416639157)) (lf 1892519) (lf 3277145)) (node (node (lf 12550643867) (lf 1004411577950584844) (lf 12550643867) (lf 12550643867)) (node (lf 1679493) (lf 765703203366191142) (lf 1679493) (lf 1679493)) (lf 16309182643) (lf 15033720872)) (node (node (lf 1368227) (lf 1004411581171810364) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 9002902918560800620594) (lf 1695823) (lf 1695823)) (lf 114852675792889672658419772) (lf 900803493189976088))))))
set_option maxRecDepth 524288 in
private def p22714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca63218d1e8e4313bc66e40db83ce036a26ac4c909a91c7e2658d5a8e1b178c678470b83fe354a381c3651a7103a601580e88d930804654425586ca09521e1c37707850e161ba838487170dd41c542cf86c60b3a12bc36504ad09461b28250877f0ddc1df42cb86c60b2a129c36504a510ce1bc8432870f0dd41c3438986ea0e22217c379085d10de1bc843688630de42184403898e100a331c6c90cc51b0636486c08d5b1b2435646898d921a2233ac6c90ce91a3e386868e8dbb1c3436e46c78e1a1c0a339c70d0ce5002636380088d4b1b1c352466b8d8e19aa380c70b0e011bc638586f08e2f1c8438f46b38e421aca357c7210d5d1aae39086aa8deb1ccc37a47118e861d02362c7430d891a5e3a586968d871d2c36146bb8e961aea387c7170e511c2638b87088dff1c5c37f47078e5a1c1a371c72d0dc51b6639686d88df71cf437d46e18e7a1b8234ac73b0d290d8639d83608dd31cec37446298e9e18a234cc74d0c511a5e3a4862889c31c4427046958e1e13820e6c6970399198e34c81cc8cb71a540e640098cc600221b0c65b00110c5e1b0831686330d8418c431b86c20c6a240c4c30901118626284609923107c64843bd86ee0ef21e0c37707810eee1bb83ba886b0de421a4d65840235926afc4cb1abd32c62658cb089b3132426c4d498c6a35226a3c1ff1a8d34b62668d2c9a9b08046a646d586161b52687c57f1a1d33161018cc499eb0d8467a4ce986ea33a267dc4cb19f508ce1008232846f080411b4235840208d2245c4cb091532561018c94881b133c206440b899e102a208c4cf082108760ff821c843307fc10c4239840208e213fc20304fd0a0e1018282842f07fc10b446f899a11ba236c4cd08d911ae266846a850f080c143428184060a02142c203050908ee100823a88cf13342334469899a11a264bc547192d124e2658492891f132c247448d89961232248c4cb0921134e26484d289a3132426844d78992135a69ac2011a6933062668cc0837b080c0de4cad83fe32b2342c7330d0935b609081689ad714cc55a46938d2607326b4c5151acf13942cf46bd8e661af26b2c25b011a08da6b1c67d0e55358602380cb0435357e0c28cb09abb013c28483a28197033c065801e89ab12bc26a4d5b830a030c0f146918d921a426acc5e70665151627f85188a8715142a184ec9aaf04ec16f4d5589fe14526a9c259046920663fc83431031354631686330c1d353e26685b5072611b26a6c52d09d9352e018807c9a9318bc30a4d47808608726a2c5070a0618fa6a1c5e7066933c63248cf09a8319341b94d3f83e605ba69ec2e50276050c03c4d3b83fe13fc10c46d583ea0d6c1b946b18daa1ac269cc0bd04ad34de0bf81b89a6b14b404a82389a6715442a684ec89b3195426c4d3188ee244248cc47508e62462697ca9b167205445e14d2d827a11aa695c1cf03ae05a2694c1cf03ae05ba33ec70b0cf9349e2b285630c7d19fe363867e9a4b138c27285f29933142464c4d238c9a1852690c7410e861c6a68fc53f0a66157268ec0bb0c8e18fa68dc6591a2534662e785d50c7d345e0a881108d6f1cec35b4d158a6614d44984d13899207f426c4d1183e605c606480f082db05b40e881709a1f042422342cd86c60b32686c08b07b5342e0c0817d07b534262668c9f003e05ec0f14d078e961ac2345c7430d1517860fa813d02dd02ee2f185e109d902de05b800d0175086e0ff821a9a0b022c1ee4c9983fe3262681c5970a2934062e9851489571794255861499ff14fc1058256881f133c069840e99fb022c1ef4cfb8bd210fc2474cf98062186400f4cf7827607d4182816e99eb177c0bc831899e717bc678c5430c7d33be26484b109a933b626585f10c7d33ae01a8380837b15fc0848282837706ec0e781bc99d313dc01e838a99cf0184672c69d0ccf1cf43334ce38bce18fa670c1b10171337e324860e99bb17dc2c54cdb84962c1a66cc0ff003d335e01580eb016933560c5811299a707ac0b54cd18492309a667c0b1033e06940f147138e5a1c4a666c55704dd03a60d380e90161332e1208bc2999317e42c54cc783ea05aa0b0c5b9028e0b8a0adc16102b6078a662c57d0be20a12661c0f7022533062dc814708d532fe0898cbd8d4219ee38b867a997717342e8863e997300cc1c04cb78266168c0ac8cb58b921a1e343870d0e6d32ce35d874b0e5d32c62f2848e80fb0224058407b80fa002c03d4caf89921362656c4ff05ae012c10e4cab8a5a02541ee4ca98112096411b4ca7825e006430c80ed0161186607e80fb03c5103e2a9840e8c2f185c3158618994b013400f429b84060ac414d4ca38ad609d2377c4cf081d1b563a587188d971cec36a465d8cba1b2a366c65f0dad198633086ee8cbf197c3664ca18db21cb437646a78e761a9a338c7210ce1327e0a08145003d32760a1813f003d326e09c8137003d3266027821c992f132c1e2840e8397072c0e385dd0636180c361874b0e7d325615580ff0505036e04d80da853703fc2ba8282852707440eb81b8851f05f40c083de85170a3c1458bed0526308a145c29b05163012147cbf518260a3c61f4c9383a607640dc4beb99262fac14f828d17f9324e14c8c9297d72fac649c2a305222fca5f5cbeb052e3062648c4191241323e21084130fcd323620f84151219) (q (ReplayFast.packedGroup 6 0x147471c4e89805603ac03b4e8786f623324adc4cd099e258c6ae895a93ff0d9c4ff4e8586f602e2741c4cd099e27bc6ae89b09d03022411b4de38072378a71fce3f102539fe1b389949cfb268468789929cf729c453685fd142139e609580b69cef00640974e7581fe04ba72fc4011cbd39ce22489a092cb25941ce8a129ce310045264e6f8992132c4a64e6d899a133c4dc8d5d143d39ae01681651cd3010c03c49c1899a133c4e08d5d144d399e07f82849ccb25cc1ce8a209cc711fc71442b18aea03fc15882849cc3132426689109cbf00f427b83888e770bf439d4e5d8a3e0fac23f83ba873b1334267804507620e7272dc4e9088d396626584cf07f2343272bc4cb099e395604a852d07c1394e2ba82849ca3004c0584e4f899a132c6874e4d8b3a184a725c359036d39263fb882b093620c2723c4c91025095606082549c8b18dc3188e438b3a183a67ac4c9099e13346f589108d33132426687e9099213342678935082e24922efc5df0d3233d2720c471114124662de84c9099a246271fc47511a938f62f88187066d338e3248ce29adf073c6b7468b8ca21a2a704ce090fdd38ee0fd8cae9c730c5411c46298b4a18a271bc259043538d611f8aa29c6713f41cf46f189d208e235cc6f10d7138c62f2848a9c5f0a94664818d0e5619f46614e2d85a20872715c5e70c2138a607c856d0869389e0a880629ac7062c05c41138b12358c0894e25801e006405a4e23802602d2710c00f003202ca70fc00f003202e2664c56919911b3600c8286877f1b341df4e1d81ee044270dc1ab017137660998dd90d0f1a1c0ab4e198076018a70bc029029e08946f14e1589d2167a709c03b029e018a708c4dd1249383e005838089bb24bc23a882087170e2c26e84329c1b10cc705c6610da1382623a87e89c0f323c48684170fc5381600980b29c0705540314e01808a0e826ffc1090afe0a1a6fec3b51bf700bc1c041cd8d6607326fcc1111ac616226fbc089046532f60148111197a081a6fac45b0bad37ce2b680f9086537c638785889bdf0c3c092816a88c311d42304ded922e243420e87e29bd71fa420d89348af315f42bc45c18caa1a2a2d1c5a308e217026f4c1d70925100e060840289c319842704de7827a05a26f2c023044a13cc14f8de380c633966728206994b078c0818ca49bc3061c2f8848e9bbf191c2cb85d699e3030c062801e896312c43288cf09bbb01bc034801e8967192c25941fd83fa134a6edc5b705cd32be3288cae826b169c09a82ce86370d34115831a88c304cc2d184608d331b1434c4d31901a14cc4044cf98112080467c4d15956a05445a849459a2a254c29b892c905f2464417881f08e2209a48cc9191a6225126ecc5a30b89041e0bd81b28207041c08181e29baf10e4233435582fe0d540d94dd58fde105c49d4dd382fe078a6cec0d10a8e36726e8c17f066d364602b8d909b9312ec6be8dc9003d2ce614a8b389b5f08dc2a58dae9b83154c06984109b7b04d46e047479b7a061c3a38336822f045c091801e9b9f00ac0584dcd887211aa6e5c52b0471180e2ed860290af215c24e892e827f04fc16f4dc982f604640da4cf584e633d26e3c0ff04fd37160a3846c9b8704f42364629859a1b0431441cb8456072a6dfcdbf1ac310e4319848e8e9712ec0eb8139026e35846be874a9b83169c1664dbf8872123423583cd193d36f61e681850921196e1e28db882b3196c0ac46838d0606526ddc18303c536e6315862f1b6f1244342c1d90ddd066634881988cb71a1432d4db5806202c26d9c1d9092136c621c8cc080d706ec64981b901e200b40358d92972b32a40394abf957e08845ca4daf8a5a1bba6d6c64b09a136ae32a84d09b53196469c4da7958208845cb48dd9a3623726d2c13b02d5368e22d86169b4307ec6c24747846e08cc29687469b3f07ec2694d9d872210426cdc2411791366632486149b2f2ca41238c3a9b2b08f461e44b38966135a6a3c1fd1a8d33be0f8865519dd34260548d089b2705ec0be801e9b2304c40ac4d8f830206e26c6c1eb024234ac0d94d8b82f604640db4d898c5a18cc30a45418b6218fa201c541080515e62bc863e84ab150412a4d87891e18cc2354d858c9613526c1c63904c90c6e0ba85dd0635360608e8115003d35fe64b83c501a203342468441003d12de32584b69afb02bc09481b495eb00c40594747830e1242348c6910e8d2bc61258af08ce32bd41258be481bf066433880de9af7074c0ee81689af304ec1724d7789fe35d6021821a9ae713fc10d4d138caa344a25ac4b51ae307c42694d6f83b203c26b6c49509a51d160f884b109a51b1e36387449a2301c46884d6183d604840da4d5b878a103a0e3c5dd0e5214fc11587191a0e1b0c0e382548397177430181cb0e7e341c12a4d5383f6351e25684d68ac30e34206455b8ac218742ad4d3983f632ba25bc4b719e1347e207826e9a2f022c05c468b83f6135a341c68b0d0533c60f884d6838f071c18d4cdd995201da33ac54104ad157e27f8d4681c3038433a855e8ce319c434644818bb61202667c7110d3132de0ee816e995300fc02081e28ceb19d43924ca78a8e10423a7c01300e51d360f58d6c8e97029c00f4749871a11b23a1c1090afe0a123a0c031194d1cf60188cce8e7711d465b473383fe3582396c0211a2d) (ReplayFast.packedGroup 6 0x9927c7c077007e01142084f8d874201243774f8b808a01da7c4c1e7069a026c0cc4f8788da38227c2c35906163ab27c1c4bd0c2d3e0628680ba9dc7051c6e28cc11b223b8a257c4af03f91b762ce86168d6b142c05d440384aa100c36e86b4995f07dc6574f7f89fa0ecc28b4f7d9152126c41d471f99361c7a152c4ef054938be0128e2e9e1f16c47874ccf8b62333a26ac1f709a93c062f48f009ddb16e47764d918a1236427b8ce41110d2c0e1f983e716053d2e5758f4a95e32bc47b8823f16553dee20a87aa95d70924125824115d515fe2bf8cc09923229c4508475100d24ee23a893a88273244209892c9273107c45244139922104c49c4f798c6a18e42378f7783ae123a41bc837068621f27bac8a51d1f3a3c4464f5f9ebe221a7b7c6711edd3dce0f981689ee32bc45ee4b939726088455e4af184822bc25c6c24715ed2a665c68225043e2a625c6cab504422e325e2cb09047e2f1253ac24b14e92e9e5d3822115953dbe5f2823f16592c861f983e716413db610582529ed707e41ad8d40971f08941108b8e8a07140c10d4f698a06098410d4f67971a09045bb4f658ad6162a7b1c5690b153d761108f5c9e3f04940b44b89956208845c446b38d66240a5d1c7a7083e1ec2563cac704422e8a720ce41114d2e1e31a862f1e3d2a5654a8b869e3f0d6c78f4a95844a2a525c3cb8704422aba7b0c54b19fa3d0254ac21f15293d7e4038477114d29d61208a749c6b38d453f4671848219c27aec0391eb713c4673c02319ce081a7accc9b02dd3d5e11e8c449eab13c41034f5384822a6a5ccc03b00722e627a8c5270aa93d3e58483e918393d361258b149e972c5c11f8bce991b004400d80b88d67323448b4253859e1acc1294ec78b32175a055c0a50156327218cc1d103ba03c204bc1d703ba025c64d41c59d8e071418c4f49894e183a108c03d04211afe09581ba8d671acc35f4f39882e24e25b6c2a116d93c9613c8f2506693c0e20d893a9ddf18e47818eae9c0b002c7024c1f958e3ce460f4edf903e1064412463d8c7a18e417381e31dbe18f40808eee90af215c4aa4f47852230127a2cbf5052e30fa4a8c951105a11d44a14f438a020e8a7a0c0c908193cfe06280509e7b10f42354f3b9a1e117279cc14f16cd3cde6e2882e9e6b03140a18050862f1b0c18b4f33893a126c49444438c6a18e42c08443003d3cc6043808503c53cbe01980b09e5b149c11b4f2b84e636f2794c09103c53c9e14f8c889e4b075c1714f238016004c05c457f828e15fc1734f15894a122a58dc38316351a1e08781e50c82161478a45c98d0e1722790c5330a6a2342780c4a91e013c7e2ce86109e3b18e40a38d3303fe080c1734f1b841604d278cc4f90a2d3c5e27284e90aa93c5609885a50b893c4e2538cfa9e230b8c170814304353c3e21d846a9e1b00c40974f0b83fe080c1704f098a4e3a02783c4f90a293c1627c85129e070e346674eaf8a9e3aba780c43f18ad3bfe2c785d6828b11ac2338145073d15fe101857f09d9068e0d180b88c3704ec1848d3e8b97327c23645c78b96186c2e34ccf8876119a349c43b19811a460fb84d88c03023411b41978bb605dc3008691032d0c6e18d81750d251b1666786028d271b14349419b8142066a2e2c6870b893bf618e82348bbf130c2ef48b7916e105c45c4efb8032005406a4629826218a277cc14705cd177e1b185de9def07a43e34ef5821e055a779c04508193bc61a9835b05093ace0f68eb299cb075c1734683821e079434181568337043c0cd405d99ca0172777c10503c53bb60a382e49dd70a7c1468c0486af0d5c30a41bf820a3b7a0ccc1770332180a0cec31d057d066e0cd81bf03393ba62258cc09dcf012c10e4ee58a360c4403d4ed9810e3b62771c74305cd3b8621e801e920f14cc29a89069b23013c10d48938a6614d44494cb58b4a32d46c84edf863e0a1276ec00d002601e2728c00b1ca13b6e18e8dba9db306840584ed180623b4276bc0ff05053b560d880b69da718640974ed1835604bc00c80b09d9f040c2234ecd8766011471948ab811202d2447c88f0a6e22aa651c0f5194537660098236999311d46ec42a5854a3322717c4ef1c5d385e14e8e169b2307a46c847478be21d1a3a5c1d10e95071e1a281c69d6f041475b4ecb81d6373a6bec4bb1af933fe1b28cfe994f032465346d58c9a1b5268bc03307f2345a035c1ed00d537162dc8dc49d9313e427d863e9c6f13fc71b4ec78b4a0b326f6cec91225316e7638dec98af06042474c4f98b6315c23f8c4e9d931fac20d89369d8f3b1c20d842512713b1e3f384190fd93b1602481e2991f323c3f2841b12413b0e76187ed083e1f92761c425084224b2760c8e90836238a75fc2a105222d1a75ec1ed018a078a75dc30304313ae615582a9036d3ade0ed8eb58af20a12759c4cf0192078a758c7070dd93abe2a584ec9bbb14cc321855c9b77022411c471f83e61c7c6ee84cb1b753ab60f783729d57262c1258a689d5326141258a589d4f11fc49f4ea588be3982751c45f1be53a8615682829d3f054440f4e9d8aea167a65fc029197e081a74dc1ab1a953a6612c82329d2f117c4884e958032003c0584e93831e2112748c37b016928161b38a049d1f105444b4e138042384a746c1ab1b693a2e4e38241144538e635b869504ee))) (q (ReplayFast.packedGroup 6 0x33ac01a83c9193d11b626184c51a3624fc2638937087616b4233839708d6077437784638a8e145a1decd1b098610ec262893f0b5a11ac3d784c7126e000c52789a308521bb436c84c7098633ac1bf83e3193e01fc1e483bd145d070e23b81c28877346c26384c3098a24fc49b87e1122611b41cc843b019203343f584211252130c3d784c5127e0dfc770443b9216130c262893f08da118c2638937072e1f8448987af09821bbc21d8929083e252c48f84ed0a52349a21dc4c7098624dc48586ef098a24fc23683970f5e0f1c21d84ec923f130c262843b127d242e26184c5127e1ebc263890b126d11b626187e112261ebc2638937098a24fc2368411121710ec757446d89861ebc2638937098a24fc0ee80c91f5e11b43f586390b62108420584ed078e24a23f0c4c30f5e131c49b84c5127e0eec21e8eef0816104404780d10e130df400f4705878e13b237ec40b081a18e4373c1dd08dd1b96205840d0c6a36ca342c48b091a18d434246e18926076420646df898a1eb42638935098624fc31a85471d5e250c21f841f091617a625289248b9317a42f684ec8393151c37741c38c4a070c0e4861f0b911b6e06484108daf00ec2148e0b070d1b4e26384c5124a24d4488841f0842250c65387e88d4b1304282466b8c72101423746618a8e3c1232fcba30f49135e27d85b109d91346068801e8787131c26180830a460f0a1ddc4c70986131449f838d126d01961dd84d100c9011602283b100f1127e01783b11f1511f604580b4885f093c13744298ad2130c262842e81e7130c262856900ca3ac42174065898617dc24f400380ca0e9400183e31bf6135a032c00307c603cc4d58dfd12ee11f44c78065085111f66fe8977098e131465c8a63075e0544512842b88f600ec37c865d070d10a652d8a63070b13140a8847b08621ba437c406580060fc42248a6a8007000c4bb842913f610ac07989ab098e13141da8a6302a611ec37c86fd0cba1b8c2138557124e0e145124003885227ec21580f31356131c0108003084e155c14e82250cc21b4c03286670d3a11f2032ce13144a0ebc32f4003885227ec11286e70cd61b7c365842913f603cc4d5814f004210ac26384c31c2601940318a2501b2000c1d7898f077a32e41fc8a368cc31a94010829d044a11f67aa8a6e886f021404586ee8777131c261851f077510a607989ab085225dc010842b098e10dc36986d10d9e19ac37f86e308fa109c2ab851b1aaa0ebc4df8a63144a05441108e18886f10a44bb842b098e131421b842912ee10ac07989ab098e131432f8557084e1b9437f847d0a8a14644df84fd19d2289223ec4c50b7a298c0a8847c8cbf0e1428b84fd144910a621584c5005e10a436f86e50cba1bfc7de83b51f7e01e2214c02f0856131c26284270852155c06b83b500f6145c28d8f191efe057c6578faf1f1e24d22e0c6ff08f50e1626384c5070a13d428b442b8856135e7dd8976885710ac53144a1994210c2215c4a1131e0e940178a6f098e130c1d38a251bfa249c1fc8a370a3e0eec36b86e10855128607989ab09421b9453183a5005e131c1d38fc71449128626186610e1210c452d844914d6063c25044318986131407b843089a31b2c38240f394de298c2688a371f82135c0794437875e3f12079c4c70986147c1dd86db0cc210dc38286f9006a131422b845108f629ac52d814b0942127c7318431031617f44f480f3141e0abc09744d794c600d41d28fbb074e25dc51284511c0110de26384c3098a1b2c37483bb077a137c003843708a2296a268c4571f82130c2288a630cbe378426b85570b820dec2688913074e3eec512892712ed134626384c3098a1344269862d0c5e19440e881d30a2611ac27e84111265170626384c3098a24a448f892319d6134c1c681d108d1135e228865f1bc23f0426184d7125236ac49544d788a2197c6f08a6306f60fe44c784d70b82242c4bb45c189863eec06c8913122a17043f0490b88a200d470044d7898e130c51283a71226242c26b89149c0313f470080450a3201e42d68d2c8cbf29bc32f83f90496263a7e3c927085710ac06b8f8a924f155c7bf465f806a0e042288a5b1f82130c262865f0dd610bc2b389268cbf0e9426384c50cbe37f41d789771f8b28947e1c03b070d249e52d8a6f14d6130c26284311c523f0c07989e9055e0a1c5078617198217f44934fc389861314218842f1c5203cc2b3828513d13f0622b8a6b07de29ba7dfc14b08f6298a7dec4c7098a00dc022838714493eee1d68a6284eb15b413a4fb980d234fa1e0c51f07813ede20e88d29c0f381c4814cb58b5e18fa39dc477196914260f480550e75013e027850883ef07dc2694fb58a1613b226bc6550a8e135c0e9841095f70a5c57d4fb38f86015c3fd4fb1902201543e845098a120e7a3dcc05b00b21ee27d7c5b508d9372e1928dca9f5b138c28c48838af20a022bbc57b0aee18fa40dc4ff04391f7640d87dd00aa220a7d5c5710ade18fa7d4c1190252032a33ac0c10ce927d64fa81e29f4f16ac2d484ec9f4b194c1868f9a9f470c3c28d4fa1861235e27cfc5ad0e930e343a48f9d83ba10427cdc3591d593e6628780ba9f2f191c3074f95871a37025f7cbef052e30a2033c5ad08d90196033800100c93e4e32884d0824f049c05781ba8a0b141431f4f9183fe) (q (ReplayFast.packedGroup 6 0x163c6be88d9129e253442982fb08ee1a1a1ddc36909860e5c316862f000615cc262893f077a0e3448984e9125210843f580c90dde0f7c006838086d3000c2b983970c5e18ac1dd83c508de37842478c57039e075c26980030b2616542ba862d098a3c3c4a38925109e235447e849d0696278c503827311d60da417143bb88160eec37743bd8dce10421cbc46f090a346c00184c3098210243d7843b077a0e341cb84051f5613b42948cbb1f590ef62428003089e0ef221dcd1b098610243d78485000610ec37e840b0ae63aba21dcd1b081210ec242800309820e3421f858f0ade198431f443f9a36102426187af1d5e102468d84c3090a0e341cb843b0f5e130431f85ad1f5a13b221dc485000618cc31a86ef03ba113c2354409890a102421c86848813121468d83c5087607642048d61087d10ee1e283d1090a000c1c384630c6a15c4208838d0875118e2428463071a104421c8f7888c7130400184850cd60e1c231466b8ae6123c0eb866b1f55121668d80030986131449f87ad08de12144a385930bca3abc6db83d109da1b5c35284108daf131468d8003090a251c261893f08de17940ec844f091d12162378d1b098a130c49f80030dbe346c262846f098624fc00186d71a36131423784850dca250c36987ad098624fc00184c107a210147d584ec8dcb13144a1892508461fa40648531098624fc00184110c6a299c227849d18ae213a369c4c3098a24fc2a786d3078a249420f842312221fa41c786da8da7130c262893f0dae000a242c46f1a3613143d684c3127e000c242884f1e02060424886e502561bac0da86d30a1a32e2375c5470986131449f81d303da104464b87e9071e249421089108dcb1eb47808181092217d4285859e8dc30c1c75644918b9213b41e884908da735f46bf4485800617d42378d1b03160d3424286e10da60d7a370c4c5098624fc0018a07093a249436fc3c50daf113c34246d38316131415a86d3124a09b424e80a1016e2622369c4c511fa130c49f8d5b192e0f1445d80cd0dca08ac1198d91135e228410f89c2890b13140018d1b098624fc237844f1bc111be22a800288db061c2f88334888b0c440fa83728887240c3f18423122d10fe06481dd098218fc2218397071a10fc2e4444388de1214205443f8f4e1e94210875687a71f1c21188a4870f153c1cb8410838718bc316874880931394273839708d9000e68d84450092070c2628003070e0e341c887ad088210fc1be801f1d5e0f4c06686ee870f131421c87ad088210fc1be84491d5e1b9420883d309a1000e02483a50006131c26283b5075e0e1c4b78a4f0dae28721c3c4c5088a012400183b5075e0ef41bd8925074a131c22186eb085225ac50c803b070e1b4437f847b02a2267c22b8a5307de295a221c4c5088a01240e18003075e0ef41bd8925074a1bec23c847b0b7a110c2a784fb0a1a10444a181dd0192108c7c34443898a1eb41d785c90dc216f41be84c50f5a0ebc1e883d309da110c6ce8514888713143d6801f030633ec7898457128e161446a827d08863e740854445898e1eac26289350092070c1be83af073d0f5e0c1801e873f10e46678dd708d218cc2da81d7193e13b41eb84928093070c26384c5009224d43d5890d073e11142d88dfb094a10e42f4c5b5080f172420384ed0796122a2d8c5b1074e0eb44b045b1943a0ea44b74445898e01241cf84c5126a375c0e14407888a16c21cfc4c70092131449a84fd080e0e7c2d8c5b102890e7e26380490f56131449a81c3073e1724276800b080e0e041e58f14880f10e40e140498386101c21c804888db3abc205841107a207747d784ec88cb151c78c4049838617a41e28407009211243724049838617a41e284c5122213f41d0804908d9101e0e1840708ca0f142f4c6d309fa383c1d04465898a101c48881c308ca124c0ec846d8dbe1bba232c1c30d0a131420389110c6a1bbc06487e9084217a2203c1c3077a101c31c8635080a37a42354407877a0e5c0e1846d03ba1bbc1e28465080e1722232c3bd08da11941cb84c10c7e194c32b851288db0ef41cb81c308d618cc2d883bb0dde118e1e883c5087713b4203c01107010eee0ec84070925070e0e18d1b098610ec262893f098e24dc1de83bb072e118a0e1cd1b098610ec262893f098e24dc1de83bb072e070c236846b0b5a1462236c4c30f5e131449f84c7126e0e5c05d83bb0982119468e863f0c92144a1dec46908ce077431c84108387130c68d87af098e24dc262893f0876070c1dd8eef1f3a11a20e1c0030876346c261894f098a24fc66088ed098e24dc48983bd129a161446c81c308ba11b46fd802f07ee1bf433086ef01923e2a330c4c3098e198449b446d800610ec68d84c3129e131449f8cc111da244c1de894d0b0a23640e1845d098e24dc2368929097e32e421087eb0e7707b40b8446d887611741fb846c8387130c086812510560bd40e1446d9a36130c1de894d122610ec262893f198223b426389370c3e11b423586390dde074c06481690fd620ac17a873a88db0ef468d84c3098e24dc0ee86610ddd0ef668d84c3098a24fc21d85ad08d60ef4086845d0fc20fdc23647e18986244c4948cb91bf6108418c87ea877b10ec26184c51a3624fc2d6846b12261ebc2638937077a0eb423687e108ba255c1fb8dfa8fc3) (ReplayFast.packedGroup 6 0x346c00d820100222bc4058835913ef08143c849e99a361ec24f2c2670f0d278e56f822114ed10ee10f8bc481a7034c2a9843a939f312c14b8bf8823f080c08f83590575270e1248aa28f0f346c3c349bf84da14522f8c1870be107ee0fd8d6c93771534132411d83e604746c08cf1014603c24d7c2ff1f3522ee319862d069e22ec19a49ab86a238f24d3cd6f0152364a4d1c335066214ac740499f9236211424d8912931f00bc03b498b8bd617bc7da45f1840608042f883389313332c61349779ea62ad24b9c6350c2525be1a88eac8fc307bc0bf87e083370d1c0cd496b94ea38d24b0c3511205255e1b38b62929b0d9c7a5494b85ee0bf446e494181623d2a49bc2eb1e3524ce2d785d692572c0411f8bbe924f2bf4491c24b182109ae1358076923f076c31f490b81d6373c39e8cd285c316bc170490382fe0cc2476c2a305422dc2313c6330c56175a312c6471d8d084627b821083970d140e540e18c4e189205fc645017e107429e80e09177073c1b948b783de0d746a045098c8a1422415cafb1665192e09e846881bb1c8c33980dc89ab192c26a482383ae07440db47eb8fd631241208bcc8fd708f41248be68fc7151c20547e1866e0cc43158eb91f351ebe5ab8b5f08fe2d6a3a1ce530e86041465847ad860e16bc17182e103be050c7b4863e8f4b07bc7254749861236920cec19d05851c965b082a718991c7e464847710251c5e1828d568e0b01bc38f46ff9c7a228a2bfc3930b7215fa37ecb71052e2d1a37dc29f0532311a375c1ad1ae11b9e0848cc08dcb16b479e43d5819a0f52370c14108d51b7e2d685b906251b5e3268e2a8da708dc11986d18a560cd2361c1ab1e191b061c9869309d91a9620b88968d0f032406183dc8d0b22dc3e643d587aa1bba331c4ff0cc519ae69085588cc704ec77346618b723be232fc38d0db5196e01c82231c05120e294848307bd196604a852d046d17062e086d08013002437984328c4f0a5c15182a716851896312829505422ff2312cb6305222d2230fc5af1f41066624d8198888b194c22245e988aa06da2eec4e50a31150626685408b6315e414344418ad203dc6fc418383061104246425f84be086a0e0c31f050d038e0f681b681bb03740e080e28b270d8c09886628ae720b44108415104915be2f38d228aa3086410b84e31bb1134e3608724838b0d040e244c18ca61b82242c233011a3ca213ac4e309d20a1478840f981f209d2237c23d15ed0fb62378b2118c60fb4593446f98f62cb41f48c6a88c7138c28a444389ce145221fc4e30a2510ee1008f90886b37146c88eec884b16bc171441f89fa0ebc28c44079b2606ca202c13b0c7e35e41738301065a3ada1ebc37b105d0e6e26684cf075e01221bbc401074e117c4844315862a291452f83ad074e399218aca45062a13342678a69049213c412582411412262c4e7808906ee25cc1cd8a211aba26ec01c845b134e385c21d439b862a29a4125898b0482273c04483771cb228cc200839b08b6269a1cdc973089e295452f810d03be13340ea84cf02a2117c0b4882286ef3964519844f14aa1334267839d19ae288452f840108be0dec4844315862a101c4e743159d5629b421a82a707ae107c72b8a3306ee10142798089084a279421f86b71c7209dc27a839b062a3a644dd443f81120a9c01484f30cee1a6c1038443087e1b244dd444389e60a9c014869b040e19dc04483d709c610fc4dd82591aea25cc3968a5e887f00a41eb822112e63354765442581120a9c0148e5714660ddc20284f31c9e0c7452a823904661474271825913760e6c34a86770d36330c103818b044210921cdc4cd099e13dc51083af073510ee1b389f6886b29b420f89a7080a13cc534824b131602240d58ecb06ce25cc4fb8023053e08947aa8a5f0d4216fc6f844259d9625ca20fca09049229a2203c24114d10f5e07b80f507ad10162b5856907af27947278a54878b15a421a43bd87f200cc05941c58b0a1774320827305de07142d2872f0b85071635d86c303890eee1a98d42872f16b423343698b1e13b20e1c5510c7d012627e839a8007346c02484c7098624dc3d584c5126a070c1b483930b920e54001843908aa0df42478387830a0f5a1b4c049098e24343d584c5126a130c49b8003087211541b48c8f1bf632e418c8d6f1b0d0da621c837f080e36fc2da81d71b99070e26380490f56131449a84c3126e000c0e1890d0b62113c6fd84550bd2375a0e1c049098e1eac2628935098624dc1be839e80930e5c20281c307760e1c1b4862f00920f141de865f09da0f4437780c908133b0c22143c5872e0f141c3440586d20e5c1dd84c508de1eb41c38db907a213b436983bd12850f16252865a877b195c1cb4387872e19642618397070e0ef4262893f0c5a000c1e2882b089e34b21e2c4c305fa228a1dec3bb072e130c1de864d129d0ef61de83bb072e130c32b853312950ef61c383bd0e6a1c5c1dd83970c4e130c30f86570ab2252a1dec0030b06189430f85c2877719641cb4387872e19641cb83bb06d218bc26187af129a193c7cf894b1226107c21289290fd603241c387050ddd0eee26184c5127e19444a04369872e19641b480030ae613ac1cb862f0c5a130c262893f077a0e3448983bb08d6330469681d703a20774476882b0dde0f2464f85950b26)))) (q (q (ReplayFast.packedGroup 6 0x10ec115811f049e03ac54c826d003a0d3c1ad87a10a661e8a3aac26d0a2d1c5e3ce820303fe355c127801d01a610ec115834f0f2910ee08f81ff040210ec5bb82250f3203ac3a9443b823e0804110821f153603ac21d824b15d1047e127879d01a6007400d820100220d3c1b3811f0e2e02c43b1820b0eaa1e543b2822b0136087c574476380360044127879d023e02c400e83670ea707fc100843b0482092c56e424f8f3a034c1278203003607fc10080110f22355c3cb826f0f12082c3cd878b12c202c410287530ec6026c56e824115c91e6e069820b002e07fc1008011045608145bb879b05e601dc28888dc8f1308143c4479d803a005c008879700e61e723cbc01d0f2e03ac3cec3670f3707fc1008a9904821e6411082251ecd1e660ff82011536087c548479783fe08043c8843b0482092c574821f15b910ee100843b03fe08045bf823f15c91e4e1bd84be8f230d9c00e478f8ca61eb23c6c5e51e911e066478e068ca319446a3411f8616047a0e0c10503811dee09c8fb8877b022c1de476f8112372a1eac54b07a91db6001899a8ed7000c4b347698006290a3b3c00313951d7e00189808ebb000c5234757800628a2359c003147519860018a4a8957000c50a42c9800628fa065c24f01a6032a0cbc49b032d0aee20986b284a73d8436d417984822a820acc01d09d60ad42e9859e803b034c00b81ff0402004415d801d02b21db4164864904562de425582531412082c1028a2502f201ca255c01d09560aea164c76d02b2034c10181ff040219841158b791766082c13982c90ee119863b680d304561d5c38b820303fe19840ac82010ece1da43ad877b08ea2f2a3abc4e70ee608143b5415982b2007415d84b7040608046ac826d0f3e0cf416487908e7f3dec3d3469781921bba201c20303fe04c409987730cc21dea1dcc3b9080505663b682bb085e192400e80d3002e00440ac8751067a1d4c7c289af00e61d5410587b31439056615d801d02b212ae25b877e82b3007415d842f0c9212ac45b876d01a607fc100869702b2082c115873e82b30cf40ac81799f0a1c5c3c44159867a034c1158017040200440398159135e1d7c02a89c282b3034c05e82e906ca080c0ff83130f1e23743ae8661098605e40f480550f1a11d409981588d2f00743b68017002211143ab84c100e61a5c19e87888d2f034c115833d0d2e1d723b6c01d0406080415d8d59096e1e7a3b4c01d0f0613043b947598eb22eca00ecd1b00391a5e06981ff0402082c02a8a90885f10bc069401d803a080400d8011047a09044a0820304020aec6ac879a803b080c10082bb1ab200743cf425384021a5a00ec20103fe094c1a18b790ed20aec069826d03f2350400e820b0efd0076273801d040a1d9c3b5c7890eae145200ec20104062ecc00e80110ee61c5c17f8771025e1d6614a8b3a84a71da4101820105763564069826d0ed614fc3b789e50daa1d5c7b582ff0eb21db417487610eca082c09885a504a51dbe069826d03fe08045bc876104161d9c3b247698402006c00880b115d6281c1008b8c8d2f282454e80eb1e9519ae0018a008cab190c33544d98caa351a162c4d9097d0aee15d87810ed2034c0ff8201058a1dbc299879b0f32082c34b476f858a0aec06981ff04021e143d1820b04562de439fc24916fd0b1615d878101a607fc10082c50f0a082c52982bb0ed209b43c082c5040608044b0876f068e1e4c164c75708850b161018201066617644b085f1058a034c29f81ff0c8614cc1648a190d2f08f45bf42c981a60d9410181ff14162e5c5fd820b05921df43b0869709361cfc30142bb81a61e0429f820304020aec2f8896114aa1e5c3b2879d09360d3432185330cd50aee3c0876905761e7451085330f351eae10181ff145d1d9e0ff84e704022de410f89f717790aee3b4826d01a607fc10087670f0a1e8c11582bb1e962de450489fa85771d9c3d182030f560d0c17f82bb02561dba3b3c7690f02080c299879b0f560d341a282ff057604ac3b3479b81a607fc1008f4b172e2f3c075822b158208843ba47818ed209b406982010f021edc527820b0f3629543d0822b068a28247a589fb843e03ac4fd4a55840607fc1008333066218cc6724a4f840607fc1008a4f0f4225843b5834d14a72de41208b96949f034c0ff820104560d145bc4a4584562f3a51bc1d106e519ae3358602946707bc6c74a2f860e0b82512c201153a09045604717840607fc38b4a218f3a0d143ca4a1d83fe080411e8a909433034c3cc834d04161d92507c22b0ee928260ff820104422de23c5c2050f151ece0ff8201047a09241108b7e8ed31ecc3b44a0784023d2a3d9c0d3049e344c1374799840608041a683450eea25843b047698f661e641018201069a0d143cf89610ed127ee2738aad13ef0c1c28a47998efe006c100801113ee1ec432b894101a6080c0ff820112c21e7c1158b79041608143cc89af0f2127de069824f199927a63ad8d570ee51d5e101830d0ead27964f2833d068e1d9a4f2c78b06861d8a3d5c7ab0f160d143c947ab86920cf43d14787827a019a069c0d31a361dfa069c78704d2034a3abc59b0579034e68d89e513d2034c3ab87ab08860c344fb47ab802e07fc2738011152a01cc22285148eaf27944f489fb01a7346c3ab8d1b0f0e034c20e87aa93f7) (q (ReplayFast.packedGroup 6 0x1be452046c3892a1b0c11647b5892a13342658f3b05811be61d383a912e239a427f830f0a3119c624a86f91cf50ede26684cb099e004c00a8e5b07c1001e3da83b70ea6001c227889f143e290433883c48f6b0edc3a9889f000e174c26484cd099620bc4948165089e24ec3da8a1b08fe244a49dc495099207540ed8ea5134228f41e28e59036a3a4c4c2492983be075422d8168913f1334267804889bf064450243b7800e1d4c22784df137229441db867114610ede1cd8a1f076e11fc49484cd0996133c44a8383113d24a61f284950992132c267822112e20ff452080eb1bd9137e1cd8007089e116c2e9875303be132426681d5099620bc0b4892909be286c23f8e6f08e224fa26fc3a7147a132426684cb09bd24a61cd87b5074e28ac72b8e5915e11ed602989651cae3a2a338ce571cb219c4530475386f60f92390c99104422562389c45f19d11b2e3a98c908d6f1324265899e8d3f0a5c15189d68b23059403d4585899613342c28d0f0b22268234ac4c9099a132c5208a3d1456137e22f8ea6878b132426683c5080228c474b8a2c878b1324267890c878313244b88969041f0e9c464420d88fe228a003c4df000e0e6c513400789be08343188637092a183c1f283e309e60dec1cd8999144611442fb8a1b143e15a410785870e4e1b2c374858b142611fc1e080070789162e72b8e59138e09144bf451d89e60a5c7b244df841a09de1f284c9099a0dec13b89a908a22964530845f12220e9c524427787ca0dec3188637092a183c26484cd04ee26b4532845114ba117c48883a7149909de2fb822d899213344a383e50992093c26484cf070624f2107c4c9099a251c238891a841b083427884f314e108361068a71049224a2106c10d092a0834216845c841b08344de824906ce26ca106c3e506f60a9c3188637092a183c26f8221045a17dc10687210b1a159c2b585bd04963eb41248241041e2614727897a841f083c50189df1db62732107c4cd0996393c223895d002a3a22106c10d092a0924106845d1c9e0d9c4eb420d854e00a412087270d6e17dc07a856b1946083c106851d06c201fc13b451d89921ed213bc4cb099e1a5471c851d0a3e0f844e4422d87360a9c0148a591276288c07a856b06ea00f427b858b0b121c9c35b869506c209dc116807f1c7227422c5ca6107ca125426684cb099e16f448c85dd1f5a04442238677003219741f0858b07f9137e1538029040e1a8434f870f0e26137c2fb893b01ea15ac5308cbd123216222c5c39b14460fe451a8a49074e397a26fc3e507c6162c2c684df0ad616f449d85390aae146a49dc4cd0996279c6878a5892530d9c50847b7849229c23c2c9f512e2053c4d2478382a2054c4af477d93b6277420089d88ef319f439584f30b11044e53289e109e600a407a856b02251dce4ef845f13b11be62fb85fb14191b0e31b86311c990f9636184c907ca1be43b988cc8d8713241f286f9119a12540ed87710d851be61f286f88eeb297414b89de8ea31d445324773892a39123b8c12b0f491d86075802b1c4601da3adc01300ed1d4614b89e08df31324102888c8d870f9426484cb126224a424d884a8b230a9c52e45858b0a26b414b89928b0b0a9c14a89ea8a97077c26481d5099e04340a881690ae50fd64548585114d0fc60058e2287cb0fc41f283ef07d628aa1f2ca3507ca29221f8c4cb099e34341fa898d07e229221fac3ef07ea260a275c4b90b2e354223dc6390c5e153c2a5838b8716175a217c2ff11763c94171862b146d100e0158b9487171644276431b8cae15da170c935121a2094288893a849f0dec48d41ff88be054407b847b0df21974374838a83cf03fc36140df850e0a0c1548e3c81a7174c74e401b919a125c46c4011823e0c6c3c281e701be1dc400e82e101be1dc412787730ea200740698203003607fc10080110316026c058834f06161dd41158ae715ba0b1c574431b81be1dc41ad801c83cf1d6c06f8771003a079c170c3590ec1079e3a881e90806034c05e80df0ee20d9400e801b0022062c04d80b10ebe0d3c18d877481bf037c174811f040607fc0f382fb05da1e0c170877283cf037c08f82e90eb613ac1778783195e1eda06fc779023e10bc06f801d01a6195c1b3896f141e079a3bcc01b002202c408f80df003a080c3a8876101360d9c585829715f117c62d685d689d7080c0ff89e883cf080c1008bb1052e2f1a06fc42f09d6007419d80d30406080432b811f0ea202f41b3879d04561dd42f8835312de1df43c2876102ee126c0f3809b01bd18365f68295169913ae21784eb023e14443a8877708421dfc328877889d7047c144801d09d6167c3bf860d03f9250608f87788f6f047c3bf47b3993605a23d6c04d1d891e9e28784ec8f47126c7c447a18b2e191c3c6479f8c9a390a3cecbb5051a0d9c5e0475984561d623cdcbb304822fea3ccc4b90c2d1e5e0f581d703661e5605180a91935013e6c8840f009d1e2e20e87c68ecb06043b2478987f2341468685ed011600cc68b80b51a161d9625480e308a2315a000c001000a04423b1c4e70a31047627384ff09fa014400f4115822a0472282c0a501e100860108e268a0314042824753840a1c5e71f88dc887732ec29583688603126c5c5424f840607fc1808d56823f00741b380d30e2e082c3a980d303fe) (ReplayFast.packedGroup 6 0xd841ba837f06f6110403f822107ca0e6c23c80f70e5a19dc374843308be1dcc16889b488f3264c16887208883160c13882c1000e0c5426484cb06b20d6c25f437f8b06001c18a844d1c9e0d9c160437586c2078403f8007062a136c2b5856906ea0dfc0a8821108920f964ef89b705a20f1627f8515078309a469d437f899a132c73e4375800e0c5422682ab13bd0d8618685bd0ba614441cd8361149a08244d6837b0a950d86003831506c215a4104844906f628f42a589a086c313cc01181e100fe001c18a81df03aa16243958701041205a41b08e7300fe13240a8881286c301fc1b0815108810d864cc845f08f108b60f0805f06c20c3403f822c86c301fc0ef84c9099a07544178169024a2322135c3fb197107861d283ab075a227c50b405f83c2077c0ea81db12be017c1d289f50756227c4f7405f83aa077c135895f03c2076c02f878313e9017e011807f00be19a433d82771c3a27ca13bc00708920c5202fc023000e0c540f081df03aa076c0318e830076017c06b89f513e203644be83fb0d32112422f89f284d708244ca4211804608846f1410d82aa09aa03fc10d06ce01fa086c113021a083e3db8a10821b0a8c0864063804600e41108062821b0a9c104899680ff043408989fd00fe0a8c4f6407f821a27e4086807f0482271203fc10d022627f4153899500fe275414481df0c760c746e38e6705ca13a438541e7803208e2089c00708aa0c5203fc291052a09c4086807f1cfe001c18a8459021a0d9c14b89fc80ff0f0403f8996821b083c2b3811300fe001c18a811308960844086821f053a133426781e71aba268422f89988423043417b82e903be132426681d5041e05ac413420f80fe044a086c10d0227044c104c00708ae0c52086c29d099a133c174863b03be04341728d5d000e0c5422584c908b226944d0899908be2282086c10d000e0c5422582e903be13340ea84cf00fe05ac0f38d5d0abe0a744d289a11332256422f81551009079e14e8990821b001c18a810d08aa044e14e829f13590436174863b03be0824172807f051a0a2414f829913d628446e3831d13a60904538407f800e116418a4075855e079a003c3e506f6001c0f081df03aa076c44f807513ea27bc03f863b000e18c426684c903b607840ef81d500ea27d4086816b105e175c2cd8ddf132a227c4f783e5092a132c35b88c9036a0a544ea8d0f07f20f144f8410d800e227c03a89ef03b607840ef81d513ea044c4d8863b05ca18c4086820f0bae114c14d89f313aa117c3898e0b1be5083e003889f00ea27bc0ed81e103be07544fa84c9099a20bc108812513e20814107410d800e227c03a89ef03b607840ef81d513ea01fe1d389f080eb01fc03a810d04ed01fe03a807f0226227c4da821f0a3e084626484cd1ee101d603f889f000e12540ef84c9099a07540ed863b02d620bc6ef807502a614740aa895900f603ac0da8539133901d631d800700fe077c08982e5113e12540ed81d5099218ec00384cd03be05ac4178ddf099639240da83e5015a35f431885d70b36391c1bf829d051a26644c98d0f050600541fc807512520f144ce407f8226227c50f89b90b0a29844d2829d0052087c01e8375000e133426584f11eaa1a6c35186a70cfa084416389e11a1e294407b8cbf02220d840c5818f04d601fc76589868b0b043444f8a1f04ef116c13b4539874e1ada28eca1f02a62662135c1e103be07540ed8784822713fc28b8209113e147413583b7022509ae0218d75005e09aa28ec5450c76001c31885d70b36377c104889f07ca07840ef84c903aa076c35b88c91afa14e40b58e69022614744fa8567853a269229cc5450a3f001c318863b1be914761db800703be07540b786310992133431d882f0bae166c464881f1222221c3c1845f05ee265422989f2876f24a42c2897086ff001c318863b1dfd044e00381df03aa05bc26489ef1cda285c4ad8155075a207a003c113099a133c0038d5d0ea60edc51384f306fe16f42658a230bee147c38a870f0b0e14742b489d91a1e286a28fc113099a133c0038d5d0ea60edc5138a230bee13fc28b855709e60f941f185390b16147c509411387ca0dec08943c18d3e284414889ea845b13244644113800e044c735822d0992159c46483c1075616161d48a408acf001c1db81131cd616144b88567125219c22c2c11308a2001c27f84cb099e16141688e2d192a004c27483e10ce20ea434a4671899e132c00382d10226325427484ff1c5a004c1f08451078a1a522c2c11308a2001c1db84c9099a1d443ba83ab1d2d159e4bc829712b90dfe2a28006822708b40ef81d506fe05a40038495099213342a285bd0ba6117421685850226232472384df88e62352089c49508ba10b42c28e4f134a137c089437f800e0f940ea837e876f174c2a2437f8abe0dfc73487490a8908b6003822d0ea61512116c3e506f6166c11683b7056619c21dbc59b045a17d43da83b70df226921dbc22d0b36001c181855f0d8613fc10e80150996133424a845d088e159c1db87b50552145c0ef81d51bde16f414484cf1aba13241d582e10efa1de47388a388ef317dc4d480f50ef21cb2361c9790bee25d2116c4950c6e18c436182b50c1e08b249dc4ff0a2d24a61d583a712d11be62de83e5056a0dfc1bd82a90512001c089818b0d6e))) (q (ReplayFast.packedGroup 6 0x22bc19e87af052a1e6a1e5c3cb045623740c38be117ae11fc5f1438391e60e0c30c43cb867a1d621c1c3cb1bd6187c2388c4f0b8e0e0c39788d311d21aec49b461f9e061fba277c30b0b3d0c9e021803f002609940e184bf065e08e2180c3b500f200bc18085191f5a177434f8565008200fc0098dfd086601ec27783fd07c2179403d81f506e612fc76c832707fa12242f94301876a01ec03c80410602331a2c4c4eb04590f2e45c841b0f990c061da807b00f2010c30f8ecd0f0e1a7c2b1856503ee00fc00b80131bfa116c09281210bae35447d38ecb07fa16241e5826515e237b41278301110e232447188b3133e0bac1058b8a8603186418087e70fb61f5c3f487cd0706082c1758b848603106c76088b911a6213410582eb0601093e127893d08361fc234fc3b500f601e4020851b0a2e13ec77281f50cf2116c0b54699865e08ea34ac4330a311a2e4c581e08cff0e9c22f80f70ad238343894187830e232233dc2490c63091c5964079876a263c1368078830f11c446a4079805e0ed403c86310a36061c27d8679862218fa31bc657086518361028f7089cf1bf415382951815061e31b863109fe13e427383b5131e00bc03c81f31d9a37f422d845504da146c2e9816b030e326a1e6c60d053a0a345a24245879a12320c3c68b014a139c06b83fd030e09147b7467796ce0a54601424595e2162c33883a71256087c5bd8b9b048a2b82338c205119118de1da898f0c6e166c334c26d0a3518de1da802f0c6201e427d86370a363e8c31fc6530bad18de1da802f00f20c2c31b463b8bf2092c5974637876a263c017863100f2049427d84ff09ca07cc69e816b026e0f9415f82c306420a1a318c3b50eaa263a2d8c3b508ca00bc2d845879f5e019c2c346198f8e106c44b4613897237f2301ccf101e104ee09d81de8b631b6c7c7418781de039c04a8e550e0a01e41bf81871a69162e452888708321f1c36d88968b1314b410084fb1f4e17746a6442f89ae172a13cc279069e10ba240c1770c860d3424d86030d8e12022c3c3b50a31032e06582648b0b096432c45798096011c0ef45778c8a0bcc6de8cb30b8515ae2f383530c25159e04881de87bb241c482853712390f6e1ee83db0a52123a2afc1df1b26147218dc353118d0006000831a8a9700043d6453980022e52201c0010805140600085008877000421d451f8002220a28ec0011da513be000890a890b000424244db800216c20e1c001038510160008404899f000475a44cd80023cc2265c0010aed13260008faa897f000466e4479800232d20adc00102b511060008ebc8867000476443e58002349a1e2c00119c50ede0008578873b00046e9439b800233e2081c00102050dfe0008ca886eb000439e436180021c3218ac0011a8909de0008d18845b000468e420f800232ea104c00119e507fe000861883c700043a041e1800218fa0efc00103c5075600085771d9d062e7d385d6822700040cf8ed2821b103c6d740258002149c21d4007800234d432c852d012a080401983f919fa345c4558cab0d0e37840c381ed194a3702000c007062a04341fd822d004a001c18a810d07f600040ef84c9099a07540c581e1076a115c1048113105e07fc0b54113800218c4104810d000e0c5422b83b503c2062c01283fb022618ec2eb81ff83fe09b467a4209821a001c18a800108ae0ed40f0818b004a0fec08986310992133431d84cf0a36175c0ff8e611286106449a41ff80020e7422f8a2312fe266471789fe83c3062c0128007062a04341fb8001073a044c26684cf144e28e41d3845f08020ed4484418b800e0c542248007062a04341fd8ea8804b04340898a4d14922904277802504ee28f2012c113149a15a4003831507f6260c000839d142e117c22b899d01ee00940c58432821b37f4000407f869e08d2031c4e50a2d017e18685d68003001c18a8455000225c410489788003017c17481df03aa05bc003831509921334000815503c201fc22b8063104d01fe02f822500fe001c18a84f31bca001401d8cbd0736115c4cc40018226017c112802305d201fc003831514ca07fc27982070d46115c33e810d134a00046f241db84ce34ea02fc05f03b6083a116c98704962982107ca61049228120ffc3a5113e0edc50f41db83b607fc104c4f3000e0c5422b844912b225b4014856901ee062c219845f0736258a0c5c0f70ad201fc00383150992132c37986e90cfe1c9c0888cc30b123d8c0c589190bea1e4a0ffc007062a11544bc41db845a017c1b081ff06ea08240ed82b3056e083a0edc36106ea0dfc31b84cd03b60f144148151135a167415a82ad1292265c19a834511fd0f160f0806380fe001c18a844908aa29744d680f708be008c0a8806284130784116805f03fe01fc0038315078a11d4104844908aa29744d680f708be008c031c111138219e43338062878b0d841ba837f0c6e132426681db104e05441e282b305560adc0958a11066a213c1a188fc878b18dc26484cd03b626b42ce82b5055a251c4cb8335068a23f21bfc1df03aa3c7a1bac07f000e0c540ef84c9099a07541ba41ff80be08b41b0807f000e0c540ef84c9099a07540ff837591ba38fc22b816883ff017c116820906fe13241b084cd03be07540b481e106f61104648837504420f941e2839b136a264401d81fe86eb) (q (ReplayFast.packedGroup 6 0x169e6bb87728aef169c2bb4407803a101a3cbc01d0f2d141606185048b6316c400442458aea3a820c2c185048915ae326856a81a70ab406946e58afa24620a0c1410dc915fe2bf8dc492f716e4771406b803a01aa42bce4905fa215a49ac4171baa209423a893492f30a841518b528e9f00343a7475b975631ac62e8c7b01062f923acc26d00221d620e0c2bf03820b0a35cc00d0eb503e671486b901f125d664885cb08d60e5477049718efe1cf21c5c50b0c9e3e9c1c541c590ea22a443388a7038a2202427c49d109d25b65ae829517ed25a643388a9069620ea4b3c32b05812596274852b0f0a07824b1cc9f08d51d662a187588a8315040f0495f9722088455d495d8062386a4adc715050d086e2bc821a92b3028c054801e929317940f04943844a087c549493f950a088459b470d8c661c32474c93f11d20eb41d48c30927f2aec61c83ab185d24de112821f152d24ae06180c5022d082627184e90b760822345c64f0ac6173c3454929870e123248ec01d134e06da488c0a30152244248cc32d020a0a1a488cc9d003e077c08282e686ab0b041aa82868e4302b40f683191ade03c422087209217228c24c883a808b127441d402f805e011221ec14108790176011805c921309041248b7891e723cc551490787f23412482c24104922a72237cf4b048e11ba47fcb2b048e30f233dc67b162923f61248b108e7b1cf47ac48f3847a2b02476c3f9197123a655c83a7157922e67ab8be4913f36545ee452386f638421dfc0331d090b8620082e08107148c0418401077e397a441cb7f047a2e5a414c2411781209e1208a9e8eef047c3bb47058e0a31741d68ac48e0b0e9c382481f99d6115c1fe48058a5608d23f7c3191ee51fa63c987db844a25aa3e6c52b03c11f261128ad08c6318c462247b796063d3a3dac24716111ebe124824b15fd1eb6582824b18411e6e18e820f04ee0afa3c9cbc504960904574478799b6309a3c2c4fb0b7501460288d928f070eb44cf477d89920edc16047798f92015c444477585663b42140c31d050213a46dd477383ea33dc69486468eb314bc27647538866145a3a8c091047110f621e84688e9317bc2f587a68e8310cc680473d806205b2396c4c90b3d1cae045852e8e43030c6e444818a66120238fc6390c5e175a373c6e702c11c560f086138412184a386c52f09ad1c161d48ad0867317ac19c46f98c661be2191c32309091c0623989428dfb028c68446a78a561a9a37cc52f0b651bce08084048d8f01f4044835104651b0e0158ed908051ade26680b88ad3004c2b446a7864a08d234fc3c90ddd1a5632984788cff152c1d0467780163b642bc46478af2085a31dc63306420b9a2c3c58716a1187e18a821c8c2717ac27645418a8216d4276456d89c615b2256c4ad151a054c568460f9b8239522d9c5b70b6613b2306ce090f7916660198e908b2314a40f04587852a2fc22b6c4e90b7515a600c81488a430edc64a43238646077a05dc01d01761222277c089134608ca273c0870161138600e86491f021842256c155029e2dba0d1c087034512262cc83f78c8e18421bfc1d903a606da1bccc19054e2d2a0b3c0ff0809009e0138c3e82bf059c0af84cc86ef133405a432f81da03940ef403f807e3bca0adc37b02b50c9e05d860e86031c7c46e41d58b92122a0c5c1010291061e2fe85fb1905056e3288c5a81ef135c23340ef8b5a0512049c18711b902061b4818a80f3024c047815a808331f414b8c02804f0a9c5ac4009876a3b3403c80370086075422a86130892115c6fe83fb095a0fdc020858701de129400a8013097606241bf83270912009c0048b1d06ee2caa013cb65173e3194638867f18a100260048c55048e0cbc1918300801302041bc837708be2dac641802701ee15a400444899d9a0ed46348c7518b20e9c200890c864f122427082410492092c1938af289c3092c5924489891213841258b1e89c30904124824b064e2bba244c48904960ddc1808249064f0c8c193448995e20924125832316210dfe1bf848911da139c18f8b5d054e311a244cf6f06520c8c160848911bd0dfe59682471ede0c8c62240ef80f20ed41bf80ef03ea01ea244c63b1e99121e593824b18f510161db8282865f31041bb8c32864f0cbc58641d580f20754077832706fd0f8620c884c87972324469841911b50e0e1518291180d0cbe5878b1506ee2c4a193c3b5064e145c271851b03aa01e407580131bfa0ff41f084890ca610ca193c26d03a90c061808b1d047e2f4a180c24104962bb211dc473128d07de2b18f1883ab01e4020803f1d9a0ed403d869f0aca158c180859102ce161c0fb845d064e173c197823b03a90cbe1da807b0602059c01784be864f0ed403c807b0d3e15942b1830102ce16440fb845d1d9a01042c38015005e14642ee84fb088e12fc11dc487123d07de766807900820ed403d83010b0e059c2c8869f0ac61594021803f002a004c01785d30a323eb427d8327047607dc202813a83ef174c28c84f50bba113c0fb838306ce0f2a11dcfad0d2a08ec19784be87973a841e5860d0ced0f2e1e5830b11ba061c1248c7a87972f2461b8c39187a2fd461783790ada3a8c278852109c10e0e2e9851909f63eb42ee844f0b060ba42b1856503ee13bc2ce83c505060d9c11d86150bca37b41f083830796) (ReplayFast.packedGroup 6 0x6f610280ef1026144432985d70c4e1c7c23c88db0b42230409881bd116e20fc11187d700aa026c53b84eb016d088e4cd8267063622bc1158992837b04c446d88df0c8614cc0de88af04ce1f5c02a8ab4837b14fc105855909a60b3a0cbc653126503be0de8867032e06f47af80ef04462634176826d0ef10bb60cb851a8447065c0de8f5f01de26844d341bd832e081418088dd130e26c20cbc1bd10ce06f440380ef032e06f438f862705da1a5443a41bd81de065c102871f0c4e204c17886951181065e0de8223074e2ac40cb862705f21fec02b87c30ca609b43a942f98ca60be21d3cab11712081427f87550f71088e0de8223110d0be60fb83a70c4e0bde6148bef08f20a9c1db828301fe2d3a111cab11712081427f88110a2e015413687d0837b137c0de85b701df115407741bd89be06f4313887b08e6081446a85ad1bbe0f9444941bd832e137a082ccc11932119c23485071dcd03be07781bd0a3617742cf851904da192427e8105133210cc303821304460a64474410581de146c2ee81bd0b3e1d8c2a1851909f60f14324826d0a8a15c421986070426088c0828943116e0be417b88188ae319c47af40ef81de137e3388886834306841258241049208844f18b770ede2e0a0d0c9c512ee092c3b78a7681df06f40778197874e065c0d086c6874f07dc140c20f0427309c125824104922c1c5e1876f1829065e0cb81a184da00442858563087625dc1d688291841065e78c8517041e13f42e685d10b06201c23988a10b2e375c0cb896f1a4903be0de821301de19c440689690022142c4da857109da00943e482050f7205e2077c0ef0ce2084a077c1bd0426203400885d10b9a26cc3dc82810a1626d42b8898b0d6a3ed401285910342013c4cb844f01de137c40941a192d62a6454a8905074e0dac1af88270342113c0198cb90cfe029c4b149b58b9a0f924d9c205042525a649d8936901b09b4363c20505030a04190c51709fe2a62140c8db0a66165c46f4213910e219c0de828104260c84403458f8a66156a190c32100ae1f1a190c5d103ee0a6414e828d041e132455e8a89154e0c847334281842606f4403826d1e32145c27e80d70b16116c60f4213837a0a04443801110ce201c2e685d108e60bb445088750b1e050421a81611dda084c6998e530e2a145a140c88704da219c2e885cd1e32145c27e899b03c2181c140815507560eb4404880d0a663152140c26d01ae162c14e845b150d06f60de82810d8e26844b489b18a8a2e224b4c1bd05021b1c4b489a19ebe30a46138f5f04962c1c3348ed1169e0a9c4334779900e0bec3bc498d853e2b4a363c2810d8e252c43dc2051025041608288888d8f0a0443382e5900e0bec453428185ca1b1c558871f0c4e06f461389b704da193c23c824104962f0c583828117de271a363c2e50c4e3e5c363898d134226c43e888111196015443d49b18f722adc5598ab50bee237a4d0c205131b221c3138f97100e1f1c454805710f51b1e3138f9705ca1b1c464886704da204c449c05b11b635ac46f487b956e2acc2fb8ab48d8f0814363487789fa145a363c8870b6f201c23985f111410b962db82e5037a21dc43387c9044a24dc120824b154229ec12c8e3700161b1a43bc20510e7189c38f8653101f11e440382ed10e916de38f86270b6e219c32985d708f216b44e1881308e60bc445f45b78e3e189c32985d708f216b41758887100e11cc176887285d70bdc175881687430e841768d30874321dc299887a85cb09b44dc40c7818e18020dec2e5037a268417281bd13650b960de89b11319088e32b837303a607444078269086a26a47d6863103c63a047288d7305ca224c2db890512120e8411189c110c526c64d886fa837b26d44de81bd138a271e46487b910cd271655682491569270e45e881105e2218a4e0c24911d126f631381bd0ca61c7c23c8867137209a469d894304922a624dcc627136f194c3a941bd8c4e1c7c5f5865308f206f24dac26d1336146a4d9c9a7136308147af49ad875a23f24d0c301134126a632b8eac934f30541518c28934b040414249a199a230524cecaff0496305a449ca99095a1fea447c893111d266e0fc865306e506f620281bd01fe11724cccf5f12d30814180419792d2065a4cbceaf081519ee3a483328c6318c4125867a932b2fd414a8b5892a70a8c5b6442388463ce249ac9350c1924f64a987f1083a24f2427c84f128d0fa61f48c6e91ff105446948fd91fe092c47e49938a7e3db2237caeb08dd020e59d8b3716aa020c5ab45538aa63d0a126c0a1049926463038432931f02e421b8f7492cf02e42b486b6834f069c0d081de90bf02244b3413f820204fa37cc6390df1203e46e880f11ba217c17a87fa832f219c40388a5115220ec451864303ca065a407c2fd101d041643182fb0ffd0406082810103bd21e64a582ed10f114a6292852904ee118a4c6c8dd10ce261e17e8812929319344a445918a4a16424c2cedf1059260e75786da9303236c7db87d6805f00bc2d8461f88f2187a407c2f3101d17c632985f0832f043c0cb43f387e60f9c591497d92fa19624bfc4e30a2d25f66e08caa92cf14ac6e58967047124863f28921083a24b248cc4110c7218d42c08eae908b139428a43e1908a0f8442a478b914a1e2c44b47739d5e1042360c6c11b89))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc54c8733075e0dec22b8411104215cc24e8c7e81df06f401240bb81ba00942cd86270e3e02ec0de819b05e203dc2cd86270e3e066c17880ef02a6055429981e31519066e2cd81e90be2066a0f4c59b03c625fc28b84ff1532092c12089e31a5e06746dd41e388a2145c27f84fd15320e5c299823b123506f62cd862706b612220cdc701122d03de34a88ee8177009428780f706b602ea07bc0250b3603741bd85f1128a166c38f862701ee055417884ad075e11445628acf08be194c23c88ea81ef251455a815116a204ac1d7845108ae306c6128c2b08be213c49240ef8d2a23c206ec80701ba229c6488f5f004a03dc2ce80ef0b7e0bd40aa8153151e0d6c43a8cc1089a185a077c0dd08c622943bf880719223d7c012819b111a14d4077419b81ee167425c835b0c2d03de23188a50efe229c454853301de16fc17a8155095a21d41768ad681df2ad40a880f716a10376403802501ba066c44340dd81de201c0aa88a506f6223429a81bd114a14d43e383d3013e03742ad41bd900e05543bf802515963dd41d7816081df03bc0128887100e066e23988a10b5a166c31f40ef914a03bc06b837b111a14d41e98c2081df22943bf80250f8e0dec4468535075e03bc0b0c47b0db503be7478c20817f09a403ac4351a750096012887b100d00960128075129602fc17d8866817f01d4012894b114d01d605f807504da03bc0a6cc270482092c5e18b070112166205fc075004a02fc4a58c9110ce05341348434817f01d4077826d004a1b2c05f819b040a1f5c0b088d3082e3a1a0cdc075017e009413686cb01de1f1c0b08897082e04fa0b0c26d002236742a3838d082210f40668708817f02fc1248c20817f09b45578c1302a22d346108ed104962c1203ac1611026058446d8075004a252c05f8d55171102fe0128075129605840778717037a02fc0cd837b119a14d468a419b804a066a05fc8dd0fae01540f480bf04de3e5446941bd8886252c46f827515322ad4082805502a210b421c87d716a223642268481185620fc390801a8337118c0fc8267116e35040ab8353046a1e4a0b0c20500e903de22883af01ed055e07281e280eb219c01282e500ea009443388a7100e2294322819b0c9a22dc41d8347021e079460a8353110206f40ab88a112f6058437386931e3a133a0abc17503ca043c1a381331992055c34182970d0208fc18b41bd969e219c43a85a5026217142c18dc717dd066e452819b115101d6012886705ca01d20bcc29f190505360a6880b05de1ff20a6c2fb10f101d6077802500e902ae61682a7052e2d4476b8bf080eb01d4648864d0156340c2198d4f0c0e28da055cc9100ea21140a688a7015622920a6c1610dce0a1477886d6815722dc41d83470c8a19343c688a310ea1694055853b0c6a177c3088353110102ae45b883b068e02ac29a813f86f62232055cc2d0c9a305c1a982970a3e2fc203acd69114a0fd445485331859009609f8867029a0094077813f02f2165c077813f004a05340bc88070b9a14440de8f0b00ea0a74146820c80eb173478585110a1e18d43c785750f4e34cc2938f6f04de0394076899b044618f403a80ab111e12b2106c50f041e10ec3a4820d04822cfc1588bb6841b12b41588c08837b0e84256828d053630220bcc6530a22189c38f86fb08f205e41a9851f051a0a7c605417987423c9a0a6c02501de144409f8ab1004605340bc85bd185213cc10386a10e1e06f42fa858c837b21a4435819b8a66309a0a6c653029a05e61098c27041e092c1208b07178602240b3c25d1e590536313871f05ed009609f88670ca6053409f80250b2e059a012c14d01de04fc439880702aa143c288877f114a22a41a48533158212b414683691552009403a896a82cf189c38f880e829b05342cb813f01de14444528807029a17442e6850f115214cc55a815116a21164615877f08a60da4612859103aa083460e414d827e201c09f886701de194c2eb813f0b5a1dfc7d385a90c4e1c7c23c816702a20534275888d116e14444528875114220ec29a819b0ab605e4747419b8e3a1c8c35e868f1e56066c44084950ad5053638f86270ca611e40b38151029a04fc32985d7115203bc3bf8fa70b521684313871f08f2144445288750a6606f42c7871d0d7a0b3414b8c22837b14440bc819786f63dd20bcc51102f20f4c44683c71a3d05e61ea899b03f206f40b883c712ba2d4209fc13f01de065c49b828102f234ea140c13f01de065c49b850f0a2216bc32985d7044609bc0bcc2590f9208940bc427591b614cc46f41978a1e14445c481971a7609644c44197832e0a04130826f044716bc0fc899b04ce088a0b3cab7052e0a9c5528167150506f67578696827f03bc2888205037a0be4102881305d6165c0de815302aa081407782eb11b61eac09f86350f1e15d43d38d330a4e25ac13781f9133606fc03a831b043e2a0209fc7ab0b9a143c329820f0e921724040802512d604fc3eb896b11be236432185330f462a3447981ab107d04fe0fc826701ca09d4180813e863715e46b943019ae6005413a42eb8ca606f4313871f08f20bac17cc81305e22302175c65308f20baa176c453198106f60778511040a204c0de820501de165c46d88df0a6617342878ab5153201543eb81f91336099c69d82239ae63c442bc8575037d) (q (ReplayFast.packedGroup 6 0x774313871f0bae3e9c0b0826f06320e6c39541af8a1e04e40ee8081022e15340b0c22f04c9033e00381f502de04e40ee85e119ee05b440d811f019e09b44228785153200d478380f11eb20e6c282821f15322514326820e819f001c0fa816f027233dc40d816d03ba05841378f0704ca0e6c14080ce834317cc1af81af0919065e6b48d030c9a26446a0418b89fa0e8c2a9840f012a09920b0c1f502da195c1b98a9900fe037613a80ce80ff06ac18e407592ca08d2012c41101a235ca003c0dd00ea009400381550176062c7b7400781ba01fc012859b0c4e26dc06e802500ea001c7b78201033601fc1d78487033a05840cb419d84de37043c5414d886613b2003c0dd00fe053431389b701ba053438f862700ea066c0038033004a194c7d2836b0bae11e42d6837b12cd053611180dc800f037403f8075004a08fc0de80bb0b36189c1618457000e103c14d814c833724dc5c4418b8b36189c38f82a70335054e0d580b6809b013464f818a829b223c7ba8c7a81bb01fc6aa841f08862114231807501ba3dbc2438d650ee61e1c49b878b03f203c206ec07f1e0e355428d841f074a118c03a8025051200cc06e893702a6035c36d8907027e02ec0a6835918f61d6c1f1898e82a701d449b807f004a09bc17b8dc106da1e2c63d8249187105361208b7d1eba2a8209fc2671d0103762318c27131209246dd834f182901fe06e807f0c9e09b40088075004a1444285838b0ac613a47b7863103c63534295881f08f21e6c15f82cd09b5037603f864f04da004401285110a160e2c2b184e90b36189c23c82ec80ff01d4012807f02aa3dbc012807f0aca09b41348f9b1ca235ca05dc8b9049209045e5407f80ea009405d80dd04d23eb47b7807f0c61037605d826d00ea009432b8f9b016e00cc68b83fb09ce01f4058826d0022158c7d685dd083e10dc2768637042624dc06e834f06b634944038887091a18642288c1e81bb221c4e088b8817f08f461c40bb85f201d405d893700ea3dbc134865907da04fa05dc26d029901d603a82eb017609b400880250aca158c26480bf192220bc28684ed01ba0bd40a987db02ab096471b820d002609e41194153905e143464887e9152a35341bd819c81bb02ec136856505d602fc16e882e817f02fc17980bb0ac61594175826d00223d7c7d680dd0a8a2a640d08540817f02ec05f82f300ea02ec13680110aca158c264850d09da0bd401282eb1dda3e6c1bd81c1083e116c22a837d073e0a04403890b02aa054c54541c1911a070449742f3817601d4175826d00220bcc7d6851909ae13f4227846685fb01543f242f385f202ea0e0c2fd05e6205a096c9351c2101d60e082eb017604b418b8f5f1f5a20bc1348e8100ea0c0218bc0bb05f204b2180ca99043f089410f824115210be62b2826d05bb0bdc012412d838204b406ec2eb1ebe20bc3f480dd050104b605d85630aca07041368011004a143409684ed076e0af417c85650ac609b4008850d09da0edc18083e504d222ec11a412d838204b429582f8833b158c1368e11126a107c205412d89d202ec0e082eb004a0f9416e85b904d20be4096819d057e1b34119412d81760dec13681c107ca16e428682eb04d208642b280251f3600440968281111a107c22b839f1216201c0aa8ad50b7e229a17cc96b0fd2055440342dd89d232443c282f9057e0b7414042f984da1834648856302561f6c296837b1c22027c20f845708a2102c6a8848b126a215c59441c18176158c2b282eb04da0c5c0e0831f03c23d7c2a282f8863f20bc00884d683830c5c0e080bb0ac615941368011004a143427683b7057e04ac18ec37b016d0c5e0e080bb0aca0bac136802505ee3eb217cc1a115310bde1bd8f9b016d070605d81c10f26158c2b282eb05ea0bdc7af82f903c20c9438580ce85f320bc7af82f90f250bde0e087930ac6159413680110a1a13b41db84cb05ee1604180c2690d4d0bde3c9801109ae16cc17b8c9085eb02ec3d6879305d609b47d6852d0a560dec3db83e505ea223417cc5b905ef083406742f58c1a384404f87b716090bae012859b0176144432785d70b521c7c3138479004a09b4008838b0a160bac176c26d05da0b0c15e811b025604b41438d4b09ce0cda176c2ed057e23b4297831d1bfe09ac22e42ed84da04ac0968e8d016e01f41e7875885d702ec288864f0bae16b417285a90e3e189c23c850b004a1fa46a6881f057e067414382cd80320b32172c887100e11cc45042cd84d208ca158c90511e5083612c855083d3078428085ba8313004c0c4857883370afc38f86271f4a0834023804b1ca20cbc18f81e903350a9e157865306d61e3c30f81db0ced0a6e1bd89b685032a6413ac21f044a092c539423f933609ba111c59b0049083e0d081e0841b194c30f41e98ca60eda0f1c5270a56083a0e0c7af0f6a26720dec4890c661892067c0cf1531066e329836b08f203de080828681df022405c40cf8496278a05dc0bb019e167401240dd84b201d2067c0cf017702ec28d80dd1aaa2a641bd8944819f00941ad861708ae0b0a05dc0ef017620c4416853301ba0c84012859b0e3e03bc05d8831105a037428780f7106214cc012859b15320afc38f86270ca6175c1db82c30c5a16bc30f81c11a763b9c067836b03bd03de416853301ba0094095811b025a) (ReplayFast.packedGroup 6 0x90c5ed441d82562bd20d4c0b703520dda10dc0b70062086a1edc3db0919035604280d4882f0d1c19e8834863f135c18f85408827105c469441180da1eca207c2b50ba635a2022c04511510fce17b884b10b2125c42943ef8d8232421f6c49d107d0e3e1c78772811f023c3b943d587de0fca1e8c3590fc10cb62da832c879f0d4c36b41b98a4e06e21e5c20319b10f1e008826d0f610ee6008826d0f510e9e4ba8f5e874707b4488424f849e1e021d0c6390e19073e0f6891c8227073c08943938a4620ba1c5c997081a09f4066438782ce0ce21bcc391062d0a2e145856b0c9a133a1bac00d1ced0da60b381e086bf04a408c801e86b73a547864355836e05ec0c08446869f03fc76b828104fd041e08383548673079c0f0426390660d0c430409f813e1efa0dcc2630c010146649829300a206e214cc29912f20de214fc06d003d0a6614e8299053e2d8a199c10104fd0bde79982f6865b0e4c233432b91ae11d440a432196b230e455d8151004e0c82192c38f0a9e102a190cabb187e0c845c840d1881e364406841bf837e06d2190c4f304210c7e2bd8466862f0334208420f870e083a180c01f019a1a7a0c4c1a503110be6188851a85ef24c424c894e85eb09fc2be833685e712ec14942ef932a0a841488b4485db11fc4a740d1881a102c068850285730ae449042eb83b2074c0d942dd88ee11c43fa427985a60b5413c891f03bd0b363de8825083a20b215cc4230fce10543f640cd819a1342153cacd04422ea214dc31903e603c44958168851718bc4b94215803a06ec1498c930252376c10a855e850f14fc29e885a846b08d47a242818afa374213cc1df065a269213accc518ad006e00d88de84cb3254141813702d108fe76b86f302d108be11789ce846b0a8c7a3422f85460a44607422384460a8c1488c0a8447311c14b8bf6843f21543e0841d1099009e4a98026843706941bb421386860d3447b41e78a560cac0f384da841f1724249420d833622320f1c3d10b65070e04685668383090459e40af815e029c64d41bd899a36d20d7c0ff099d068667780b681030cac04040ab8b5602aa0cec7cd1b75066e21087c6832f20e41a6889c831720ec1a688a8831304640cf854b003d033e067888c82f338847864161850e37fc37040b3899a02ca09cc651070101267c68048819f1a943e340b984da004438a86330eb20edc1994095802a0622040c52b0be501fe18a821a8003346c000407582020a0a031c07510cd01060fa865706e5001e629845f18e50006020800700fe07cc0788007008234fc0b68001035600743ca40018082001c0f98081000225c40528cb880030104003816d00621dec69f80010c36206c0f9809506f6323405c845b0ca60582020c041012a0004003807f002209bc0fa8cf702de04e440d89bb04ca1c7c27c83688083018c0208006812f217444688970772228a031c0950002001c0b68d2904de025c031897f0ca6111410085171f4e070c33c83250c0e114c15c8d350341025e003809503ea05bc000826f04b2194c10081af02d90256003816d010201fc00080970a2234a42f080cf0ac609b40fa809508222bc408ac619110d033e003816d00fe000404b826d0022142c0fa873d011602ac22d8678815718cc2d48758812f158c13680110a22033c04b852d103d025e10080310112326c1ba404183e61dec0b6807f073603c2000c0011e0e010203ac87505de229a020c001000e33dc0fa816f0272206c020807f04ca09bc0b681ff08860204078811500621cf4282898f03ea211409281970506219c145879d048205e40554041800e07d40b781390002146c231807f02da0e6c02084f904ba09bc68885548083000400381f502da05bc09c807f073603c41378cf710361784221808100820db447e81bd03390106000800703ea05b40b7813900fe0e6c078826f19ee206c42285e10f0a07fc040837303c2372c192818b09b606743d68125032e3bac4334001800e01fc2b18d290bc207d403a8095082233dc0408f7102da07fc2b2800104da26247b88125080a116c020888910da0bbc431404190ce1864020407f83a632da03ac0010ac61594003816d0242001c0fa816f026e0dcc2f08cf70a1a09b4008816d1a520494091840500fe025c03a84c906720d7c7c0845719bd01d627687850b21000600380010bba15940fa8cf70bc209a41b987850d4e0f92000c50d04da00442b18565000e020469481f519ee1784134837312ca01d435386591d023bf4276834f06a20d4c00084c909260dec162819b0f8e219c0e0889105de21ba0e0c09f121620aa0cdc7ad0f6e2232067c64f0a163e9c21d85d68103001c0b681210101025627e867e8103001c0fa816f027233dc40d81dd0bc2047c0678d291532020413680950fd21cf4052808b152a066c20980dd0daa0f720cdc697081a13e433f40dd840a0f2a04ac1f502de04e467b881b02da2a640ee839b01b9020600381f502de04e467b881b02da07740cd8653088a047c0678125022e02543f480b7011602041378f1904c902062b1850b0b1202041af85ef0a5d0256003811f03ea05bc09c816d022e033c6a58095103e05b20cdc0cf0a36001c0b685e104d2169c0cd8125040a024a0dec18b022d033e00380cf023e194c0fa816f027233dc0b68511103600d47ac845b02c3))) (q (ReplayFast.packedGroup 6 0x72e29f853303950a862b481c2853b18cc316831505b10a4631682d50809086e2fa801b0bf617f41488221175d08660ee821b06ee00ac6bd41db854230e20d3c26d127503661bd888680730b440ed402181b209b40108bff005b13f41d78516804300b45558023034e2e0411080d901ae00e4602802118160eb414e40d9857e036410c8bfe857f00d401040d9834e2e040168aab007208840118021180a0ea460580d9053b0a7403040d98042302c0168aab180a0ea401181a7170203645f9865b053b199432e871308a2301a06cc02d1556301406c8afd182200841ab83ba8433069c5c0802d155608846028c0b075a0ebc01ec41f0272221a016c021005e00b41da800908ca3e3a010c021043200f455583af053a32e4493429d875e069c5c0822109fa30144918afd00660e343bb841f0a2e07dc09c826d009204541cc81410601086601083af11da249a01ec021005e0ecc7c5802b124d00861cd8bff169216c4555802117e60afc0a7829d02da1fea010cc050752069c5c0803d1692302c01086670d3a08642788c1084332d240148219040d0e6e0d38b81044216c4555421986ce0382021c0431d11069e0d3825904310d6e1b382be82af055c1ad4219879630420d3c92315fa30446b9804b09fe08641cd81a708c61b241e5c2411775069e4918afd182235cc023804b04da39440d383bb84922ff21cdc30708490e562b18316871b0eb4605415f82be1d3a1bcc49f0b6103a60158ed90d7203a425f43578eea06ac142c16302ba06f213cc5791035098e00e83f6829b182430284c9029904760ec817b0239015e02b87c4820f041c7128284837f179c1ab4107837e06ea028c01d00a101d618281f500e903f603480350a39039e4d7810681bb09e403a406f81d6100a035c06b06f603146cf803503f201a413682930a3a032406e88fc80d700d40fc806900d60a4c28e406b81ce01ac0fc81fd00de23f2035c069006a01ac09782671cea0dd407e826285270d9c13381f908ae044e149846e818b00d413383670226076406180c501ca0f2c131c6d308dd044e1c6803504c6115c1b381fd110e00740fc806903fe1474089806b12b2028c0c4848906f2094c31a8764822700d41c6826308ae0d9c0fe8867110e01a40fc81ff0a3a0074133826d00d6256424481131eea110422d8235028611e21c6c12b056600741868457006a01a40fe811b19e20eec1ca8f5f0932197c1c685610c7214945c385cb1bae0f2467e839a89330acc186812b00d2115c0fe83951ebe0adc136861706f63dd4447818b18790e6e41d826d111a0284447818b162d0e561dd80350566007408d8cf108ae07f413382ab04c607e4443863101d602ec0aa84ef0736075c1ca8f3e8777115c0fe830d00d2324413382ab05fe0acc31880bb06e213bc7848e810ada0242172c26d1149098e1d2845708a207f4172826301d61262131c3a5006a098c08c83bb066307e43c8860285cb01a41368f5f05ca21dc1cb4263874a00d4034826d04c604bc186851a84c707e400a81ff01f603f407f811b0192099c1d281f906ce101c19882631c6623a20f0c47b03c1127611b846e89330d9c318449386ce11ba1b4cdcb06d100be034802e87ef3e641fb448d81d611ba245c1051b06119a244c03100d202b4097407780f60002007c00f002a01da239c47310a1042e0ec810a85b30b6410c4487921a0304459415780d2055a1c3c3870da5120621c83f288f714ac11b4293852634dc24242e78df20b9a23cc33300ea05fc2f583b9066d11de1fd861688eb02246d74417872a105a22fc1ed1ade06ca175c2d305d6077a229c847108611d43f94417993e3cfa040c3b7010207820f1c1e30df1101e30086d109090fb62878f5104ed04ee09d888c8123024448f852b0d310ee674084ef09d201d2131c41704c50ca61208bde85d7024419486f1134901c60808070854703c41b382ea85230a441518aaa85eb165c3cc429b919a09ce1f688de84270d9c00041f38e7e0ee20b2ce3b0575048e1098849068a2102038c0751e2e1012037c26d02e20aea034c26d00e200040b280eb02ca01bc091806903e604840b4c367080d0596091812103e605a41b38796826f0bd44664123826e05941b3801d024609cc1bd829b02ba07cc35b429798e20a5c60042f988be2332139c26d05f108e66f08d35047217b4245413b9272221a09bc367003a07cc2298169026e35ec695813b04e611dc0198d170f6602940448cad19720c2c13280e1075e3d041368da910ce233421182f591fe236a132c2f504c911de3f7845384da01c2139c26d08b609cc0b6807180e221dc2d84273862209ca14acc3b05422da2139c30b052a09cc1368d670a250eee0568cb8852b09cc2cb866884e70c2c139826d062235a2139c45b00e207cc695837b08aa113c2cb859d1962361422980711af607cc695813b02d204dc1228de70b0609b41dd827308ee0a5446d883f118e14d41a1836718910a5614a8535040a2292139c8cd125a223449788e7124a23e4139857688ef242c102845e852b2dcc14a8c0c88bf20fc24c88d888b33afc1b3896c88a70d74071444d914a223429888a88217077408580cc888f3bdc40344438e2a06ba0bcc1ab02f1108e211895e887733b416a846c886b15942c8442384922e9a210c343069a23ea121cc3b18fe) (q (ReplayFast.packedGroup 6 0x71c169863a81fb070c293825d1d0203f20e3c5d5055609dc0d785e7055603fc1488521035e10ec04041c3855603fc148836f03860dc40e341c385a60bac0e18d6504b6064c2b2846281fb0aac1008357060e0dbc07e83330d1609ba0e3cc950a42158c42241b98e82181c20741b39b2617a2041cdc10cb20c8a012c5471b820092021c01d16c2008c0e3803316b2020c27f81cd037209ac0218b5f150a151406881b30272093c08a85f7044a0a7c2e98b4a83730dec0dc41cd838e00cc011817683830bf44464083838e00cc011808302ef0fe423e4083848624fc0e38b5900662d840118b5707ce05dc1d283af16aa020c20088ab00fa0c8c25a889682ef090c49f81c716b200cc0118b61197209ac1208b3b011201f40b3882306fe1bbc0bb8cef022905de62d815b03e210fc0bb41b996c2008c125824115b22cec01988aa80c338dc12c8013053a0782011cb59038e07040178a8500460e9406b83af16ba2d5401d81b9166e24fc27b80610cca197421a8e5f039906e60e081c7005e09b45b08001073206e20e3c1c716c107361ff878916ad07065b081c101d6071e1258ad8838309b449d826d1e32146c28b8001127e175427e83ba8373090459d41a3806a39d203fc2590d4e0dac1b6831500fd065e0cb8247049631320cbcb3504922c6200dc3db0035064e0dc81e0832313c4108418f84920a4a0c6cc5b06f60ae20bdc0cd081905d60ba8b6115b6064c5b9405b8fba016402d87ba82ef0e740bd417582ea06440c68b3082eb2c5c0c78c4882cb0c3428a40bf817e2f620afccd7026303ac0af4073805e01ca06cc5fb16e503060d1832f035102b61b781710005021e69a865908da183a001c003012e0d9c00e826703f209b40d3802f12fe03040568423075a0ac2001c371010e354c00140c1803a09b40b280ba815b02b411b4003812e000c17f86708007021c04b836704ce05d469d801d00d209b406c8003005e261439083e103ca030424388e311660d8c67f81310399030648788b511ca0d94060820b0262073433a4175810e025c1b3801d04ce07e413681730c8e0364017872107c205d40bb8197122a23d42528746832f09b41338367012e021c0fc864701b20074017872107c201a40cb846f0a36174c18682f51236055c464834d0a661c920cbc01d04da059605681c081b323f40758422810f025c1b3826704da036407580870a360c1c69d8422810f021c13683cb07b9036613680d8810f025c13381f900d2065c00680191dba0cc4043816481b3036447e416584da03ac19781c7174e059428d41c785ae191a0cbc26704da065c0e0c97f046d065e1b3826d113e036668d82ba812f346c04b40ad80d2003400c8edd0112180a04bc197012e0b94056822904ce0a1c44b885d1152095429986431a0e1c642ae841901b1065e04b826705ca0a1c056822904da3dd444b885d07da22a204bc267015a08a413681c7094e12e47ba8096815b124c05683711a72065c1b380eb018a02ec158837b0381071e1b3801d06e2099c03486170dba18541a985970626178c40280bb07de02b20e0c06904da3dd444681c1038e0544404421b90fa20dc5224197832e086c44e84b7112d086e0cb826710b60d941368899050e01a4401836705d214cc321875d04360d241a2886510fe0c3417f8dd11206226c43885d904e218a210dc26d113214cc0cb8267050e216c062836703f22f3c115887f1c7a05fc44a81b7092a19520cbc26710b60d941368899050e01a440180c506ce20e410d8197113a19ac2998643179e2d84115810f10fe219471e830d05fe225444d88710936176c2d286c48437099c42d8069100603141b3822f052e2f3c5b0822b021e086a14bc26d113207e429a88970966222a149c23d168108be1a18347043721fc43283cf055a3562056c367092603ac15880e5018a0dc413381f900d209b469c80bb1ebe0c341838071110e0eb42e980ad038205443fd41c7882a14d444f41c183822daa08cc1c7110103f60fc82be815b0d9c0fc80e101fa0a240178367003a099c0fc826d060e12c42e98d3b08be031401a8119052633c405680a3035a067c0c482cf046a185c11789a3128a369c382821b0692246a10dc5d309620a242288383067a13a478083df04360bb414b433d8ba60e0c2e787a70ee60e6c1ed8297067a0d2423f890088bf0a24070845f059f039423c42578262082c05e805501b619bc33686bd1a0e0b3c3118256886b00ec1d5838880bb02246704005997a001402e431583b20c5203ac30b00e9079e31581e6852318e4148425f808e097a1a9c3530add1096017807a842b1afc10a438b84060e2a0c4c0310311106e0f686fc809313f402441e78c6a079a1fbc01d0cf50f660e18236811f0f7c04783d887db377435882548797368415d41cb8c86072a194c3291905076e0ed8b66853f090c14f43bb81ae34e42c5429f853e2dd21cdc4350a510e662c286c904b2034429583ed08c50a7e14f8000871b09dc00043799a36229a06ec0dd01c10a7e1248956848700bc1bc422d8fae106c469401b8036090a0d9cd891a9208b20bdcdbb0ea206ca015c1eb00d200440db81bb1a56021c0bd802b053d0dde454849711190d5e04681b908f609da191c40b0372103218ac1d706450b660fc837285ab2e1c3be42bf852603f206ec3b701b9) (ReplayFast.packedGroup 6 0x17e402fc831128e14244aa404f800a0dec14b4043800a0dec0108043009200141bd803f002200841d780330a221434027812d199e0e7c21e8dc50a86343432b80b7115602e40958322809f0dec0d04049800a0dec01f8033115602ea021c297031900fe0028359063900de1d08466804300141d780330042004401b802902f60d6474a4037804200141d78037000a0ebc01f83250fc6059201fc033000a0ebc010803f00220fe41de808b02560b0413d827d021210f4757845d0952120c67e827709c616ec1cd403f80220c5c1ca830d1e0d00de01982c3057a0e2c1fc808b083900a60198176804300141d786db09f209b428a862f0c72017a002c005001323b40198465007e1a5c3778049083e004401b400580120d9c002400980120002002c1f7004232e4002804304da346c08a400584d6185c0108005197200a461d8c3d0bee007c454402980120084019804f1276146c1c6862b0052025c16c402984de3e94014404f84d60084019826d0aca346c027806700fa05fc3b840678c2e0f440c5404f84d209b41358617197223b46fb804f0a3217742198d250306019c16182c105fe037a033c451025606146da404f861a02ac6fa82c2808700b428d865102b6035c2c5403d808617e406c403b987a17dc61d403782820332010c24300020d9c01040299d2a01f406540218042090c014812b0582108c27f893b0a8a3aec1688e2d0baa173c2a480150efa0c7a014c0290486394421185450606206a014c24304da24ec28d830d15290086121802104da146c1868000804332e4010801f02561144121826b00660b2415986171b6a01f40c280bb05621e0c3f5402180420c3416440218a36146427d80290a3213ec28d82c9048632e4135801f07ca0d9c05d82b1075a1174185836705fe0dbc41782c10c2e1fac37281b70872267a00fc4d90ca2146a002c2430002001465c88ed003e0c34334851b083e1f8c26c8114803f008400288ed003e0eb41d48c5f0442013c5d6402990be0f9200fc029003e0a7c0108005197223b401b830d083d00de110803f006e2e7427f85451d7609641208bd4806f08841f1803b007a1944187803708023a7c636403d8a8a2e84200851b0a32155c27a83370d9e0e2201bc30f103a054402a8bad034e1f7a014c021000a23b40198c71005230b401e8221006e2ebc49d8545009e03446568139061e318403382e1191100f64768c71004200140198037007a31842008885007f11942054037875a3222014c01f053e0084121800505d208940a7816d19120eb43ff40218486007c56b824915860d6c1548000803f23b40928029003e2b5c12482131585007e47681250052046c0958451000a09ac01982890042321c64583ad048209245f48c4b0402022474d807f0566007c06b8b8f006e3d6a010c0210c2e00fc0398c89190a31341d6847f0246378468d891280e709041248bd1188e310c044807d04720eb423f8d9f122500fe6388249186900861598000800b23b4135828918ce320c640800508a231dc23f8329049230fc03f82af05662ea40108c23058e03e2014c033001200fc039400586a623b4633826b19020a7c0148c23190613c41448329048601fc5668a95029e001406b816d00ed00a60148c8309e20a2412182a9159a008407a8207065208840aa8ba881eb03d434d86a30dd219f47318111043a31da1a9cc83049230fa10ec451053e054463e4095812a087219bc6e3084d0a1e0f782868463346c0c640f789d2075c0ee8c9f01ee08c419b435198fe17e4640434585d20b221a1c02f0c050cf667d850f09210cc61348658865f00bc6d3432783ca0bec77a41c3892a0fcc0e18439065a1722074cd1b109503563248326808301ec0748040808f011c06a432389b60b0218fc26d0022150c4ad431594fe092453c414584da00440a289630792051423581dd03910c06136801106010bf6233882e85eb13a418f422d845a2322176c0891b9d0bae484888285cb14e400042dd86ce0b261218000857f37f4000406b80d60dca15dc0e5083506fe03481210376208c01583f11d121d320cec1bf03390a96297854080bb01742c94065899213b202ec2c900ca017425540f383ea379a02ec2dd00ba03cc1d283b1057d03ce02e82bb08aa1da426388ed01e61d743ab84a11cb903ce152805c80cb017415282c905ca03cc37686d905761db4032876b05d60fe46fe42eb80ba11543b484c70eae39743ae42e588620b76079876c85770aec3af42cf88aa0ff215fc76b070a0a9622786b281e7116c02e4065898a05441d585c1098e13147e1405d80ca0aec3af875d0cc200cc1fd80f30d6610a437686e90db21c9c22b876d054a19ac02e81b10ece0f0c68b875681e71124032c7690eba198415d875f01e61db415f83e307f2019215fccb9074a131c2628dfd075e0b243b584ab02a210aa079c2bb0ebe00cc3b4875d0cc217dc26184510d6603cc21483e307d61bb43ab87070116358c251406580ca1d5a15dc24b0eb90a5e3a280b685273c84467853711c106e6207860b03710a1e0bf8351036d095600580130821093e24a81fc845f152c71942118426266a043c08708dd07c616e845283c311cc3fc41cd868e071e08780428387373421c8f76835f3c5c26540fd8c66184a030c0ff05560a440e185d501fa018419c8277035e)))) (q (q (ReplayFast.packedGroup 6 0x208c0dd84cd0c2e35242cb819d006602ec0df83a6807312540fe802103de016c02683e3092a00e4780818100c20ba4031812102520b92031c2e90ee2219c0f783e3050e06d4083853700da09a4031406d85d20f4c1e64063910221746fb822b022e2ee2030c1810ee2219c78081ef07c6018414381b7020e14dc1b3858680c30f8c030812103de060409485390ee20f8c03182131465018e090801b02f226a42268c1680c306043b8886703de0cec1a08a33036e220409488ab1355016e01087451151013e0f781811466006c0db404d83f622a41f181fb0072008424a83e304da013409d804f06f209b445280030ca6099c4b7811910b9013e136804d0b7a146a026c26d114a190c034880707c611343bf818103da00bc3b888670692013c1bc83f500b60184747826701923acc0b88475014602a40268c9d0389018613688a50e5201b202dc71d0e361bd438880610bfe1764247404f830200bc19e809704210086010824f0089008624a805b095e242c010864d089e1e32010c3e300de1f1c04e8079100e07d408d88670bca1dfc6af8e311bc2123c44081d70f420cfc05b823901021d0c09c894d00c60b8c16f804f1b62078c6ae88870042228458d889680f3046c433814b00f23784440833f0236219c0a580790f420de417d8d5f016e08e409c40818c9a1e3203cc11b00f2219a037c069100e046c433810f068e01bc03cc7a1100e10e4450813306f2018464886f70d120c9a037c26d114a14d40508069100e07942f28de1091e22040b981950d1a1abc126822b00db099c42e4061885a10e423088a080b712bc41d404f82de05ac0368078808f01a4142403b855603fc148815a806300ec61f401b835600740278085006206940d68d8b19e2033409586eb0036011c2cc822c808f006c0d5801d009e00c40d281ad1b1633c4066812b08b6011c11182910516114411882750cae158c04080ba808f006c0d5801d009e02140c48031034a06b46c58cf1019a04ac09086eb008e06ac329812b0b9e013c00e801b006206940d68d8b19e203347d486eb04621444045404786263cdc6e2837b0259006e0d5845b003608d403080f4803706ac00e8031034a06b46c5804f19e23ea40668047010a0624095845b033e048403786eb00b6194c2e784511f06022c1bd88ab0035022e00e8cf1019a023408a405b862623746e28e3f158e219a027c45b034a067c090812b0dd606ac00e803103be013c1898147193a0b5c16d814305a60e8c053808900b608d438b80be80b7022c018805b0e2e03b202dc223025a0724016840c809f11440d586530982116c0d2819f024206b46c5812b0dd60074018804f06f614441d781671232016c7ba8205026d016e0d5812b0982059c22d823500b5059e030834e80b704840d584c1034a067c0ef8451006206b4375812b1b16116c3298f83009e0ebc1cb85690a220dec13c806f006202d41498ba70189013e03780091972000c0fb822f080a04541dc826900b608d4464804f11d20924565411581ea0454102822c82cb01a4008825482c30e74199415f8a8e0c02046c08d032503f631580fc829f01a40a7411d83ae0472065c00d019502b613680ac81cf07bc073415b8406110a0aac3b7047d002e005841682a7101c0ef414f83a6086208ec17d02390506272838e81d703ac361413f841a221a09cc94d0f25026e04d87d28247028403b411b8bca129c3cf4117851a2ce2088c04f1f62218a086cd1b1041013605180a9019207e44d5839d12c2094c64e804c820f399c083410986d20e1a080c0891e5d03e618a824b048e2b02065c0190112032a07ac89f0492366a077c4f309e2320a076c8ab02a602ea06fc5270a5609da06ec50d09d901962b1806481b3115c7c9403f87aa00fc59840d188121f8c3c040ad8a92151c77d400380d2034413380030cb2032423a810d1dba02b2068c367091a000c00480ac817300747c08d2281570dec0af409f92fa11ba00bcc5b11f900560058017002a3c8c301407980f2045a03fc15d02c60f6203bc09f01d1016e03e84b518b5012e331804b195a07440eb8e37000200bc201879280af1f7402d8057100101ce692843280cf07c40f08452809f1ee47d9404984da00b201fc3d507d100e61bb88a2806f09fc140828280470a2406e82988043066c4434005800a00dc3a2812b007e028c07280ed06f600841da83af074a012400e82c1058600e408089591e6a013c161806904da025c01182b1031e02ec21181510ae5008e034826d00460c841978b930ae60544482404f84da059c0f3838d08c604fa024c005076a084a01bc005076a084c002837b1e46387c019803f01da1adc010878901de00dc6cf8048806f007401f8069000a0ebc22b844905820b0c169803702910126002837b1e46387c019803f01da1adc00e80ef00d209b41da861700020c3417f8515029213ec0e187ea807f001401f8125076a0c2c0b64043885e172c2e78462807f010c2b28563000a0dec01988ab0a1a00fc1da8029016e389400080b902560b0417f84da8087010c002837b007e3e0c05b4043800a0dec73c800506f6013c0218049007e00441da83af074a00cc14482c106a60b0c18682ff1aaa1454422832109f6019c1cf832d02c21124039828707e501ce5648b69174a31fc0a8819080cf2544648860d174e) (q (ReplayFast.packedGroup 6 0x2a405d863109de0bb40b98057088e0de42e3873910ea201c42e87c7017a017202bcb9300ae09241108ad080af09245d5404d8ba61454025808d06de005402b836705fe01b41be844f065a18c47108e05029202ca025c01506ce02342e98371009635a442285150e823c1c231806d09f613f42f28605003a023c22d8c7903b60be2025c05706ce0074286804d013a1154049401580ae0d9c00e85d3002a1674257804b1f020184365404b8ba6355400a8057095e167418984630afe1b2a00ac3670ba6029c00a826d011a012c1f18057016e143468d8367003a1154227805f03aa0fcc01f8d9680bf015c1d7801504da023402583e3016e0d9c0698086802b165415b8d1b01a6012c1f1805706ce00742e98dfd1aaa145423184fd06fa113c1968c91002a01cc02f810b028101ce0fc89830d0e01f200acd1b0ba6015c28a844f065a32441be845509fa355402583e31bfa0bfc2ca80d306ce0074046899700be099c0fc801508da0dc41f9874100b21faa02fc951031a18345d3853100bd00560fc837100e6005449440a985fe0f02025c06d0095029e6b4809d8ba638546b3809c80db0dec02b4067816e03e2025cd1b0096015c03383b3021a0d9c04680b7038203e2033c04b09fa174c4df406186ce174c6cc8ee90625012e2e9804b0b3a01842578e1080c33714189404b889e1154069808d01d2015c1b3801d0ba60ba46fe837d03fa0e4c2338469073e18cc0eb804b05ee0cd44468421157d015e0338061055a174c28c84fd084a0d9c28d826d00da03e404382cf00ad01b62e9808d06ce146c136851909fa13ec22a81011b56113c17e80ba80cf018415b85d30a3213f427d842506ce02341f1844f197211542ce84670c6220bc0338dab02ea01b41ee40618ba6146c05385d30a32359c27c84fd09f63eb41b383c506263cdc03040a78ba63eb41b3801d0a3213e46b3814d1b59023604680a70ba612f40ac8d671c2a01346b4408d86ce029c2e9808d0a2a00742e9804d01263852046c1ef014e174c27f8313011a362c7298ddb042a006c41140a78ba60ad4156801d014e3eb428c84fb09fa13e405680a9029a112c254846703de0bfc31b82691a4a016448140a98152029c15b82b5197206ea054c0a7084a174c28c82b7056a12ec09380a8815b174c28d80a7856a0adc05384550375029e1bd82b70ba6029c6fe851500661154054c11d0f49029e0f78455056a09b415b809f904613342cc409d803a0132007c981043e24f400782cc812736241b0408f8572102c4a4808e80ff09244af407d9a0a03c203dc00d00f501b64d680f880cb246c11d8830808f006c023815680b30a8423d4053827e09b409d404d8aca0192007c34b038d0036006812103ea01a40ae81bd06ce11bc006803704d20c447d6807e801b01341028691006e221c182869110ea1a4418880590e5e1aec01c800d006e0c140fa82e900d2014c0368271048a36f40078de7114101b622c804c80a701a40298e4080b30c441bc80390b06003401b81f505d201a42e384710d222284029c13d1bce3e2c7d78518809b0c2c0268d1b10cd0136188830b11ba00e42c1803704d20d9c18282e900d201343e888bd115a169405e820b00a6170c39787311a0e1aec388870304a20b2c3108229047a08ac1208271118a17fc6ac88ca80a70c2c01b804d0622237432088cb09aa2322026c3110616237401c8583001a00dc134830505d201a402687cf0b4a014c2e186410fb213543eb4053860a01a418587cf04d21f2c10581f505d21cbc39c86bb0d5a04d411387d500a6379a026c8dd0b060164036804d044e1aac39a85c30b4a01f2026c06d11ba160c049804d0bea359c28c409380b202f4105807d0e6e19cc06d883d0e8a230203ec0690b46170c45f85a101e63e2c6e1406d91ba1904036804d0416230c26a88c080db190430e8059044e1aa46838703009b22c426a88ae80730134348830b006e0d9c32b831103ea01b41888367006e013413480690d7200e2036c6311af6379c049856300450136348830b001a00dc1348367060a0c440fa806900da1d8405b814f1156379c23c80e1009901b6348830b001a00dc13483670cae0c1418881f500d202740368e951ca2139c03e8de702be085c13280e10126219c1168ac6813b01a400880af0e9a12fc7c581d902fe11e424280e1014e004405d80930b9618cc31c80290549013604980ba801b00cc006803704d20d9c18880399f5a127201bc037061609a41b38657060a0c440fa850d1a76158c12183af02aa027439680391b1a0dec348806900220594070829b009a027c5718a7d0442219a04fc37d06f61124162809f041d027605c845509c100e601b826906ce195c182831103ea0574228864b013a11ba01bc30b0d220d9c18281f500d200441bd837d005202dc1f88e25029e22ac00d81c9037e00dc0d980390fae233420980f4813b121410483d8813702243458232811b07bc143801b1a6d01be037851e8117006c6a540819a362292015c121097a0d7401540798722094a03bc2f104ad01be13f80ad066500966c8802480db04c46e74063803636d2030c6311b7602ea02dc8a910ba072c440404d80ee048c04d40399daa038200cc019001a07e41a14021892a008401c804d06ba368a026c495004200e41ae8d89003a07bc32684b707c6) (ReplayFast.packedGroup 6 0x1c1734031800604b2017c00709ad009e0018684803b000c067401b800e075200cc0031155004600180b68017000c13740078022000e001803103da00e4017837d00160c646b7873b01e2110400380c306be05a2005c0390f22000c0f6803100160f8c07280390036005400e845d0206028c024837d04da010c4ac826706ce00641b8835500f206ba00ec0030062002c1f18039002a0014051837d00d206c4060801d193a003c189400780061d1400583e3000e1cfc1e3400b80061d14018837b0015006600180390952013a005c00303da00e4003802f00160c646b7873b01e211040f980c306be0a8a005c03904da099c0058d3b060e3552005c00300720064018800703e601a40058925004e003c26e402780720d9c133826d009a003c231401981ca00e4018826d128205040078514800700e402c8003014a009a001c26d005e099c00180590096007400484631e4600646b982b10043088417540039b52000c010804b000e09b46d480031eea032402c803904ce11d41b887eb007203146d480070006014c1368f75006e01640348807107622a40e68867170e197c01c8b8705fe0c3416a8697086e1b6c24181e8800700e41bd8002806f36a42fa803700a2011413680590072099c001805b019211d41b38e3d06f6223c10d885c80b7025c01c403780b200e401b808904ce19647968697012d00de133826d0102190c2fa8059013236a401c8069100e20ec01b81e5069a016c0cc83670dfd0166017826d03f2084c00480f108c6031c237400b814600bc00582ba80a33df44514047801a0c4a018c02f00060002013c3bf0005001e02880070072005402480ef01ae00cc002804700b209ac1fd80c1074a32b40188b9919ce012c01340598072001c02480591e82025a02cc039002a0014023826d1a2e0fe4294828f06ce038a028c8fd00970d9c01cc02f000100c6017800115960d9c1248aba805b0afc01681eb024209b40088038805b09b41a2865704d226a40f7896f0e9e0cec0758233027100ae22483fc803f0144164826d00560b7407a802d0112009c0258005000e0fec23b886b003e00c2020c05904da010202cc26d00f5015e121800f0001014616e88fc80731d2c0b540218042223201bc533115100b607a808b11f9008e07a88ab11f9007e0c38350802f0fcc1bd899e800f0b241b3802d04860b24003801f0242058c0928023061234ec2ea84ff003a098412c827702aa005c2e480948047355401b8544803f0b2401c82c9003e02fc12c8022803f0b2400a803509fe32b4028823508a2041422b801f00121c5a028c0ff05a239d439981ef02c1007e7c98dab1aa9001e01682c9002a090c01a8ba712be2b1c02b82a708a217e402c805f08ae01440d1812f046a03ec00f83af06f611a446888d70656001c46e80d904e5007e1c0801f11bd014600a805f006a006c3a280510702019436f805c80a3006c22b8243075e0dbc02840598592005402c805f88ae185a02cc24305922e9c4af85f900ae00541b8800f001a346c1828f070a4208d446f4057859200e600a805e805b090c164802d00722e9c1b3807e807309a41b380091aa900b61218213023e090c07a82c9005a2b1c004803908c6006613782371d02006201cc057005600e468d8009004e14ac1f2805900bf001447e40598dbe1c5a016c2c900470dc41b7829d00120c6c6aa85630121005e34583f71275003e1b380098ca60b241868009001e07e4023845700d5003e164800f1a360ebc2888009061a011c1378dc111fa14440c6400f85920c340048451006a173c183844519d6003c2858269028a0dbc1f2804700b211ba007c2c90012346c001830d005a09bc0238dc1002d0026164800f0006017c0fe85d3061a0c1c329801d00c209a41b780230d16026c004806f01c208b407a40618592003c001805f048624ec78c851706de008c13780cb006602c408e81b6801f017c16482430b9e0c1c2e98511075e003c03082671a7601b44118f3f039d01b600780610ca607e4072826703fa185c18683071a2e3d0403880e106f60a6c09b829318fd018618e81ef013d003e0fe8617061a0c1c22281bb00c209bc6e0800f11f90186329801d04ce01ca02fc2c90486173c18385d30ca6007402f8511075e098c03082671a7601b4039c0191ade0424237406d83f2099c68d830d060e11141fd803301ca11241cb8967095211e412980e1012e04dc1498ba680c3017c1d7851105920c1c222806107f600cc2cc88ab089206a4042826f091615a2030c2c90ba6017c1d785111a36173c18683070ca609bc6e0806101c211bc12e833880c3260447e405f84d6008e164800304860c342e984450ca60dbc0fb80f9022211bc01180df1ac9017600e803508a2258c23582f306e901460dd812900a1015e07a8e8111f9012e01980b480570b2400ac0150616012c2e98f070ba6012c6b4802b0ba6012c00a80690022118c0a6402b8ba6012c28d85d300960054015830b1ad100ae02581b91a460054034804b0ba621142318f070a2a13ec27e837b09aa015c015859d1bfa06e46aa85e5074a052c22d8d7b00ba0a5463f8ba503222b2202ec2f900ea0bba02bc011011d012e00680159a36012c133804b0ba609b4231801506ce013605d8e810c61012e00a8367011a174c174858300960ab402682ff04d2))) (q (ReplayFast.packedGroup 4 0x4600182c9006a00041b7801103fe00341b38269022604ba008c2c9000633ac288804706de001428685630aca00ec0ec81dd04be00dc1b3825b02a50026000803e8007000c164800d0486084c004801f0052144402f8007800218c2001c00906fa0ebc28885650ac60b2400a8dc50096011c003800308ce11a41b38633009e0b02001c2c90012143400a84490092003416480090a220ebc6e280470ac61594025801f005200741218015000a00041b3805b0c6212040cb800300ba054402a803d00b1002600f82c9000a0144007841e800b0004198849305910006000804100020014016837b0021001605580018002005400f800900521434288800d04d2346c1bd83670066001400c8013006202ea009c0470dbe25ec02183e4801300041b382690012007c00080151ae634ec012801305a2014c0548d1b01c20112004c269042600247d68e811a36000400682b100423d7c0264021842600241348fad1d02008202fc3d70061017608687f707aa0284598404f828e013a02dc35901cd013e0e8804e80530b242888367083e1f8c041802908dd000e00180668047000c011405980061fc2029c00300c5014600180d0800f001c06e4029800600a2027c00701ed012e00382f48093001c06a4045800608b2021c00701f900e6001818c806f) (q (ReplayFast.packedGroup 2 0xe2002c0010a35000e005800180020dec001400185920d9c003826906ce00042378659001a015c6898003105e3eb420f802f0056119a001cd1b0006115c0018011024a001400f8ceb074a1434228801b05920054024812b002e002408680e9056600a400e8243015209a417f8abf004e239c1a6807700b1) (ReplayFast.packedGroup 1 0x71a3600141d780010005001e164800506ce0dec1be80228003370400040058592003c00240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22714 : (runProg 6 (evenMask 217) (s22714,get4 s22714 0) p22714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h82 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u98 Z2570 98) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4928 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z6507 u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R Z7610 u118 118),Z1978,Z1978⟩,Z3200⟩,⟨⟨(R u1 Z201 1),(R (R Z5254 u48 48) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,Z6732,Z1283,Z1283⟩,⟨Z2318,(R Z7829 u104 104),Z2318,Z2318⟩,Z3432⟩,⟨⟨(R u65 Z446 65),Z5701,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1423,Z6973,Z1423,Z1423⟩,(R u113 Z2632 113),Z3730⟩,⟨⟨(R u79 Z648 79),(R Z6075 u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z7331,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,Z2961,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5025 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z973 18),Z6588,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2043,(R (R Z7671 u104 104) u118 118),Z2043,Z2043⟩,(R u63 Z3238 63)⟩,⟨⟨(R u22 Z267 22),(R (R Z5299 u48 48) u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u18 Z1305 18),(R Z6788 u108 108),(R u18 Z1305 18),(R u18 Z1305 18)⟩,(R (R Z2370 u42 42) u48 48),Z3493⟩,⟨⟨(R u106 Z498 106),(R Z5792 u48 48),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1480,(R Z7011 u108 108),Z1480,Z1480⟩,(R u49 Z2707 49),Z3830⟩,⟨⟨Z705,Z6148,Z705,Z705⟩,⟨(R Z1815 u97 97),Z7376,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3018,Z4502⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5128,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z6636 u104 104) u108 108),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u106 Z2116 106),(R Z7721 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z320 15),(R Z5517 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1339 u82 82),(R Z6837 u118 118),(R Z1339 u82 82),(R Z1339 u82 82)⟩,Z2401,Z3579⟩,⟨⟨(R u79 Z551 79),Z5855,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,(R Z7080 u118 118),Z1507,Z1507⟩,(R u63 Z2826 63),Z3874⟩,⟨⟨(R u15 Z728 15),Z6292,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R Z7427 u104 104),Z1896,Z1896⟩,(R Z3092 u52 52),(R Z4764 u48 48)⟩⟩,⟨⟨⟨Z164,(R Z5223 u84 84),Z164,Z164⟩,⟨(R u88 Z1162 88),(R (R Z6684 u108 108) u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,(R Z7796 u118 118),Z2212,Z2212⟩,Z3324⟩,⟨⟨(R Z378 u24 24),Z5585,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1389 u95 95),Z6923,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u49 (R Z2524 u17 17) 49),Z3690⟩,⟨⟨Z602,Z5995,Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7126 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2885 u24 24) u52 52),(R Z4122 u84 84)⟩,⟨⟨(R u79 Z755 79),(R Z6432 u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1923 u97 97),(R Z7474 u108 108),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3151 127),Z4863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4934 u84 84),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z917,Z6520,Z917,Z917⟩,⟨Z2019,(R (R Z7625 u108 108) u118 118),Z2019,Z2019⟩,Z3215⟩,⟨⟨(R u65 Z226 65),(R Z5275 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,(R Z6743 u108 108),Z1288,Z1288⟩,⟨Z2341,(R (R Z7848 u108 108) u118 118),Z2341,Z2341⟩,Z3439⟩,⟨⟨(R u65 Z452 65),Z5762,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1430,(R Z6980 u118 118),Z1430,Z1430⟩,(R u113 Z2636 113),Z3746⟩,⟨⟨Z669,Z6087,Z669,Z669⟩,⟨Z1788,(R Z7338 u108 108),Z1788,Z1788⟩,(R Z2989 u42 42),Z4370⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5045,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1023,(R Z6603 u104 104),Z1023,Z1023⟩,⟨(R Z2052 u48 48),(R Z7681 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u63 Z3247 63)⟩,⟨⟨Z284,(R (R Z5309 u48 48) u84 84),Z284,Z284⟩,⟨Z1315,(R Z6816 u118 118),Z1315,Z1315⟩,(R u106 Z2381 106),Z3508⟩,⟨⟨(R u106 Z503 106),(R Z5807 u48 48),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,(R Z7018 u104 104),Z1490,Z1490⟩,(R u113 Z2743 113),Z3847⟩,⟨⟨Z712,(R Z6164 u118 118),Z712,Z712⟩,⟨Z1825,(R Z7382 u104 104),Z1825,Z1825⟩,(R u127 Z3045 127),Z4610⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5156,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R (R Z6648 u104 104) u118 118),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z7728 u118 118),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z335 79),(R Z5547 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,(R Z6865 u104 104),Z1356,Z1356⟩,(R u127 (R u79 Z2437 79) 127),Z3620⟩,⟨⟨Z562,Z5862,Z562,Z562⟩,⟨(R u22 Z1518 22),Z7106,(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u127 Z2841 127),Z3880⟩,⟨⟨(R u15 Z737 15),Z6320,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1901,(R Z7437 u104 104),Z1901,Z1901⟩,(R Z3096 u52 52),(R Z4782 u84 84)⟩⟩,⟨⟨⟨Z172,(R Z5232 u84 84),Z172,Z172⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z6696 u118 118),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2237 u108 108),(R Z7806 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3355⟩,⟨⟨Z390,(R Z5628 u48 48),Z390,Z390⟩,⟨Z1394,Z6934,Z1394,Z1394⟩,(R u113 Z2534 113),Z3697⟩,⟨⟨(R Z613 u108 108),(R Z6004 u104 104),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1645 96),(R Z7154 u104 104),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2920 49),(R Z4174 u48 48)⟩,⟨⟨(R u15 Z763 15),Z6447,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1928,Z7485,Z1928,Z1928⟩,(R u127 Z3162 127),(R Z4890 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4969,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u17 17),Z6532,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2028 u104 104),(R Z7632 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u65 Z237 65),(R Z5283 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1293 18),Z6764,(R u18 Z1293 18),(R u18 Z1293 18)⟩,Z2345,Z3458⟩,⟨⟨(R Z483 u42 42),(R Z5775 u48 48),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 Z1439 96),(R Z6985 u104 104),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u116 Z2690 116),Z3771⟩,⟨⟨Z690,Z6108,Z690,Z690⟩,⟨Z1798,(R Z7346 u104 104),Z1798,Z1798⟩,Z2995,(R Z4406 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5053 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1069,(R Z6612 u108 108),Z1069,Z1069⟩,⟨(R Z2105 u42 42),(R Z7700 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z294 u86 86),Z5430,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1324,(R Z6824 u108 108),Z1324,Z1324⟩,(R u106 Z2387 106),Z3536⟩,⟨⟨(R u15 Z518 15),(R Z5813 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u95 95),(R Z7032 u118 118),(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2767,Z3859⟩,⟨⟨Z717,Z6248,Z717,Z717⟩,⟨(R u98 Z1848 98),Z7411,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u127 Z3056 127),(R Z4710 u48 48)⟩⟩,⟨⟨⟨Z139,Z5181,Z139,Z139⟩,⟨(R Z1150 u24 24),(R Z6656 u108 108),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7774 u118 118),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z344 79),Z5558,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z6876 u108 108) u118 118),Z1369,Z1369⟩,(R (R Z2501 u104 104) u108 108),Z3647⟩,⟨⟨Z580,(R Z5869 u48 48),Z580,Z580⟩,⟨(R u96 Z1529 96),(R Z7116 u118 118),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u127 Z2850 127),(R Z3982 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z6344 u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z7443,Z1911,Z1911⟩,(R u116 Z3108 116),Z4816⟩⟩,⟨⟨⟨Z185,(R Z5239 u84 84),Z185,Z185⟩,⟨Z1235,(R Z6712 u118 118),Z1235,Z1235⟩,⟨Z2250,(R Z7817 u118 118),Z2250,Z2250⟩,Z3395⟩,⟨⟨(R Z401 u104 104),(R Z5649 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1402,(R Z6939 u104 104),Z1402,Z1402⟩,(R u49 (R u18 Z2548 18) 49),Z3704⟩,⟨⟨(R Z617 u108 108),(R Z6012 u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z7166 u108 108),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2943 113),(R Z4198 u84 84)⟩,⟨⟨(R u79 Z788 79),(R Z6468 u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1939,(R Z7576 u118 118),Z1939,Z1939⟩,(R u127 Z3166 127),(R Z4900 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),Z6579,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2036,Z7642,Z2036,Z2036⟩,(R Z3229 u118 118)⟩,⟨⟨Z247,(R Z5289 u84 84),Z247,Z247⟩,⟨(R u18 Z1299 18),(R Z6777 u118 118),(R u18 Z1299 18),(R u18 Z1299 18)⟩,Z2357,Z3467⟩,⟨⟨(R u106 Z492 106),(R Z5784 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,Z6991,Z1470,Z1470⟩,(R u116 (R (R Z2697 u84 84) u114 114) 116),Z3826⟩,⟨⟨Z695,Z6136,Z695,Z695⟩,⟨Z1809,(R Z7363 u104 104),Z1809,Z1809⟩,Z3004,(R Z4454 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5065 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z6628,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2110 106),(R (R Z7713 u104 104) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z298 u86 86),(R Z5484 u48 48),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1333,Z6830,Z1333,Z1333⟩,(R u106 Z2391 106),Z3560⟩,⟨⟨(R u79 Z543 79),(R Z5832 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1499 u95 95),Z7070,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2774,Z3864⟩,⟨⟨Z721,(R Z6276 u108 108),Z721,Z721⟩,⟨Z1873,(R Z7421 u118 118),Z1873,Z1873⟩,(R u127 Z3063 127),Z4737⟩⟩,⟨⟨⟨Z160,(R Z5189 u48 48),Z160,Z160⟩,⟨(R u88 Z1156 88),(R Z6668 u118 118),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2181 106),(R Z7785 u118 118),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z366,(R Z5577 u48 48),Z366,Z366⟩,⟨Z1376,Z6890,Z1376,Z1376⟩,(R (R Z2505 u104 104) u108 108),Z3665⟩,⟨⟨Z590,Z5960,Z590,Z590⟩,⟨(R u96 Z1538 96),(R Z7121 u104 104),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R (R Z2881 u24 24) u52 52),Z4050⟩,⟨⟨(R u79 Z748 79),Z6416,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u97 97),(R (R Z7469 u104 104) u108 108),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3124,Z4825⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5245 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1262,Z6720,Z1262,Z1262⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z7823 u104 104) u108 108),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3413⟩,⟨⟨(R u1 Z426 1),(R Z5676 u48 48),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,Z6959,Z1409,Z1409⟩,(R u116 (R u113 Z2621 113) 116),Z3725⟩,⟨⟨(R u15 Z634 15),Z6028,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7296,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2953 113),(R Z4218 u84 84)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6488 u118 118),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u98 Z1957 98),Z7584,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3195,Z4919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4929 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6512,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R (R Z7613 u104 104) u108 108),Z2001,Z2001⟩,Z3201⟩,⟨⟨(R u1 Z213 1),(R Z5268 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,Z6736,Z1285,Z1285⟩,⟨Z2329,(R (R Z7832 u104 104) u118 118),Z2329,Z2329⟩,Z3433⟩,⟨⟨(R u65 Z447 65),(R Z5757 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,Z6974,Z1424,Z1424⟩,(R u113 Z2633 113),Z3739⟩,⟨⟨(R u79 Z657 79),(R Z6076 u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,Z7332,Z1770,Z1770⟩,Z2965,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5030,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z978,(R Z6596 u118 118),Z978,Z978⟩,⟨Z2046,(R Z7672 u104 104),Z2046,Z2046⟩,(R u63 Z3241 63)⟩,⟨⟨Z275,(R (R Z5303 u48 48) u84 84),Z275,Z275⟩,⟨(R u18 Z1306 18),(R Z6791 u118 118),(R u18 Z1306 18),(R u18 Z1306 18)⟩,(R (R Z2371 u42 42) u48 48),Z3495⟩,⟨⟨(R u106 Z500 106),Z5802,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1481,Z7012,Z1481,Z1481⟩,(R u49 Z2719 49),Z3831⟩,⟨⟨Z706,(R Z6151 u108 108),Z706,Z706⟩,⟨(R Z1817 u97 97),(R (R Z7378 u104 104) u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u63 Z3024 63),Z4510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5151,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1085 22),(R Z6639 u104 104),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2119 106),Z7722,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z328 79),Z5520,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1340 u82 82),Z6838,(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R u63 (R u15 Z2417 15) 63),Z3589⟩,⟨⟨(R u79 Z555 79),(R Z5857 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1508 22),Z7096,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u127 Z2834 127),Z3875⟩,⟨⟨(R u15 Z730 15),Z6303,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R Z7429 u108 108),Z1897,Z1897⟩,(R Z3093 u52 52),(R Z4770 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5225 u84 84),Z165,Z165⟩,⟨Z1171,(R Z6687 u108 108),Z1171,Z1171⟩,⟨Z2229,(R (R Z7798 u104 104) u108 108),Z2229,Z2229⟩,Z3327⟩,⟨⟨(R Z379 u24 24),(R Z5613 u48 48),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1390 u95 95),Z6928,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2530 113),Z3691⟩,⟨⟨Z603,Z5996,Z603,Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7127,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u116 (R u88 Z2892 88) 116),Z4134⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6435,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1924,(R Z7479 u108 108),Z1924,Z1924⟩,(R u127 Z3152 127),(R Z4864 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4935 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z6527 u118 118),Z922,Z922⟩,⟨(R Z2024 u104 104),(R Z7626 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3216⟩,⟨⟨(R u65 Z227 65),(R Z5277 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,Z6744,Z1289,Z1289⟩,⟨Z2342,(R Z7851 u118 118),Z2342,Z2342⟩,Z3452⟩,⟨⟨Z455,Z5763,Z455,Z455⟩,⟨(R u96 Z1432 96),Z6981,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u116 Z2678 116),Z3756⟩,⟨⟨Z671,Z6088,Z671,Z671⟩,⟨Z1789,Z7339,Z1789,Z1789⟩,(R Z2990 u42 42),Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5047 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R Z6604 u104 104),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2054 u48 48),(R Z7683 u118 118),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u127 Z3248 127)⟩,⟨⟨Z286,(R Z5311 u84 84),Z286,Z286⟩,⟨Z1317,Z6817,Z1317,Z1317⟩,Z2384,Z3512⟩,⟨⟨(R u106 Z504 106),Z5808,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1491,(R (R Z7020 u104 104) u118 118),Z1491,Z1491⟩,(R u113 Z2744 113),Z3848⟩,⟨⟨Z714,Z6167,Z714,Z714⟩,⟨Z1827,(R (R Z7390 u108 108) u118 118),Z1827,Z1827⟩,(R u127 Z3049 127),(R Z4634 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5161 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z6651 u104 104),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u106 Z2168 106),Z7729,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z340 79),Z5550,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1363,(R (R Z6867 u104 104) u118 118),Z1363,Z1363⟩,(R u127 (R u79 Z2443 79) 127),Z3642⟩,⟨⟨Z565,(R Z5863 u48 48),Z565,Z565⟩,⟨Z1519,Z7107,Z1519,Z1519⟩,(R u127 Z2846 127),Z3881⟩,⟨⟨(R u15 Z738 15),(R Z6323 u104 104),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1905,(R Z7439 u108 108),Z1905,Z1905⟩,(R Z3097 u52 52),Z4799⟩⟩,⟨⟨⟨Z174,(R Z5234 u84 84),Z174,Z174⟩,⟨(R u88 Z1218 88),Z6699,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2238 u108 108),(R (R Z7810 u108 108) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3359⟩,⟨⟨(R u88 Z391 88),(R Z5639 u48 48),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1396,Z6935,Z1396,Z1396⟩,(R u113 Z2538 113),Z3699⟩,⟨⟨(R Z614 u108 108),Z6007,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z7156 u104 104) u118 118),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u49 Z2921 49),Z4178⟩,⟨⟨(R u79 Z785 79),Z6448,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1932,Z7567,Z1932,Z1932⟩,(R u127 Z3163 127),(R Z4894 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4975 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z6572,Z961,Z961⟩,⟨Z2031,(R Z7636 u104 104),Z2031,Z2031⟩,Z3226⟩,⟨⟨(R u65 Z238 65),(R Z5284 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,Z6768,Z1295,Z1295⟩,Z2347,Z3462⟩,⟨⟨(R Z484 u42 42),(R Z5779 u48 48),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1444 u84 84),Z6986,(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u116 (R Z2694 u114 114) 116),Z3813⟩,⟨⟨Z691,Z6120,Z691,Z691⟩,⟨Z1799,(R Z7348 u108 108),Z1799,Z1799⟩,(R u106 Z2997 106),Z4418⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5059 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1070 u86 86),Z6616,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2107 u42 42),(R Z7703 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨Z295,(R Z5469 u48 48),Z295,Z295⟩,⟨Z1326,Z6825,Z1326,Z1326⟩,Z2388,Z3540⟩,⟨⟨(R u15 Z519 15),Z5823,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u95 95),Z7033,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u22 Z2768 22),Z3861⟩,⟨⟨Z718,Z6252,Z718,Z718⟩,⟨(R u116 Z1854 116),Z7412,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u127 Z3057 127),(R Z4718 u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5183 u48 48),Z141,Z141⟩,⟨(R Z1151 u24 24),Z6659,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2172 106),(R Z7778 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z346 79),(R Z5562 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z6877 u108 108),Z1370,Z1370⟩,(R (R Z2502 u104 104) u108 108),Z3651⟩,⟨⟨Z581,(R Z5870 u48 48),Z581,Z581⟩,⟨(R u96 Z1530 96),Z7117,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u127 Z2852 127),Z3994⟩,⟨⟨(R u79 Z744 79),Z6348,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,(R Z7459 u118 118),Z1912,Z1912⟩,(R u116 Z3112 116),Z4817⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5241 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1236,Z6715,Z1236,Z1236⟩,⟨Z2251,(R Z7819 u104 104),Z2251,Z2251⟩,Z3397⟩,⟨⟨Z406,(R Z5668 u48 48),Z406,Z406⟩,⟨Z1403,Z6940,Z1403,Z1403⟩,(R u49 (R u18 Z2550 18) 49),Z3706⟩,⟨⟨Z618,Z6016,Z618,Z618⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z7168 u118 118),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u113 Z2946 113),(R Z4202 u84 84)⟩,⟨⟨(R u79 Z789 79),Z6472,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1940,Z7577,Z1940,Z1940⟩,Z3175,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5012,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z6580,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2037,(R Z7658 u118 118),Z2037,Z2037⟩,(R u63 Z3233 63)⟩,⟨⟨(R u22 Z261 22),(R Z5290 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1301,Z6781,Z1301,Z1301⟩,Z2358,Z3488⟩,⟨⟨(R u106 Z495 106),(R Z5785 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1471,(R Z7002 u104 104),Z1471,Z1471⟩,(R u116 (R (R Z2699 u84 84) u114 114) 116),Z3827⟩,⟨⟨Z696,(R Z6143 u104 104),Z696,Z696⟩,⟨(R Z1812 u97 97),(R Z7368 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u106 Z3007 106),Z4458⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5069 u48 48) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R Z6631 u104 104),Z1075,Z1075⟩,⟨(R u106 Z2112 106),(R Z7714 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z299 u86 86),(R Z5495 u48 48),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1335 u82 82),(R Z6832 u104 104),(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R u106 Z2392 106),Z3572⟩,⟨⟨(R u79 Z544 79),(R Z5833 u48 48),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,Z7071,Z1500,Z1500⟩,Z2806,Z3866⟩,⟨⟨Z722,Z6280,Z722,Z722⟩,⟨Z1892,Z7422,Z1892,Z1892⟩,Z3068,Z4742⟩⟩,⟨⟨⟨Z161,(R Z5214 u84 84),Z161,Z161⟩,⟨(R u88 Z1158 88),Z6671,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z7787 u108 108),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3317⟩,⟨⟨(R Z374 u24 24),(R Z5581 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1377,(R Z6899 u118 118),Z1377,Z1377⟩,(R u49 Z2511 49),Z3666⟩,⟨⟨Z593,Z5968,Z593,Z593⟩,⟨(R u96 Z1539 96),Z7122,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R (R Z2882 u24 24) u52 52),(R Z4054 u84 84)⟩,⟨⟨(R u79 Z750 79),Z6420,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u97 97),(R Z7470 u104 104),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u63 Z3127 63),(R Z4834 u48 48)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5246 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1264,(R Z6726 u108 108),Z1264,Z1264⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R (R Z7825 u104 104) u108 108) u118 118),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3417⟩,⟨⟨(R u65 Z434 65),Z5679,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z6967,Z1410,Z1410⟩,(R u116 (R u113 Z2622 113) 116),Z3726⟩,⟨⟨(R u79 Z645 79),Z6052,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z7298,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u113 Z2955 113),(R Z4230 u84 84)⟩,⟨⟨(R u79 Z793 79),Z6491,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u98 Z1968 98),(R Z7586 u118 118),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3196,(R Z4923 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4931 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z6516 u108 108),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z2015,(R Z7617 u104 104),Z2015,Z2015⟩,Z3209⟩,⟨⟨(R u65 Z221 65),(R Z5269 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,Z6737,Z1286,Z1286⟩,⟨Z2338,(R Z7842 u118 118),Z2338,Z2338⟩,Z3434⟩,⟨⟨(R u65 Z449 65),Z5758,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1426 96),(R Z6975 u104 104),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u113 Z2634 113),Z3742⟩,⟨⟨(R u79 Z659 79),Z6080,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,Z7334,Z1786,Z1786⟩,Z2978,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5032 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z984 18),Z6599,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2049,(R Z7676 u118 118),Z2049,Z2049⟩,(R u63 Z3242 63)⟩,⟨⟨Z277,(R (R Z5307 u48 48) u84 84),Z277,Z277⟩,⟨Z1307,Z6806,Z1307,Z1307⟩,(R u106 Z2379 106),Z3496⟩,⟨⟨(R u106 Z501 106),(R Z5803 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1482,(R Z7016 u104 104),Z1482,Z1482⟩,(R u113 Z2738 113),Z3832⟩,⟨⟨Z708,(R Z6152 u108 108),Z708,Z708⟩,⟨Z1818,(R Z7379 u104 104),Z1818,Z1818⟩,(R u63 Z3025 63),(R Z4574 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5153 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1086 22),(R Z6640 u104 104),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2121,(R (R Z7725 u108 108) u118 118),Z2121,Z2121⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z331 79),Z5522,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z6854 u118 118),Z1341,Z1341⟩,(R u63 (R u15 Z2420 15) 63),Z3591⟩,⟨⟨(R u79 Z556 79),(R Z5858 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1509 22),(R Z7100 u104 104),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u127 Z2837 127),Z3878⟩,⟨⟨(R u15 Z731 15),Z6304,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1899,(R Z7432 u118 118),Z1899,Z1899⟩,Z3094,(R Z4775 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z5227 u84 84),Z166,Z166⟩,⟨(R Z1181 u95 95),(R Z6688 u108 108),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2235,(R (R Z7801 u104 104) u118 118),Z2235,Z2235⟩,Z3351⟩,⟨⟨(R u88 Z382 88),Z5614,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1392 u95 95),(R Z6930 u118 118),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2531 113),Z3692⟩,⟨⟨Z605,Z6000,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7150 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u116 (R u88 Z2903 88) 116),Z4138⟩,⟨⟨(R u15 Z759 15),Z6436,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1926,(R (R Z7481 u108 108) u118 118),Z1926,Z1926⟩,(R u127 Z3153 127),(R Z4872 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4936 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,(R Z6528 u118 118),Z925,Z925⟩,⟨(R Z2025 u104 104),(R Z7628 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3222⟩,⟨⟨(R u65 Z232 65),(R (R Z5281 u48 48) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1290 18),(R Z6746 u118 118),(R u18 Z1290 18),(R u18 Z1290 18)⟩,Z2343,Z3455⟩,⟨⟨Z459,(R Z5764 u48 48),Z459,Z459⟩,⟨(R u96 Z1433 96),Z6983,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u116 Z2679 116),Z3763⟩,⟨⟨Z688,(R Z6096 u118 118),Z688,Z688⟩,⟨Z1796,(R Z7341 u118 118),Z1796,Z1796⟩,(R Z2991 u42 42),Z4398⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5051 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1032 22),Z6608,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2083,(R Z7687 u118 118),Z2083,Z2083⟩,(R u127 Z3249 127)⟩,⟨⟨Z288,Z5421,Z288,Z288⟩,⟨Z1318,Z6818,Z1318,Z1318⟩,(R u106 Z2385 106),Z3515⟩,⟨⟨(R u106 Z505 106),(R Z5811 u48 48),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1492,(R (R Z7029 u108 108) u118 118),Z1492,Z1492⟩,(R u113 Z2745 113),Z3854⟩,⟨⟨Z715,Z6168,Z715,Z715⟩,⟨Z1836,(R Z7391 u108 108),Z1836,Z1836⟩,(R u127 Z3050 127),(R Z4678 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5168 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z6652 u104 104),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2169 106),(R Z7732 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z341 79),(R Z5555 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z6868 u104 104),Z1364,Z1364⟩,(R u127 (R u79 Z2446 79) 127),Z3644⟩,⟨⟨Z574,(R Z5864 u48 48),Z574,Z574⟩,⟨(R u22 Z1520 22),(R Z7111 u104 104),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u127 Z2847 127),Z3882⟩,⟨⟨(R u15 Z741 15),Z6328,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1906,Z7440,Z1906,Z1906⟩,(R u116 Z3099 116),(R Z4809 u48 48)⟩⟩,⟨⟨⟨Z176,(R Z5237 u84 84),Z176,Z176⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6700,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2240 u108 108),(R Z7811 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3392⟩,⟨⟨(R u88 Z393 88),(R Z5643 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,Z6937,Z1397,Z1397⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3701⟩,⟨⟨(R Z615 u108 108),Z6008,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z7157 u104 104),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u49 Z2932 49),Z4182⟩,⟨⟨(R u79 Z786 79),Z6452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R Z7571 u104 104),Z1934,Z1934⟩,(R u127 Z3164 127),(R Z4898 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z963,(R Z6575 u104 104),Z963,Z963⟩,⟨Z2033,(R Z7638 u108 108),Z2033,Z2033⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z239 65),(R Z5287 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1296 18),(R Z6772 u104 104),(R u18 Z1296 18),(R u18 Z1296 18)⟩,Z2348,Z3463⟩,⟨⟨Z486,Z5780,Z486,Z486⟩,⟨Z1447,(R Z6987 u108 108),Z1447,Z1447⟩,(R u116 (R (R Z2695 u84 84) u114 114) 116),Z3814⟩,⟨⟨Z692,Z6124,Z692,Z692⟩,⟨Z1800,Z7349,Z1800,Z1800⟩,(R u106 Z3001 106),Z4422⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5061 u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1071 u86 86),(R Z6624 u118 118),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2108 u42 42),Z7711,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z296 u86 86),Z5470,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1327,(R Z6827 u118 118),Z1327,Z1327⟩,Z2389,Z3542⟩,⟨⟨(R u15 Z531 15),(R Z5824 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u95 95),(R Z7036 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u22 Z2769 22),Z3862⟩,⟨⟨Z719,Z6260,Z719,Z719⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z7416 u104 104),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u127 Z3061 127),(R Z4719 u48 48)⟩⟩,⟨⟨⟨Z158,(R Z5187 u48 48),Z158,Z158⟩,⟨(R Z1153 u24 24),Z6660,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z7780 u104 104) u118 118),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u127 Z3298 127)⟩,⟨⟨Z349,(R Z5573 u48 48),Z349,Z349⟩,⟨Z1371,Z6880,Z1371,Z1371⟩,(R Z2503 u108 108),Z3661⟩,⟨⟨Z585,(R Z5871 u48 48),Z585,Z585⟩,⟨Z1532,Z7119,Z1532,Z1532⟩,Z2855,Z3998⟩,⟨⟨(R u79 Z746 79),Z6404,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,Z7460,Z1913,Z1913⟩,(R u116 Z3115 116),Z4820⟩⟩,⟨⟨⟨Z189,(R (R Z5243 u48 48) u84 84),Z189,Z189⟩,⟨(R Z1259 u17 17),Z6716,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2252,(R (R Z7821 u104 104) u118 118),Z2252,Z2252⟩,Z3399⟩,⟨⟨(R u1 Z414 1),Z5669,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z6941 u108 108),Z1404,Z1404⟩,Z2594,Z3719⟩,⟨⟨(R u15 Z621 15),(R Z6024 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7172 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2947 113),(R Z4206 u84 84)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z6476 u108 108),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1944,(R Z7581 u104 104),Z1944,Z1944⟩,Z3177,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5013,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z6583 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2040,(R Z7665 u118 118),Z2040,Z2040⟩,(R u63 Z3234 63)⟩,⟨⟨Z262,(R Z5291 u84 84),Z262,Z262⟩,⟨(R u18 Z1302 18),Z6782,(R u18 Z1302 18),(R u18 Z1302 18)⟩,Z2368,Z3489⟩,⟨⟨Z496,Z5787,Z496,Z496⟩,⟨Z1478,(R Z7007 u118 118),Z1478,Z1478⟩,Z2700,Z3828⟩,⟨⟨Z697,(R Z6144 u104 104),Z697,Z697⟩,⟨(R Z1813 u97 97),Z7369,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u106 Z3010 106),Z4466⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5102,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z6632 u104 104),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u106 Z2113 106),(R (R Z7716 u104 104) u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z308 15),Z5511,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1336 u82 82),(R Z6834 u108 108),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u106 Z2393 106),Z3575⟩,⟨⟨(R u79 Z545 79),(R Z5834 u48 48),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1505 22),(R Z7075 u104 104),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u63 Z2814 63),Z3868⟩,⟨⟨Z723,(R Z6288 u118 118),Z723,Z723⟩,⟨Z1893,Z7423,Z1893,Z1893⟩,Z3071,(R Z4747 u48 48)⟩⟩,⟨⟨⟨Z162,(R (R Z5218 u48 48) u84 84),Z162,Z162⟩,⟨(R u88 Z1159 88),Z6672,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z7789 u108 108) u118 118),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3318⟩,⟨⟨(R Z376 u24 24),(R Z5582 u48 48),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1382,Z6917,Z1382,Z1382⟩,(R u49 Z2515 49),Z3686⟩,⟨⟨Z594,Z5980,Z594,Z594⟩,⟨(R u96 Z1542 96),(R Z7123 u108 108),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R Z2883 u24 24),Z4066⟩,⟨⟨(R u79 Z751 79),(R Z6424 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u97 97),(R (R Z7472 u104 104) u118 118),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u63 Z3128 63),Z4859⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5249 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1271,Z6727,Z1271,Z1271⟩,⟨(R Z2267 u48 48),(R (R Z7826 u104 104) u108 108),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3418⟩,⟨⟨(R u65 Z437 65),(R Z5694 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,Z6970,Z1414,Z1414⟩,(R u116 (R u113 Z2623 113) 116),Z3727⟩,⟨⟨(R u79 Z646 79),Z6056,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z7302 u108 108),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u113 Z2956 113),(R Z4234 u84 84)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6492,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7587,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3197,(R Z4924 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4933 u48 48) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 (R Z888 u17 17) 18),Z6519,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2016,Z7622,Z2016,Z2016⟩,Z3210⟩,⟨⟨(R u65 Z225 65),(R (R Z5273 u48 48) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z6741 u104 104),Z1287,Z1287⟩,⟨Z2340,(R Z7845 u108 108),Z2340,Z2340⟩,Z3437⟩,⟨⟨(R u65 Z450 65),Z5760,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1427 96),(R Z6977 u108 108),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u113 Z2635 113),Z3745⟩,⟨⟨(R u79 Z660 79),(R Z6084 u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,(R Z7336 u104 104),Z1787,Z1787⟩,(R Z2986 u42 42),(R Z4354 u48 48)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5043 u48 48),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z995 u24 24) u52 52),Z6600,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z2051 u48 48),(R (R Z7680 u108 108) u118 118),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u63 Z3244 63)⟩,⟨⟨Z282,(R (R Z5308 u48 48) u84 84),Z282,Z282⟩,⟨(R u18 Z1308 18),(R Z6813 u108 108),(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u106 Z2380 106),Z3498⟩,⟨⟨Z502,Z5806,Z502,Z502⟩,⟨Z1483,(R (R Z7017 u104 104) u108 108),Z1483,Z1483⟩,(R u113 Z2739 113),Z3842⟩,⟨⟨Z711,Z6156,Z711,Z711⟩,⟨Z1823,(R (R Z7381 u104 104) u118 118),Z1823,Z1823⟩,(R u63 Z3037 63),(R Z4606 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5155,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R (R Z6647 u104 104) u118 118),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R Z2135 u97 97),(R Z7726 u108 108),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z334 79),(R Z5528 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R (R Z6864 u104 104) u108 108),Z1343,Z1343⟩,(R u63 (R u15 Z2421 15) 63),Z3613⟩,⟨⟨(R u79 Z557 79),(R Z5859 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1517 22),(R Z7102 u108 108),(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u127 Z2840 127),Z3879⟩,⟨⟨(R u15 Z732 15),Z6316,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,Z7433,Z1900,Z1900⟩,(R Z3095 u52 52),(R (R Z4780 u48 48) u84 84)⟩⟩,⟨⟨⟨Z167,(R (R Z5231 u48 48) u84 84),Z167,Z167⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z6695 u118 118),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2236 u108 108),(R Z7802 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3352⟩,⟨⟨(R u88 Z385 88),(R Z5621 u48 48),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1393 u95 95),Z6933,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2533 113),Z3696⟩,⟨⟨Z608,(R Z6003 u104 104),Z608,Z608⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z7153 u104 104) u108 108),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,Z2912,Z4142⟩,⟨⟨(R u15 Z760 15),(R Z6444 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1927,(R Z7484 u118 118),Z1927,Z1927⟩,(R u127 Z3154 127),(R Z4879 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4966,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z6531,Z926,Z926⟩,⟨(R Z2027 u104 104),Z7629,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u65 Z233 65),(R Z5282 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z6747,Z1292,Z1292⟩,Z2344,Z3456⟩,⟨⟨Z471,Z5765,Z471,Z471⟩,⟨Z1436,Z6984,Z1436,Z1436⟩,(R u116 Z2681 116),Z3765⟩,⟨⟨Z689,Z6099,Z689,Z689⟩,⟨Z1797,Z7342,Z1797,Z1797⟩,(R u106 Z2994 106),Z4402⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5052 u48 48),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1065,(R Z6611 u108 108),Z1065,Z1065⟩,⟨(R Z2104 u42 42),(R Z7698 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3250 127)⟩,⟨⟨Z291,(R Z5427 u48 48),Z291,Z291⟩,⟨Z1320,(R Z6822 u104 104),Z1320,Z1320⟩,(R u106 Z2386 106),Z3531⟩,⟨⟨Z506,(R Z5812 u48 48),Z506,Z506⟩,⟨Z1493,(R Z7030 u108 108),Z1493,Z1493⟩,(R Z2750 u118 118),Z3858⟩,⟨⟨Z716,Z6235,Z716,Z716⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z7397 u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u127 Z3051 127),(R Z4694 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5179 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,(R Z6655 u108 108),Z1129,Z1129⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7771 u108 108),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z343 79),Z5556,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z6872 u118 118),Z1366,Z1366⟩,(R u127 (R u79 Z2447 79) 127),Z3645⟩,⟨⟨Z579,(R Z5865 u48 48),Z579,Z579⟩,⟨(R u96 Z1527 96),(R Z7113 u108 108),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u127 Z2849 127),Z3886⟩,⟨⟨(R u79 Z742 79),Z6336,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1907,(R Z7442 u118 118),Z1907,Z1907⟩,(R u116 Z3106 116),Z4813⟩⟩,⟨⟨⟨Z178,(R Z5238 u84 84),Z178,Z178⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6711 u118 118),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2241,(R Z7813 u118 118),Z2241,Z2241⟩,Z3394⟩,⟨⟨(R u88 Z396 88),(R Z5647 u48 48),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,Z6938,Z1398,Z1398⟩,(R u49 Z2546 49),Z3703⟩,⟨⟨(R Z616 u108 108),(R Z6011 u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z7165 u108 108) u118 118),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u113 Z2940 113),Z4186⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6460,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1938,(R Z7573 u108 108),Z1938,Z1938⟩,(R u127 Z3165 127),(R Z4899 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4987 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z6576 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2034,(R Z7641 u118 118),Z2034,Z2034⟩,(R Z3228 u118 118)⟩,⟨⟨Z244,(R (R Z5288 u48 48) u84 84),Z244,Z244⟩,⟨(R u18 Z1297 18),(R Z6774 u108 108),(R u18 Z1297 18),(R u18 Z1297 18)⟩,Z2356,Z3464⟩,⟨⟨(R u106 Z489 106),(R Z5783 u48 48),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1468,(R Z6990 u118 118),Z1468,Z1468⟩,(R u116 (R (R Z2696 u84 84) u114 114) 116),Z3823⟩,⟨⟨Z694,Z6128,Z694,Z694⟩,⟨Z1808,(R Z7351 u118 118),Z1808,Z1808⟩,(R u106 Z3003 106),Z4450⟩⟩,⟨⟨⟨Z88,(R Z5064 u84 84),Z88,Z88⟩,⟨(R Z1072 u86 86),Z6627,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,(R Z7712 u104 104),Z2109,Z2109⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z297 u86 86),(R Z5477 u48 48),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1330,Z6828,Z1330,Z1330⟩,Z2390,Z3553⟩,⟨⟨(R u79 Z539 79),(R Z5828 u48 48),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1497 u95 95),Z7057,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u22 Z2773 22),Z3863⟩,⟨⟨Z720,Z6272,Z720,Z720⟩,⟨Z1871,(R Z7418 u108 108),Z1871,Z1871⟩,(R u127 Z3062 127),Z4726⟩⟩,⟨⟨⟨Z159,(R Z5188 u48 48),Z159,Z159⟩,⟨(R Z1154 u24 24),(R Z6667 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z7782 u108 108),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z353,Z5576,Z353,Z353⟩,⟨Z1375,(R Z6883 u118 118),Z1375,Z1375⟩,(R Z2504 u104 104),Z3663⟩,⟨⟨Z588,Z5959,Z588,Z588⟩,⟨Z1536,Z7120,Z1536,Z1536⟩,Z2859,(R Z4034 u48 48)⟩,⟨⟨(R u79 Z747 79),Z6408,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,(R Z7463 u108 108),Z1917,Z1917⟩,(R Z3120 u108 108),(R Z4822 u48 48)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5244 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1260 u17 17),Z6719,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2262,(R Z7822 u104 104),Z2262,Z2262⟩,Z3412⟩,⟨⟨(R u1 Z415 1),Z5671,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R Z6944 u118 118),Z1408,Z1408⟩,(R u49 Z2610 49),Z3724⟩,⟨⟨(R u15 Z622 15),Z6027,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7295,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2952 113),(R Z4214 u84 84)⟩,⟨⟨(R u79 Z791 79),Z6480,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u98 Z1955 98),(R Z7583 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3194,(R Z4917 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5017 u48 48),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u18 Z972 18),(R Z6584 u108 108),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2042,(R (R Z7668 u104 104) u108 108),Z2042,Z2042⟩,(R u63 Z3235 63)⟩,⟨⟨(R u22 Z263 22),(R Z5298 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u18 Z1303 18),Z6784,(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R (R Z2369 u42 42) u48 48),Z3491⟩,⟨⟨Z497,Z5791,Z497,Z497⟩,⟨Z1479,(R Z7009 u104 104),Z1479,Z1479⟩,(R u49 Z2706 49),Z3829⟩,⟨⟨Z702,Z6147,Z702,Z702⟩,⟨(R Z1814 u97 97),(R Z7375 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z3013 u114 114),(R Z4498 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5111 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z6635 u104 104) u108 108),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u106 Z2115 106),(R Z7717 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u15 Z309 15),Z5515,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1338 u82 82),Z6835,(R Z1338 u82 82),(R Z1338 u82 82)⟩,Z2398,Z3577⟩,⟨⟨(R u79 Z550 79),(R Z5853 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,(R Z7077 u108 108),Z1506,Z1506⟩,(R u63 Z2815 63),Z3873⟩,⟨⟨(R u15 Z726 15),Z6291,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,Z7425,Z1894,Z1894⟩,Z3087,Z4754⟩⟩,⟨⟨⟨Z163,(R Z5222 u84 84),Z163,Z163⟩,⟨(R u88 Z1161 88),(R Z6676 u108 108),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,(R Z7790 u108 108),Z2191,Z2191⟩,Z3320⟩,⟨⟨(R Z377 u24 24),(R Z5583 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1388 u95 95),Z6920,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u49 Z2518 49),Z3689⟩,⟨⟨Z599,Z5984,Z599,Z599⟩,⟨(R Z1551 u86 86),Z7124,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R Z2884 u24 24) u52 52),Z4070⟩,⟨⟨(R u79 Z753 79),Z6428,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u97 97),(R Z7473 u104 104),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u63 Z3140 63),Z4860⟩⟩,⟨⟨⟨Z194,(R Z5250 u84 84),Z194,Z194⟩,⟨Z1282,(R Z6729 u118 118),Z1282,Z1282⟩,⟨Z2300,(R (R Z7828 u104 104) u118 118),Z2300,Z2300⟩,Z3420⟩,⟨⟨(R u65 Z440 65),Z5696,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1421 96),Z6971,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u116 (R u113 Z2624 113) 116),Z3729⟩,⟨⟨(R u79 Z647 79),Z6068,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z7305 u118 118),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u113 Z2958 113),(R (R Z4238 u48 48) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6500,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z7604,Z1977,Z1977⟩,Z3199,(R Z4927 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22714 ok22714)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 107764756545596) (lf 57349)) (node (lf 30239724216359) (lf 1008900880973791248) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 123158187999296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927751) (lf 1044946171204460618) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3293523) (lf 7305793459875714990136) (lf 13624254603)) (node (lf 7315234829) (lf 774711499716657192) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192783) (lf 122605478772744) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 12348489736) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981059645553156100) (lf 3187075) (lf 114356994637904) (lf 10182981059645553156100)) (node (lf 65424633159703) (lf 7822203208151649861676) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 81370236518420) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 97865930522636) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682645) (lf 927841589735833654) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064438813) (lf 954865381221548084) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853205) (lf 1004410480989077554) (lf 14832853205) (lf 14832853205)) (node (lf 2056383) (lf 8707773011286746021908) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335435) (lf 3473719) (lf 13154287684) (lf 1335435)) (node (lf 8486285992611741450374) (lf 15033171984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 981897974504865864) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1044950569250971730) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774704907278172292) (lf 3244381) (lf 882808886963765308) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 92363808997416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 111063492804616) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 97864319909896) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159239) (lf 116559171977232) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 102266124582956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 11409285162) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 7748515293456293724172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 516143) (lf 131948912115764) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 1044936275599810616) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 103365233573926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 14093811794) (lf 10000375941)) (node (lf 127555698237606) (lf 85766739230748) (lf 127555698237606) (lf 127555698237606)) (node (lf 99740291233317385788735498) (lf 123159127523406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 1062977062656868447) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892968591) (lf 3342691) (lf 7674737355146901635140) (lf 13892968591)) (node (lf 63225878437907) (lf 864783492264230952) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605361377491) (lf 129749620613128) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 107758045659144) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959644179) (lf 92369915904040) (lf 3959644179) (lf 3959644179)) (node (lf 16711622839) (lf 131952938975276) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565960) (lf 14966816828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8255135803) (lf 101165002326036) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 16107462768) (lf 1564827) (lf 1564827)) (node (lf 106115624272032) (lf 1008926169741606964) (lf 106115624272032) (lf 106115624272032)) (node (lf 942183) (lf 1004417079266902084) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 107763548586026) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 846774594265645106) (lf 40133315338245)) (node (lf 129204361715851) (lf 10469572636) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405666967755) (lf 8043735292514105196622) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 828743699054886920) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3457393) (lf 8707908145663846449220) (lf 10134659219)) (node (lf 4094107701) (lf 117659019165736) (lf 4094107701) (lf 4094107701)) (node (lf 64327135158293) (lf 990868890211549196) (lf 64327135158293) (lf 64327135158293)) (node (lf 1126035163082014898) (lf 1044956066809085960) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 33537050976269) (lf 11544059948) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393259) (lf 927837185985019950) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855771) (lf 1564760) (lf 138003407855771) (lf 138003407855771)) (node (lf 16779018428) (lf 8560090972305744085012) (lf 16779018428) (lf 16779018428))) (node (node (lf 12953329821) (lf 92362466721808) (lf 12953329821) (lf 12953329821)) (node (lf 125358554259650) (lf 7822284280641524072506) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852597349) (lf 108858027212870) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 114361155321906) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 115461338054716) (lf 155659)) (node (lf 10846928735012546469894) (lf 116553870114832) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933166964805) (lf 9150539929242110165056) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118569510) (lf 945870283775557712) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13624369291) (lf 3424599) (lf 8560172056890246201400) (lf 13624369291)) (node (lf 130304812884139) (lf 7895981175048344272936) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750363153) (lf 778248) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218402152620) (lf 13556596744) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295474325) (lf 3383707) (lf 990907374527807570) (lf 14295474325)) (node (lf 101717107957911) (lf 94562832252972) (lf 101717107957911) (lf 101717107957911)) (node (lf 120960574849172) (lf 1044916484390510612) (lf 120960574849172) (lf 120960574849172)) (node (lf 16577880247) (lf 111060070252556) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386137229) (lf 1080963977066709046) (lf 103914386137229) (lf 103914386137229)) (node (lf 33538661785629) (lf 105557948629044) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928797) (lf 105015306551346) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 936830094138802196) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 129755660517446) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 756690502795198492) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852041) (lf 1008922871206674504) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 122609640308818) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774704907278172292) (lf 3318163) (lf 891816086218522684) (lf 774704907278172292)) (node (lf 131403384971407) (lf 963862685005807656) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 114355585286152) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 101160975794184) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416458901) (lf 131952334995472) (lf 12416458901) (lf 12416458901)) (node (lf 66524279136309) (lf 7822284272944942678060) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 936842187357421610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 7748569336651822268428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778267) (lf 1335368) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 14630469684) (lf 1564847) (lf 1564847)) (node (lf 53332555800609) (lf 882808887433527356) (lf 53332555800609) (lf 53332555800609)) (node (lf 3318163) (lf 11140792358) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3293509) (lf 950360) (lf 1105927)) (node (lf 32438747504683) (lf 1080949679992504348) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 123159530176596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 747674506507681800) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3211625) (lf 936856480538820676) (lf 44531361882121)) (node (lf 133603213631667) (lf 8855301938875533361192) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206032956583854226) (lf 666609717040283660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507124957392) (lf 936857579513495560) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10537361547) (lf 92369916067880) (lf 10537361547) (lf 10537361547)) (node (lf 16711622825) (lf 8043735273822407524396) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 13289119814) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 114359142055956) (lf 2056379) (lf 2056379))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 990899676537126980) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 120957688315946) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 8707746006181656166450) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 116558702215196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967695) (lf 8265105231896812109908) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 1044916484389896200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3178869) (lf 1044943972181147718) (lf 12013723795)) (node (lf 7852204085) (lf 136350717116456) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610181) (lf 12819005460) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 81373255860236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85835946946058649289785356) (lf 1080958479508570156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 119858445107246) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 14764728412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 7674692292762348781588) (lf 1056879) (lf 1056879))) (node (node (lf 15101075617) (lf 11274616848) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 116560715481146) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1044943978019749958) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 11946328114) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 129754989428796) (lf 1204357)) (node (lf 96218610196615) (lf 12885426192) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 13825065032) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 122609505861712) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3211609) (lf 936849885348102200) (lf 15944059559947)) (node (lf 129754989961386) (lf 783718697629237288) (lf 129754989961386) (lf 129754989961386)) (node (lf 12396644407632502259728) (lf 122607894986760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584211023) (lf 15570108424) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175955) (lf 92369915805712) (lf 127551134302296) (lf 3691175955)) (node (lf 135802102669463) (lf 1008900880973856812) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 14966636582) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 127552744914956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6936696433977169445004) (lf 927843788759089210) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 981890277923356724) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 122607492825138) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 1044916484390453268) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 73733) (lf 3350935) (lf 127556905664586) (lf 73733)) (node (lf 3825541129) (lf 6862963500321660567580) (lf 3825541129) (lf 3825541129)) (node (lf 99135754527527676485877768) (lf 1080981565829988424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 127550328922200) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973575) (lf 3473761) (lf 8560226102284798001212) (lf 1140973575)) (node (lf 1071961176664260750) (lf 7084369471799921393704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 12818513928) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 891816085010481160) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12349259924) (lf 864780749122306076) (lf 12349259924) (lf 12349259924)) (node (lf 35737953542185) (lf 963864884029227052) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 1062972119015325738) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712122600) (lf 1044912086343942156) (lf 16712122600) (lf 16712122600))) (node (node (lf 86441664369572614215221262) (lf 123156241842248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 954876376337989684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890896033) (lf 990895278490615868) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 129757942218856) (lf 11208351879)) (node (lf 10994736881380184383498) (lf 102265050841116) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 909804095508938760) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389081661512712200) (lf 3195245) (lf 8117513256112264724548) (lf 10035389081661512712200)) (node (lf 1089973376418857106) (lf 954855485617012776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972369477) (lf 882810539720867852) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 111058459639816) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111123) (lf 954855490918711336) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 13556768842) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 127553281785876) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 1008926174237950042) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 12214403126) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1062957277017636932) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7453367404769078444074) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3211601) (lf 936846586813218866) (lf 5033271307)) (node (lf 4094009387) (lf 131951865233436) (lf 4094009387) (lf 4094009387)) (node (lf 8191291231262545068174) (lf 9150593983432754987092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329750628) (lf 828753594659684360) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 14161436819) (lf 3342709) (lf 1044943972986585158) (lf 14161436819)) (node (lf 64325524299797) (lf 9150539916047970631720) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 828743701672427540) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434528969722038816768052) (lf 666609718449569804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86322065875085) (lf 13086818356) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 100060390408244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 15571083368) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 882786896731209748) (lf 974959) (lf 974959))) (node (node (lf 3557138473) (lf 1008898681950502928) (lf 3557138473) (lf 3557138473)) (node (lf 98530627489893313900199942) (lf 954868679756546112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827461) (lf 108864469893190) (lf 827461) (lf 827461)) (node (lf 3260709) (lf 111063023042616) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 13154058308) (lf 1204359)) (node (lf 100617059360903) (lf 136347495497744) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 15033172040) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 115455096979538) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3342681) (lf 101162855104568) (lf 9887652990688889487364)) (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 16107839694) (lf 122608700391432) (lf 16107839694) (lf 16107839694)) (node (lf 16175194343) (lf 882803388063301640) (lf 16175194343) (lf 16175194343))) (node (node (lf 1499287) (lf 102265520603152) (lf 1499287) (lf 1499287)) (node (lf 7010591510958326464662) (lf 7822239236948668891180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1004423674323501094) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122665) (lf 828739305035202572) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8117414155484147122316) (lf 12886237248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044787617948) (lf 113254932742196) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 778319) (lf 936853738202202168) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1044916485195890708) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 127557308317776) (lf 4630618117)) (node (lf 128105521160359) (lf 7895981168451274506268) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328519692063694914) (lf 1117015860944044104) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803241) (lf 1044956066809110620) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222795) (lf 3162467) (lf 1044938474623008828) (lf 11745222795)) (node (lf 32439284441139) (lf 7084387486198430908456) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222074355730) (lf 122610311200776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132188991568) (lf 103361878130696) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1946378259) (lf 981874339434151964) (lf 1946378259) (lf 1946378259)) (node (lf 11511056563710617616424) (lf 116559775957036) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 66526963769429) (lf 12819300408) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712007864) (lf 1062926485658894348) (lf 16712007864) (lf 16712007864))) (node (node (lf 1564833) (lf 14228676692) (lf 1564833) (lf 1564833)) (node (lf 869299194305118368) (lf 981901273039798324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709957996704) (lf 1004411581708681284) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244301) (lf 1062940779310055462) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 8707691962986127622194) (lf 13356032135)) (node (lf 102815948431499) (lf 105563585773596) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 136354072559706) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 747678904554258440) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570224147) (lf 3342701) (lf 1044942872669519940) (lf 5570224147)) (node (lf 64325524299827) (lf 1080956277062434856) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 936825694683004940) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 115456506216456) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 94568939159596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 11677368366) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439131) (lf 13959422032) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846135485) (lf 7305712375291212873748) (lf 16846135485) (lf 16846135485))) (node (node (lf 4362346513) (lf 85765396856848) (lf 4362346513) (lf 4362346513)) (node (lf 11953940559313576148996) (lf 123157516910646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 936857586962661446) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 1062942978333311018) (lf 3440925) (lf 3440925)))) (node (node (node (lf 80396297311661228071944203) (lf 3162451) (lf 1062947376379822130) (lf 80396297311661228071944203)) (node (lf 59927477723179) (lf 6420241649148895789096) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 14966227007) (lf 1712209) (lf 1712209)) (node (lf 1639371844329701420) (lf 91267250044936) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 945870276863344720) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 8855446054063609479208) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 909808494965243924) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 6936741460621285212172) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 837769597188259894) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 1080963973643681844) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669852) (lf 1564788) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138689183988937637950) (lf 8560181044298291658772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1315106069726691332) (lf 864785690750451728) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 127008023109831) (lf 113262583201856) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757943210180) (lf 1004418179181199434) (lf 129757943210180) (lf 129757943210180)) (node (lf 3211559) (lf 120958627840056) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 108864268189756) (lf 155653)) (node (lf 30239321546759) (lf 4832264208) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 131954281152576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1062960575552520266) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3342675) (lf 7674728341350577111096) (lf 11476787339)) (node (lf 59927477723149) (lf 94569274638376) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412305) (lf 122606686879752) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823917) (lf 12616957960) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537312403) (lf 3219847) (lf 990907372917162066) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 819749693805723692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960574963860) (lf 122605479329812) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130775) (lf 101164465455116) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914654638221) (lf 954863187500105782) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 963872580610506804) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 1004411580500721714) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 909808496374530068) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597579) (lf 3506487) (lf 114362497499206) (lf 1597579)) (node (lf 8486322021408760414342) (lf 16107044880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 1008919572671742024) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 1062964968028889170) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771370446980) (lf 3277149) (lf 8560172059089269456956) (lf 85771370446980)) (node (lf 11142328850567594819598) (lf 11274715176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 111057050353672) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 882806686598234120) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642887) (lf 117658683621392) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 7822257251347178405932) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 14966669354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024345) (lf 882782498684698636) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 778273) (lf 1008911880586788928) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 13825065012) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 105015709433912) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 14764703832) (lf 13221601413)) (node (lf 127555698237606) (lf 10469408796) (lf 127555698237606) (lf 127555698237606)) (node (lf 129207314800843) (lf 131955220676686) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465768) (lf 127556167565416) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 927837190347636870) (lf 3424615) (lf 891820484265033796) (lf 927837190347636870)) (node (lf 11289920815357227335731) (lf 105564391079976) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8929206034056162730178) (lf 129757338238984) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1085498367919587536) (lf 1044942872669356040) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6107127827) (lf 819747502097350696) (lf 6107127827) (lf 6107127827)) (node (lf 12953526441) (lf 136350985551916) (lf 12953526441) (lf 12953526441)) (node (lf 12691900407449987498068) (lf 13154902084) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056435) (lf 103364025614356) (lf 2056435) (lf 2056435))) (node (node (lf 1826971) (lf 16644333688) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 1080987063388209204) (lf 565315) (lf 565315)) (node (lf 942187) (lf 945863680263340100) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 108863060230186) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3260747) (lf 7305793456577180106802) (lf 40134926016521)) (node (lf 129205167022219) (lf 954848888547246108) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912858300559) (lf 8265096221399022469198) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 846758097832804360) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 3482023) (lf 1062957271984472132) (lf 10403094675)) (node (lf 33538930286613) (lf 119858042454056) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 1044912086343999500) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159701) (lf 1062977062656868360) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 51129237020685) (lf 927836092177694764) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 954858784151896110) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 778328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 137454792966332) (lf 8707664924895688933396) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 15100813469) (lf 837761893560287248) (lf 15100813469) (lf 15100813469)) (node (lf 116561454579844) (lf 8265006138411358617658) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047258181) (lf 122608834773062) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 11946098738) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 9518817189505810874372) (lf 3391789) (lf 12617187388) (lf 9518817189505810874372)) (node (lf 10847144907794660253702) (lf 123151745187856) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729259987013) (lf 9150548936441364922432) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 945870277333106768) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3473751) (lf 882806689819557944) (lf 13624500363)) (node (lf 130303739125901) (lf 8264916056523206393896) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843385361) (lf 1826824) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 13959299080) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 3506559) (lf 1062964968565866578) (lf 14295408773)) (node (lf 135802102669491) (lf 11543150636) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 114358605185036) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 1116992774085738550) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 12885426228) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101304989) (lf 122607492595762) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 945837291514511380) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3391803) (lf 13288505414) (lf 1089541)) (node (lf 2751782921) (lf 756690504137375772) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 1080980466318344264) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 120952655151192) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 94568470126724) (lf 3375457) (lf 8560181066288524214332) (lf 94568470126724)) (node (lf 131403384938639) (lf 981877083783725096) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 122609505796104) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 1044936275599491080) (lf 1974385) (lf 1974385))) (node (node (lf 101165808402580) (lf 774708756574732316) (lf 101165808402580) (lf 101165808402580)) (node (lf 35737953558569) (lf 9150449846254446313516) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 105014769680426) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 8707800028486463782924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 188431) (lf 1597512) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 15033172020) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 909830485197799484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 127554489745446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 127558113624156) (lf 2617319431)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 131955623329876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 9395339272) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389073414974177288) (lf 3260777) (lf 8560226106682844512324) (lf 10035389073414974177288)) (node (lf 837769598262853778) (lf 9150449844055423057960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 765688908842614796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132506990739664) (lf 108857557303304) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12550643867) (lf 107213658587176) (lf 12550643867) (lf 12550643867)) (node (lf 1116998273120780456) (lf 8265096202707324796972) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398278219) (lf 13288333382) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 115458653700116) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 963886881576763476) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004423676336767044) (lf 1990885) (lf 1990885)) (node (lf 3424531) (lf 127554758180906) (lf 3424531) (lf 3424531)))) (node (node (node (lf 9740205152082650513412) (lf 3457359) (lf 891810588660383794) (lf 9740205152082650513412)) (node (lf 8633913990596238000266) (lf 117658213859356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 9150548947436481200212) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 1062930883167813640) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3195253) (lf 1062958370959065158) (lf 14161207443)) (node (lf 64325255864341) (lf 8265069178910537269288) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 9932890132) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724918087124272316500) (lf 7674512144379207122956) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85837127537679366701088780) (lf 11678277678) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 123156980039726) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 8707709960891962720276) (lf 1056863) (lf 1056863))) (node (node (lf 1368227) (lf 927833887449874448) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 119859250413626) (lf 47834058006599) (lf 47834058006599)) (node (lf 893029) (lf 1044943972181205062) (lf 893029) (lf 893029)) (node (lf 3178789) (lf 103366441533496) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 12617416764) (lf 1335429)) (node (lf 127005338443943) (lf 589840) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 14227767368) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 990906273606893648) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3227993) (lf 945857082723811384) (lf 24740152582155)) (node (lf 129753983303820) (lf 7084333443002902364200) (lf 129753983303820) (lf 129753983303820)) (node (lf 12396716465226540187664) (lf 105015977410568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210991) (lf 15838576648) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838921751) (lf 94568939094032) (lf 129750157590616) (lf 5838921751)) (node (lf 100617327796375) (lf 7084369473998944649260) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1004410480183771174) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 129751768203276) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 1008908582051905594) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559213) (lf 1008911876090232884) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 1062930883168370708) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 115462680232016) (lf 4630585349)) (node (lf 7046897705) (lf 7084324429206577840156) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1117010363385823304) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 129749620613208) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154255887) (lf 3490145) (lf 936852084371357756) (lf 3154255887)) (node (lf 1071961176664227982) (lf 819747495990444072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 6376062984) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488510992464) (lf 936852081955274760) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12349341846) (lf 10940022812) (lf 12349341846) (lf 12349341846)) (node (lf 66524816023605) (lf 1008900880974020652) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 12819251250) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708339384) (lf 1062926485121859596) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1319067) (lf 123158389325896) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 1008919572671742004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123709958095056) (lf 1044938474623066172) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293449) (lf 8707755006783841157158) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 15570206824) (lf 13355835527)) (node (lf 102816082665643) (lf 8264979100320919928860) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139599) (lf 136353804124246) (lf 44535523139599) (lf 44535523139599)) (node (lf 8255266891) (lf 1044912086343319560) (lf 8255266891) (lf 8255266891))) (node (node (lf 1204243) (lf 3244397) (lf 8707809066472044118084) (lf 1204243)) (node (lf 8929061901273685835922) (lf 963862685005971496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 882782499154460684) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896947) (lf 114355115524104) (lf 7986896947) (lf 7986896947))) (node (node (lf 12550627467) (lf 1008898686447255592) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 9150593961442522431532) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 14966931530) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 129752305074196) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 954863182198407222) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1062957271447494724) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 7748569353144496685098) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033287691) (lf 3244369) (lf 1044932977064869938) (lf 5033287691)) (node (lf 3020251149) (lf 136349911810076) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297806) (lf 9150593984532266614870) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148749317144620) (lf 936839987327189000) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1220629) (lf 3252619) (lf 936859779073704010) (lf 1220629)) (node (lf 7852171285) (lf 8265105207707556298792) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 882810540257738772) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724904574675183108148) (lf 8560036924712169029644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 103914386186389) (lf 1335348) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 12214255668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 15839256684) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 8117450179329202356244) (lf 974943) (lf 974943))) (node (node (lf 3557105669) (lf 1116985074618007568) (lf 3557105669) (lf 3557105669)) (node (lf 98531217785703672605851654) (lf 963875879145504832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 122608835002438) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 114361557975096) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 120959433146436) (lf 1335431)) (node (lf 127005875364007) (lf 13825064976) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 16107044936) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 122609640079442) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 8707908139066776682552) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 819747494782468136) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430990) (lf 108864469516296) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194319) (lf 891810587452260360) (lf 16175194319) (lf 16175194319))) (node (node (lf 1761431) (lf 105564055535632) (lf 1761431) (lf 1761431)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1062972118746890278) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122649) (lf 7674692288364302270476) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 8117414157133615890572) (lf 12885450816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 116553870278708) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 105015709204536) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 1062930883705405460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3506497) (lf 129756331606096) (lf 172037)) (node (lf 12349415590) (lf 95667980976156) (lf 12349415590) (lf 12349415590)) (node (lf 12175256455500754599946) (lf 1117024657037197384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 1062970465587028060) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706443) (lf 3228003) (lf 1062952873400926268) (lf 13892706443)) (node (lf 30240126951443) (lf 837761894499958824) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410953392339) (lf 127556167467016) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107241) (lf 891820483057057800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946378251) (lf 1008895937198424092) (lf 1946378251) (lf 1946378251)) (node (lf 12953526455) (lf 117659287601196) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 12348809272) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 14362894422) (lf 1826977) (lf 1826977)) (node (lf 106115624304824) (lf 1008922871206674484) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 909834883244310596) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 97867943788586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 891803995751956615) (lf 3457353) (lf 828760195756130354) (lf 891803995751956615)) (node (lf 129204227498123) (lf 7896071240443822080028) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929465358) (lf 131956428636256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 765693303332175880) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570256915) (lf 3285391) (lf 1062957271447437380) (lf 5570256915)) (node (lf 3557187605) (lf 1116985074618269736) (lf 3557187605) (lf 3557187605)) (node (lf 51132995624981) (lf 1004417075508805644) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 127550328864776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 954858784151732270) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 14094426194) (lf 138003542139083) (lf 138003542139083)) (node (lf 15906611389) (lf 7453286327881157722132) (lf 15906611389) (lf 15906611389))) (node (node (lf 6509830161) (lf 837755296490422288) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115941660810297348) (lf 9150593966940080570422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1004417079401119814) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 101167015591986) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 7674692312553558081592) (lf 9597722763)) (node (lf 59926403964941) (lf 774711498374479912) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 76972189384712) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177963) (lf 11408850952) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981059645553156114) (lf 3473785) (lf 8707809073069113884752) (lf 10182981059645553156114)) (node (lf 31339772698647) (lf 9150593959243499175976) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 936830092729516052) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7674611223571009454092) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730843) (lf 864791194952532022) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 864793387331960884) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567303803656110108) (lf 950367) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056439) (lf 8707754996888236507156) (lf 2056439) (lf 2056439))) (node (node (lf 1315106070263562244) (lf 94562832187408) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 118211393151111) (lf 116561118134336) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 111057050468426) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 111063291478076) (lf 90119)) (node (lf 56628540153895) (lf 426000) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 136352327729216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 1062960569982378058) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3359063) (lf 7748515317645549535288) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 7600833269868454576168) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62127843434513) (lf 105014769303560) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177901) (lf 13153894408) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295408787) (lf 3416479) (lf 1062964968028831826) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 837764092583641132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112082825364) (lf 990873288258060308) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130743) (lf 103363488743436) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682637) (lf 963870386754863158) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 1008908577555300404) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853149) (lf 936846585403932722) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 936830092259754004) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3522871) (lf 13288276038) (lf 1335443)) (node (lf 8486322024707295297670) (lf 16643981328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1117005965339246664) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1062972121699680338) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 94567463469188) (lf 3293533) (lf 882808888842813500) (lf 94567463469188)) (node (lf 96218744414351) (lf 927833887449972776) (lf 96218744414351) (lf 96218744414351)) (node (lf 63227757764691) (lf 122609103093768) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 891813885987192840) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 119857706909712) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 864785691287486508) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 882798991828877354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 882782500563746828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221207) (lf 1080969474624847936) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 14227767348) (lf 1564859) (lf 1564859)) (node (lf 53332555800657) (lf 122607895478328) (lf 53332555800657) (lf 53332555800657)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 15570108504) (lf 13221666949)) (node (lf 15570763945) (lf 963856087936040988) (lf 15570763945) (lf 15570763945)) (node (lf 129206509461643) (lf 117661971955796) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621449384) (lf 129757338304620) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9346855575561) (lf 3506535) (lf 8560181070686570725444) (lf 9346855575561)) (node (lf 11289920813158069854226) (lf 7822284270745919422504) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8043744303020015894674) (lf 12818743304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 1062957271447273480) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6107389979) (lf 837761900606865448) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184553) (lf 7822347323339725979692) (lf 136902151184553) (lf 136902151184553)) (node (lf 12691900403601495457864) (lf 13154115652) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056427) (lf 107762072190996) (lf 2056427) (lf 2056427))) (node (node (lf 1237135) (lf 981897979403911246) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 102266795671606) (lf 581699) (lf 581699)) (node (lf 13060808272824844976194) (lf 107758515585092) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3457297) (lf 114360618450986) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061023700435124228) (lf 3342667) (lf 882803389405626418) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 1116978477548503068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967751) (lf 9150593980134220103758) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 936830091722391560) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3506545) (lf 936857580050448454) (lf 12013707411)) (node (lf 64325524332597) (lf 123156577386536) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672078421) (lf 747678908379611156) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159669) (lf 127551134302216) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 51131384569877) (lf 981879287706239020) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 1008901980485648430) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 1826904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 15839494332) (lf 801722105317441556) (lf 15839494332) (lf 15839494332))) (node (node (lf 1581217) (lf 864783491727163408) (lf 1581217) (lf 1581217)) (node (lf 125357547602052) (lf 8855301948771138011194) (lf 125357547602052) (lf 125357547602052)) (node (lf 860261) (lf 990900776048754758) (lf 860261) (lf 860261)) (node (lf 3473695) (lf 120958225186866) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 120958896275516) (lf 1106053)) (node (lf 10847144912192706764806) (lf 131948911951888) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 114362027802704) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 891813887195267128) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 8855211866882985787432) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192721) (lf 105015306240008) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211051) (lf 720904) (lf 7584211051) (lf 7584211051))) (node (node (lf 954848892909928580) (lf 3539327) (lf 120954064437336) (lf 954848892909928580)) (node (lf 101717107859607) (lf 954857684640104492) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 122605479559188) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 9395961868) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730837) (lf 864793393975787578) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559227) (lf 954868679756480564) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 1004423675128807474) (lf 14832803997) (lf 14832803997)) (node (lf 1126035162746568894) (lf 8117513229723985657876) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 872488965) (lf 3440955) (lf 114362765934666) (lf 872488965)) (node (lf 7046766631) (lf 92369446043676) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 1117009263874179144) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 122610311200856) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3408225) (lf 936852082492309564) (lf 1171471)) (node (lf 855780147877691534) (lf 1008898681950601256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63227757748243) (lf 115455096930312) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129722695761) (lf 101162854842376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10738647188) (lf 89620667072540) (lf 10738647188) (lf 10738647188)) (node (lf 66524816023607) (lf 11543314476) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 122606955724842) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445145505848) (lf 945832893468000268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 778263) (lf 116561319460936) (lf 778263) (lf 778263)) (node (lf 11806208975238779568160) (lf 16107044916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106390194929471084095471648) (lf 936852082962071612) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 129753513033766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 129757136912476) (lf 4764803079)) (node (lf 10994736881380318609451) (lf 7084387479601361141788) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1053962173196812426) (lf 136353669906516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 882782497342062600) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389081661512728588) (lf 3309929) (lf 936856482417868868) (lf 10035389081661512728588)) (node (lf 1089973376620322978) (lf 11274879016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 12818939916) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1044943972181000200) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 11275624488) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 14966898758) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 9932832788) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 1008922877850550356) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1044942878508122180) (lf 1876131) (lf 1876131)) (node (lf 3490067) (lf 129753781469226) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1138699) (lf 3490127) (lf 891810590539431986) (lf 1138699)) (node (lf 8633913991695749628042) (lf 119857237147676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 8265123246295321624660) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722712109) (lf 81371645247496) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 12013756563) (lf 3277173) (lf 108859436499014) (lf 12013756563)) (node (lf 4094074901) (lf 7896161319033439420456) (lf 4094074901) (lf 4094074901)) (node (lf 64327403610133) (lf 801722103908155412) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316468) (lf 666609716570521612) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 85837127663781805736280084) (lf 102265520603188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 837769590141796404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817045) (lf 15570821224) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 846758101591228436) (lf 1007727) (lf 1007727))) (node (node (lf 1400995) (lf 954855485616750608) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 123157785346106) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 1062958370959122502) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 108864805060676) (lf 1597573)) (node (lf 100616656707719) (lf 116553870278672) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 14362001480) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1062963868517261392) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3277145) (lf 945857084602859576) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 783718698971414568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132506252353743) (lf 107764957872136) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 950280) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237139) (lf 10939170832) (lf 1062977063193772136) (lf 1237139)) (node (lf 135801968418983) (lf 819749695013699628) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1004411579695415334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 9396191244) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414157133615939732) (lf 1080966176089964602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 1080969471201902644) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 1004410481391730744) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 81371645804564) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 13959364688) (lf 1409392645)) (node (lf 7046766601) (lf 774704902646890524) (lf 7046766601) (lf 7046766601)) (node (lf 58829979639883) (lf 1008926169741606984) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 12818743384) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301739535) (lf 3514795) (lf 945859281747066940) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 7822239234749645635624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 14965997576) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242064) (lf 103359999082504) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12349341844) (lf 10469531676) (lf 12349341844) (lf 12349341844)) (node (lf 66524279119913) (lf 1116987273641525292) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882121) (lf 11946156082) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712122552) (lf 76973599293452) (lf 16712122552) (lf 16712122552))) (node (node (lf 1319063) (lf 13825761358) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 1080977167783411764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709958095008) (lf 105015977869372) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 8560226090190170095654) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 15838642284) (lf 11208417415)) (node (lf 96218878664843) (lf 8855274910680699322396) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028331806791) (lf 123159932829786) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 1062926485121237000) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3260781) (lf 945863681672626244) (lf 3422724115)) (node (lf 3825639475) (lf 981877083783888936) (lf 3825639475) (lf 3825639475)) (node (lf 48933972369429) (lf 891789698409218060) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 1044949469739221000) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111115) (lf 1080956280485314600) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 819750793317351470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 13959299135) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846266589) (lf 9933062164) (lf 16846266589) (lf 16846266589))) (node (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910847266882) (lf 1116992771199664182) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892515) (lf 107764958265412) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 8707800044979138199594) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885902347) (lf 3260753) (lf 97864320221234) (lf 2885902347)) (node (lf 7315234859) (lf 9150512887853136592924) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125265038) (lf 122607492390962) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639371844329750572) (lf 990883183660941320) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 29139004465171) (lf 3408249) (lf 1044946171204403274) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 9150548923247225389096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 882786897200971796) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087123332661300) (lf 747674511742386188) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 121506572230805) (lf 123156241842228) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 954863182198259764) (lf 1548349) (lf 1548349)) (node (lf 1567305453124927572) (lf 15838576735) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 909407) (lf 7453376399873705295892) (lf 909407) (lf 909407))) (node (node (lf 1315079681447624708) (lf 94561490010128) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 98531217821732469624815622) (lf 1008911876090298432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 936859779543466058) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 115461069619256) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 127556503011396) (lf 1597575)) (node (lf 6715398561535624495238) (lf 14227767312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 16643981384) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 990907373118521426) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3391835) (lf 1062950674914705464) (lf 95118293049483)) (node (lf 61026049810471) (lf 837761893560385576) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429430990) (lf 108858027065352) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194287) (lf 97862440861704) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 1335312) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 7084387488397454164012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 122606687518758) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077785) (lf 846753701665669132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270363) (lf 927847087293972544) (lf 270363) (lf 270363)) (node (lf 516155) (lf 117653516124212) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 122607895248952) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 97867675353126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 13959594064) (lf 4630683653)) (node (lf 127555698237606) (lf 837755296490618908) (lf 127555698237606) (lf 127555698237606)) (node (lf 12175328513094792527882) (lf 116562057658446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9150666052579048063144) (lf 120959097798748) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222791) (lf 3260771) (lf 103361878360124) (lf 11745222791)) (node (lf 63225610018867) (lf 8264979106917989695528) (lf 63225610018867) (lf 63225610018867)) (node (lf 133605092925651) (lf 127550328922120) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107217) (lf 936856480001851400) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 119858310889516) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769417) (lf 12819333180) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255332443) (lf 8707628896098669903892) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269911) (lf 15033720928) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 1080980466318344244) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942181) (lf 1004413780731969604) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 101166478721066) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293831) (lf 3162443) (lf 7674692309255023198258) (lf 22541129293831)) (node (lf 102816082649227) (lf 8265006121918684200988) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 136354475212896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 9932275720) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570453523) (lf 3375473) (lf 107759924871236) (lf 5570453523)) (node (lf 7852171315) (lf 113260972589096) (lf 7852171315) (lf 7852171315)) (node (lf 64327135158341) (lf 945832893937762316) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 129749620555784) (lf 16846315699) (lf 16846315699))) (node (node (lf 51129237069837) (lf 837764099630121004) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393267) (lf 105564793733166) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 14093639762) (lf 121510733373595) (lf 121510733373595)) (node (lf 16779149532) (lf 7674647256766074994708) (lf 16779149532) (lf 16779149532))) (node (node (lf 6510092321) (lf 10469212176) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 864793387868880954) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 945864779774967878) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 103366038880306) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 846777890921480248) (lf 10403029131)) (node (lf 4094009357) (lf 6715389554328785485864) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434569) (lf 122604941836296) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 93466273333256) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981059645083369476) (lf 3506553) (lf 990906273405534288) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 783720897994670124) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 945837291984273428) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 765688908372852748) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 100066497462326) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504365) (lf 102259413696564) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305051) (lf 1826932) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 891794097865015316) (lf 2056431) (lf 2056431))) (node (node (lf 1315106070263595012) (lf 11543085072) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1035945575865442498) (lf 117660629778496) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 122609103208522) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 129754720993336) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155655) (lf 3326251) (lf 114361826410556) (lf 155655)) (node (lf 56628540203047) (lf 113254932578320) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 7896161332227578953792) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 122609103437898) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3408215) (lf 882806687940509752) (lf 11476885643)) (node (lf 103915460059277) (lf 7822194198753371848744) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192777) (lf 1564680) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 13288128520) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 3359103) (lf 115456506265682) (lf 10537312389)) (node (lf 101717107957927) (lf 864785690750517292) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 1004423673115541524) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 107761535320076) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719763613) (lf 1008906383028650038) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221912093) (lf 1080966172666970164) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305045) (lf 1004418177570586674) (lf 15101305045) (lf 15101305045)) (node (lf 2023615) (lf 8707800032884510294036) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3178809) (lf 127556637229126) (lf 1597587)) (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 57730333810761) (lf 963886874261880904) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 115461539659858) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 94568470126730) (lf 3342685) (lf 7674737350748855124028) (lf 94568470126730)) (node (lf 131403384971431) (lf 954855485616848936) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834460741651) (lf 114362027737096) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040714415) (lf 936849882931986440) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416376981) (lf 123156241842192) (lf 12416376981) (lf 12416376981)) (node (lf 31339772813353) (lf 105564659515436) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 909820589593149482) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 8560181039900245147660) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 221199) (lf 1116998271643877440) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 14362001460) (lf 1564855) (lf 1564855)) (node (lf 70925010313305) (lf 882810542942093372) (lf 70925010313305) (lf 70925010313305)) (node (lf 3293443) (lf 114360350015526) (lf 3293443) (lf 3293443)))) (node (node (node (lf 107762072780933) (lf 3260741) (lf 15838576728) (lf 107762072780933)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 119860995244116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 666609712007053320) (lf 1925227) (lf 1925227))) (node (node (lf 18143082815497) (lf 3539303) (lf 8707755023276515573828) (lf 18143082815497)) (node (lf 11289920815357093109778) (lf 8043645199630836695080) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8929188018558074372242) (lf 14966226952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124990160) (lf 107759924707336) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10537361555) (lf 864783498371137576) (lf 10537361555) (lf 10537361555)) (node (lf 16711688377) (lf 7896161321232462676012) (lf 16711688377) (lf 16711688377)) (node (lf 12691900407449987498056) (lf 14966882372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056411) (lf 108861583835156) (lf 2056411) (lf 2056411))) (node (node (lf 1564823) (lf 1008919577168183374) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 864791188845625398) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 122608700555332) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 11409227818) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 8560172053591711318066) (lf 9740205138888510980100)) (node (lf 8633913991695816810658) (lf 113260167282716) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858267791) (lf 8043744303011894837332) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 81369766199304) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 3539313) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 3825639445) (lf 131952670539816) (lf 3825639445) (lf 3825639445)) (node (lf 51133264076821) (lf 765693306889125908) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306045013) (lf 129750157590536) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 51131384569869) (lf 1008900885470511148) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 116559910174766) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 14765514844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 8707691946493453205524) (lf 1056891) (lf 1056891))) (node (node (lf 1843361) (lf 92363808899088) (lf 1843361) (lf 1843361)) (node (lf 1026937276495052932) (lf 12482838586) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1004423676470984774) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 127555295051826) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 127555966140476) (lf 1138821)) (node (lf 100617059377319) (lf 105557948629008) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 9150593972437638709312) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 114355585351760) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3178841) (lf 8560226100085774745656) (lf 1155085)) (node (lf 103365704237196) (lf 9150359772062875484200) (lf 103365704237196) (lf 103365704237196)) (node (lf 12396716473473078771784) (lf 122607492284424) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584211047) (lf 14764703752) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 89620666875920) (lf 1062977062656868440) (lf 1237015)) (node (lf 135802102669479) (lf 963864884029063212) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 12819152934) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 120955675049996) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730829) (lf 12483584058) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107373) (lf 963875879145439284) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329564) (lf 105015306780722) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034801) (lf 990873288056700948) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 13556711498) (lf 1409359877)) (node (lf 57727112241161) (lf 774704901304713244) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 1008923970718318664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 127556167467096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973579) (lf 3440993) (lf 8117504244514963456060) (lf 1140973579)) (node (lf 1071961176664260774) (lf 1080956277062271016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63228026183699) (lf 122609640030216) (lf 63228026183699) (lf 63228026183699)) (node (lf 111225898279995991999184976) (lf 882808885621522440) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 101165808402580) (lf 837759151358033948) (lf 101165808402580) (lf 101165808402580)) (node (lf 66524279136297) (lf 954857684640268332) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 1044928579018416170) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 945832895347048460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778255) (lf 117660831105096) (lf 778255) (lf 778255)) (node (lf 11806492703664705601592) (lf 16643981364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106390194929471083827036192) (lf 122608163684412) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3211529) (lf 11141021734) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 14764900444) (lf 4765048839)) (node (lf 10994736874783114616842) (lf 837755297430192156) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8634058124478159274122) (lf 119861129461846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 891789696731021320) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389081661512728584) (lf 3178861) (lf 945863679793578052) (lf 10035389081661512728584)) (node (lf 1089971177395601554) (lf 927833887450136616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076883) (lf 9396019212) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 1062958370958917640) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627475) (lf 11274838056) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 8265105209906579554348) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 13557555274) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 120956211920916) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 9150449851752004452406) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 11409457194) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885787659) (lf 3539279) (lf 936846584934170674) (lf 2885787659)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 9150566961834990714964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722662957) (lf 11140382728) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14161240211) (lf 3309941) (lf 8707908146763358076998) (lf 14161240211)) (node (lf 7852236853) (lf 8265096200508301541416) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045637) (lf 1004400583371014164) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272185396) (lf 8559955859918876213260) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 85837127663781805736280076) (lf 105564055535668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 864791188308672564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 15570108511) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 7748515297854340235284) (lf 1007711) (lf 1007711))) (node (node (lf 1466531) (lf 963862685005709328) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 12885491776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 958565) (lf 1062972120894373958) (lf 958565) (lf 958565)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 114362363281476) (lf 1138823)) (node (lf 127005875314855) (lf 123151745351696) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 14630469704) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 114362028032080) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3293529) (lf 1044936275599753272) (lf 24740957921293)) (node (lf 129754989961356) (lf 8043564134837543878696) (lf 129754989961356) (lf 129754989961356)) (node (lf 15034097870) (lf 107758515421192) (lf 15034097870) (lf 15034097870)) (node (lf 16175194347) (lf 828760191729549320) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237127) (lf 100066497314832) (lf 1237127) (lf 1237127)) (node (lf 135801968320663) (lf 100067101294636) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 122606687289382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295513) (lf 801717707270930444) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8117414157133615939724) (lf 1116994973108994106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 589876) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 909828286174543928) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 8707908119275567382548) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 106501) (lf 3440961) (lf 120960238452816) (lf 106501)) (node (lf 10920940896786378440712) (lf 94568469331996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 50033081278475) (lf 1117012562409111624) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899561) (lf 14966227032) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301985295) (lf 3539297) (lf 945859283626115132) (lf 5301985295)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 120952655151112) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 1044938474622779400) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1269787) (lf 927831143905607708) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 113261241024556) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287332425) (lf 14966734898) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708339384) (lf 1044912087149379596) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1319055) (lf 14227767363) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 963886874261880884) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714698912) (lf 891820484734795844) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440907) (lf 8560280133385698639910) (lf 3440907) (lf 3440907)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 6936804531906789441586) (lf 13355901063)) (node (lf 129204361732267) (lf 864776895194464284) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556295) (lf 131956025983066) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 76973598670856) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 3309933) (lf 990899676335767620) (lf 5570207763)) (node (lf 4094074931) (lf 1008898681950765096) (lf 4094074931) (lf 4094074931)) (node (lf 51132995625029) (lf 909804096918732812) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 115454627168264) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 1116985077504344104) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 95662343880750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 13960208464) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846266557) (lf 6936777493816350752788) (lf 16846266557) (lf 16846266557))) (node (node (lf 6509830173) (lf 1117015865977405536) (lf 6509830173) (lf 6509830173)) (node (lf 11953868501719538221060) (lf 116560447045686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990891) (lf 122608700784708) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062942977796276266) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033517067) (lf 3293521) (lf 1044932977870307378) (lf 5033517067)) (node (lf 33538124898317) (lf 9150539909450900865052) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 122608700391487) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639370194860933164) (lf 1044926379994693640) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46732801187861) (lf 3424633) (lf 111058459754570) (lf 46732801187861)) (node (lf 1499191) (lf 8855419032465845207080) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 891794096455729172) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 93467883945996) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 131952334995508) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 1008906378532012084) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 15839518828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 909375) (lf 891794095985967124) (lf 909375) (lf 909375))) (node (node (lf 1315106070263595048) (lf 837764092583575568) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 98531217821735768159698950) (lf 1116998268757803072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 945866978798223434) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 12348751928) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 129755526299716) (lf 1204363)) (node (lf 8486322024707362447522) (lf 14630469648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 954876376337989704) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 1004423677276291154) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293049477) (lf 3178845) (lf 7748515319844572790844) (lf 95118293049477)) (node (lf 11142328850567594852390) (lf 864783491727261736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16107962577) (lf 122608834625544) (lf 16107962577) (lf 16107962577)) (node (lf 16040943823) (lf 1044932977064558600) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642899) (lf 113260637044752) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 837764093523214380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 12819185706) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 846753703544717324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270359) (lf 954868685058244672) (lf 270359) (lf 270359)) (node (lf 516151) (lf 123151745351732) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 1044940129259290680) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 101166210285606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3547567) (lf 14093582418) (lf 565253)) (node (lf 15570641062) (lf 864776894657495068) (lf 15570641062) (lf 15570641062)) (node (lf 12175328519691862294538) (lf 119860592590926) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080992019110461608) (lf 122610311397468) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706439) (lf 3309923) (lf 1062952873937961020) (lf 13892706439)) (node (lf 63225878454323) (lf 8855274917277769089064) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361361107) (lf 129755190755336) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074449) (lf 945863679390810120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107144219) (lf 774711505823563816) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297257) (lf 123156845821996) (lf 136901614297257) (lf 136901614297257)) (node (lf 103972048137830297584173128) (lf 12617244732) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8255332411) (lf 97866467393556) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 106115624304800) (lf 1008923970718318644) (lf 106115624304800) (lf 106115624304800)) (node (lf 876647) (lf 936856481008582724) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 103365502009386) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338247) (lf 3195211) (lf 846774592386596914) (lf 40133315338247)) (node (lf 129205167055019) (lf 8855301932278463594524) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300615) (lf 136355548954736) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 801722100888010760) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 3441009) (lf 990899677946413124) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 116559507521576) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 76972190007308) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 7785349128) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129505521677) (lf 864785697394393132) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 11677532206) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 14966997074) (lf 120410684874907) (lf 120410684874907)) (node (lf 16779149500) (lf 801722103438393364) (lf 16779149500) (lf 16779149500))) (node (node (lf 1319069) (lf 774711497837576208) (lf 1319069) (lf 1319069)) (node (lf 125908377182341) (lf 105565599039546) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 108864469663814) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 107764085456946) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11476770955) (lf 3277139) (lf 846777892800528440) (lf 11476770955)) (node (lf 7315365933) (lf 7084324435803647606824) (lf 7315365933) (lf 7315365933)) (node (lf 44535523123217) (lf 81370235961352) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726061) (lf 11945787400) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980840616371454885892) (lf 3539321) (lf 1044949469739286608) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 95669054717996) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960574963908) (lf 1004418175557320724) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130803) (lf 765688910251900940) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914654638229) (lf 12215148598) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504349) (lf 12482723892) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977949) (lf 882810542271004722) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 909808494495481876) (lf 2056415) (lf 2056415))) (node (node (lf 1368103) (lf 981879282806915088) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 119859653066816) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 990902975072010314) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 12348981304) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p32455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a605e80b900510f6e1e183daa4cf0e9c3828119063916ae2c987990b553dc62c385b49edf3dc426984ed09d23dba7b8d26709c213747b852679f1613d486752658e8e16143b052638be619023efc1d7116e05b441f87de850705b4141816aa49307749245261828a1d042518552a4bf1d241b6525da3a205aa2d7c5930b5d496e29c852f15e549663088640a4af1a6434b85da86330e9c08c8318a4ab22bc47bc8f911ed494e308863ca4a31dec3ae524f878600f407e921507b54936342875ea08340847aa84df2081492e0f3812ea493164c3cc85ab238e0eca923c3cf0cce176a922c59b24890dbe1d2836e825706cc0de812aa48b079c2da48079062201a921c0e70991490630c86150f19131e1e880e7098d48fe3a4836ea47b0f44263523b8c5648e60359237919a1ece45487b2a46b046418f515d83d6184410f480fa2ba203a369c0b30545181630286d305fe171410687ad11810dc61d28370a4670e943a48370a463052c0cb522f8cce022c135522d8b16127a159c3a9056548ae2f1862aa4530abc352c6a50d42176a2a2c50d0a890f5e1e183d6a44f01bc12852259426298404b8b2ca1d343a486c8419218543a6212840d21d1488e08d8524a44306cc0de812ca43f17a41ee48499152212290ec1b3037a04ca90dc0d700760bcc270917b2309486645487d2a42f07bc08b80e904461744167521590961f5641887d49597186c565521381ee05b2908c5f30c2247621dec3a303d20ef2907c59710ce21ac48488e30f7e222c066819f0a2d48360f483bea4171a4c1d080b3054148261ca83bea40f164c3ca848d0b59449604e912500a200a2902c3c30bd20f62901c5e7006246aa900c5e70ced47fe40187eaa3fb1b4427680d501fa0b148fdc81b0f9d47e68ec878ca3ef0f342d0859f080947d6397878c849f01dc12751f384aa095c226481b9202206a2dcc59b03d216e27d1c5ef0bd6438a09ac22b1f4504c609881b5026947c607884ca86070e7c18151ef80660f6403387af8f5e210a8e1c39b238547b601983d8a3d70f3402980c1080947a61838acaa3cf020422451e5891a120450d51e390664786484880e8faf24143eb51df823604ca8eec7950b261a4422e91db8d6e457443351d98e8a1d0c2ed51d7946e15bc59e40ab9f4e08ac74540a7814e003c055422183d608828eac08108952b2e0f58acaa3a70e8c1e051d1834e03328e7c6930d6d47363498201054511ce2d080c108e5472e040844c8acb1d2c25f8564a393164c0ee91c30b5a471e41d88b3916a22ca8e2c39f0656470e0ee83b4a3830e7c1008693054606ac18251bf8082038401451bd8232079419d8132a3771d040a28354a3730e943a891b78d2e1e322c4c59b0b1216d21f2c04507c9066e36f80f1059d06660cc81b30335467e2e2919f0ced46d616f84f501aa03fa8d9c5e503f546c6303804f07e946be3f687af92061eba8d6c69d0d8d46ae177827f03f946a625084fea34f1d243c644938856124a8d2c8d30fdd124e06486ad0925468e11a81f8a34300b40648098a33f233c48088b8a33b13cc379519b806e0a040fe51998c9a19ca8cbc2ef04e207f28cac0a102e205f40e7519386be073a8c8c3d90cee463e42288d391e6234a3d2c7a511da1bca8c6c70f024a0c728c5c1f90c4a19ca42ec85d12022102011c023001e0f928c4c6bb0f19461e27080d701fd46162f782f303f9460e38781250a4946061e486cf01ae12da8bfc0ff22fb1fc43e8c8db0fa145ee3f887a50fa203f28bcc04307c945de34d86c6a2eb1a7415951738e8e15928b8c07f01411ea62cd85b88cf30f3c3d446758c2208e41868055044516ee33c85bb0ce945be094916d824e073a8b5c64d0ced1ea6333808b08951e862f087af0f661e843d488eb119a1bc42e0862aa2c31d441b640e380064582070c0e301c2073a8b4c81b120223a2239c6a708e5459e1d482b0a2cb062c0c48764a2c716843538476a24b05c40be809d039e03840f580a3005205c40be9124a2c31b4416247fd8b4211ca3d6c7ad0ff921564548854a2bf1de435b890722bb242446e484d920221723cec79d1099200e4808802a2b7213c42f514f8c9e453a8acc77d0ebd455e08d81ce9fa3193c3268fd090ff1e9443f51558bfa0fca464c7a11191454e31585c10dd545462fa9148909f1e84427514f919e19da8a6c6772297217448088ce8ff3240c3fc514987960f92156c3a905591fde48087f6a28f17fc31551458dd61504396514391621f1647187c4a283047c0918028823b048408e8028a27f045c08a8028877f0e8c1df513d8e8e05342b2513b8166033a5e7c6c70be61b22565c05904450ece1cd83b2956f03941674ab195620ccc1928331156d2ac65588bcf064e2b2a558c329066a2ac289ccef705023f3289bc2811e292f861be8be0a26b06d40de8196a267077c08c8132a26306dc0df8196a25f102c21284211d95416e0f585d10592089282bd05b20ae0ba416a9060a0b70b8482d507f85c241fa895c2dd1fb9415e82b905b85de0b5c82d507f85de3ffa82bd05705ba41fa894d129225644b660c848d142544ae243847d188144a662d8a230912306a893c051224b01540e75123867a0464098512180860f9a88fc0410219447626884e31f19446e018803b006e391a88cc28304f23bda88bc1dd0761) (ReplayFast.packedGroup 6 0x33296fc69325bd4b861299166a5bf4b0495586b4a5bb0d0c8e94efb85023bea96dc1450e820d5a77ecefd05023f5a96cc1b7038a04b296bd1d102dd4b563088220a5a717dc1f045b78b6e1d6c36352d183c61ea2967c14d0acd4b36348845aa597018c06752c98c36100a963d1a50ced4b163ea8898a587055c3a985668d731e0c29346b38d721da435952c183aa4afe3cb83b2a57b1f1c41d52bb8f320eca95cc799256a0eca95bc11906954ad68e385aca567046409752b1816a116a957c8c30d6d4ab61f5845ca55720f447352a9a53e16ba953c1e30b694a961f58430a547128c2a952a18b5a4a7e45988e4a53b1a748b3529b8d4e459a820c69505453dbe7b79040a5333a3474284e91d294a5e2fa83e0a52b033c8f9d1f30d6d1f6e3e287daa4ef21fc423526d821204b2930d207246b450c06743c187460f02403c8070fc948a63d387e0a43f17cc31e521783ca474a45fc1b1117d484606686b523e71f2447351ef8bda4a0a8f6c69b0d85477605a80cea393392c749827b1cf54716788905104f63f2a8dbc69d055d46d607886df05a14676111812d232f003400c810ca24b01048925195875249b28c8c041232946161e19190a2a717848a942b183d60ac28aac3a72469445e1d492289ee30f0c8f7490d83d649da485c5e7233924261cd91c8920f12048ee49058b363dc2481c59524c124063a291b68da70e8436948f98232485a479c1eb242123b61e1921e91c70f0c8f6424f8caa093a470c3cf23e5236e1e29154918f00ec8c248c58bde465a45ac799238922a601e91b4876b0e6c1da42a187420a82220c3c7088121b60ec913a8b5b164c2d643ef878a0fba1fac3c507e90c161cf830485470e84151443d878e10f214fc3a1053d20fe1cd911687630e6c1d843af87360eba1d6c39b07590f661e183d887ab0f0c1ea43dd87860f7225ac3c909690fc61e283f087e70f141f943f7878a0fda258c3c9096112e61e484b889670f24259445b8b32116a3e5c83f0f9520f641f883c904b20fc4124819907e2062400c83f10011f2641f87c8836322d40d840df916a037a3eec8b50fb920c645a886c8f8f22d43e3400b9062002a3fac8310fe91ef641887bc8f6b20c43da47a791521e9a452c8a91149225e454889690ef22a443b47bb91521eea440c8a91101230e47188e090d7238c435485b91c6216a40ac8e310292036471880c917723e445d47ab91f21eaa444c8f91111216647c8858913b241444e482b920a20aa40ec9051039202e482880a917b242445e47b792121eda44dc90911352216484888490cf24244334829921220a2460c8db11d9228e46d88a2912b236c44a48a191e62282439c8f310e5218647988608f7323cc3dc489192062242438c90310e11f9e48087e68f3724043cd4879920221e23bcc90d0ef122fe4858778917b241c3bc4609918e182245dc8c30c1122e646286088b8b22f42e247e9917617123f3c8b90b891f9646085c48fc322fc2e241b18fce06c23e6c7e503611f2e3f481b08f6f1f840d840df8f9a037a3d5c7cb01bd01e63db807880171eac00547a78f4e002a3d1c7a300151e7e3cf800a8f371e6c00551ab8bce46aa949c04509fa0f9a1aac39d06a90d5e1ce83568aa716542a945158b2e145228bc5970a2d11762cc845c88770f1c21d443f878e10fa21cc3c7087112de1e484b6a23b13ac88e5273879649ca2d5c1dd0b55497e1d2925ea2e716748b943c183d20f02890c3cb2241488e2cf9222a48f07b4923523f874a48fa921c3d1248547a630d91e8a40f076c90351c38f32470a8f3c3cf23cd47c636f91f0a3970f3c8e5519b8bd6466a2c4c1e30b1146ee1ce91baa3ab0f3c8ea51b1878a46c21f2c3cb07c945e61e591788acb16742b25175875245d28b0c3a522c144f62c2913c855f0ea415742b587520ad223bc5a108ed09960f6826484d307b4134426783da099a2b1c59d0ac50f8e1e583e287cf0f2c1f343e187960f82227c3cf089d11261e78448888f0f3c2234ab783de2ada238c5a108e111be2d0846e88eb168423a431b874e0c6a18fc3a7063d0c861d3832089870f442614373874a0dca1b6c3a506d90dae1d2836a844707ac111421f83d6087a112c1eb044909ae0f6826a859707bc16542cf83de0b3a265c3d1099513161e884c4843b07ac10e4403879a100a294c59f0a51149e2cf85268a4b167c292431d874e0c72169c1ef05a50b360f782cc85a307bc168426d83da09b2202c3cd080910061e6840087fb0f341fe43ff879a0ffa225c3cf089511361e7844c89930f4426445218b3e1482291c59f0a450eee1d183ba87730e8c1dc45b58b3616d22b4c59d0ad1159e2ce85668b67166c2d945b78b3616da935c3cd24d5499e1a09266a45f07b4917520983c248228c1c59f2305066e0f7819aa31b0e9c8c652918086454233ac1eb0ce947ee34e86c8858b035416291fb01fd0ac610e82230c2a0ac2947c0e702191f8e3f181b0a51b00f41ed47d391521f4c07e47ff91f21ffa945c11b0259223645a888c903f23e440f5169a2d20b12944c69d0d894a1e0ef812ca50b052c0c852838de24a061ed927f909223ba93ec0d5249d49ee0f283bea4f34864477527780a249a411052758c32184439952738bee0f9a938c1e7026549be33d86810bb549b63c682ab039d49ae02c861b0809)) (q (ReplayFast.packedGroup 6 0x510e01f8425009a380e4718d8990961ed40354d2b80620b748d94c8d9a1e50a4a1e85dd0bea17dc1d483a70b8e087c1138225074a172400b826d0b9600641698c8d009200341f194431c5e377c1d283a904da34ac20c80311c6a17f41e294491b120b748d987eb0f3a1f9c46d86550c9e11442258e02a8931b446c44c8d998a32fc64d8cbb190a323432783c50bfa09d436882dd0fce1fac0fb5443a852510aa23d43503f151163d9806aa8871e1c39881c70a4e510ca228de91be210b438e8c1ca88b06e420b8c15183a4f6429984fd0b6a3062a21c7870e62331464d8cbb0e3a105460e543f838e06e41d383a9287e4572a20c5cf089550fe11c8132a87b071c0dc83e5025950b62f082df285950ee43f8852a873179499391b2a86f17bc16e81faa86b46bc0355433a35e07e2a18c599016e06c2a17c0d505b645f2a16c6d1280d220644087f2a8571e9c3f95429874e0ea4a13c61b00b208926cdcd9b284e38d438f8e2ea84f1c943908e429b37366c6cf871d1b45509601d82e722f9508e2e79421802e0892a0fc1890ec1507632d91caa83717ac0fe9419a34a45aaa0bc5f507c94d5e00b80a282db4d5c0b654158bea4a4aa09c07128231fcc3dd809aa81f117c33c43ef8bfa0fbaa06c5552395502e03b8655087d5026038809aa80f1c7427686f08ddb1fc446086eca80b0e941d380f10dbe0b4a890c5f522414fde1d283a927ed500e1d283a92625500607e9279a4f21bc29ffc18907314ff6037809aa7f71ee43f753f98316447a9fbc07f04c945f607e917d23654fd620c85fd009a0fd29f9c03b27d54fc63078402a7df1b5406e84b4a7db1e1c39a53eba2f607ea9f4c1fd27cf1bc49f2c8c10fe14f8e9eb834aa7c31b4437853df954e0cac5c653dd838e06e409953dba2864eda9ecc1c7037204b29ebc7870e614f5634986b4a7a712543d453d18f2e4b8e0ec92e2a79f4c040fc53cd83da07ac15753cb8c721b12996c6dd26594db6014926926d94f2601d81f4a78f459c15982570426176a9e2c6f90a6a1c9a9e1c1bd0ad14cc605b933091171e0c362486b816a222c442886b115611743b493b6a78300c411885ef05d24efe03591af03f54ef6025803300d61ebc1eb52bda57a0ed29ddc4990f514ee63cc93b6a6ab076c2419354a76f076c24485aea76b1bf40898304868b0d148e948af9d0208d47fd46af915e22c447b88c30e5a1dc435753b3a282149a8dfc07f03da46fa9d8c2811e214ebe1408f02a75b4eb484d872122294eb638e872521394eae82382811e1944de89b90548e571be439540eb81de03ac0e753a9897614829d3c00d002e02a20a5c3a50296073a9d2c14b06e14e8e3a68751179e176a9d0c6a7018211d293fd27f0dd54e7e78282731f7d4e761bc92db84924b6a9cdd37b20ad4e661ab939507654aee12483790e82051495d939786ae4e564158834a72701fc9c8c65d04d14d061c89340944b077495d480d88f24b44512480984920de41428809101a478441c82a10ed20eca512cc5d144a122460e538f829648fa9c6c1d924161e5c8f0883307694dc609f857124254d163a093708c8b22f49a246438c86171c32252d783a61f1c3ee92d6a717450c06648e18d4e4a6c06082b311c20844109840308ed4d463ca81db26a14e2605e821905654e1e082810b00511f363e680cca6e71a9c9b95385855a4e0e0e28320a70304240ca537f85ba3a529bec2b906a94dde0899376a6f703941655379824a149a9bbc597073a1bf415c8303104a1de29bad26905654dce06082b2a6e30924905937106ad4d26239922f253521a634887bf0f8e219c47293488b17162c43447cb8f9621ba417c7dd105d4dc64158810a2e301048b8536f808202829b6c25522cd4dae09f8552a6d305041aa536784a64a6e060929a827302643de884a81eb03d409c53659192210a9b1c04324e54cbe1d2932ea6c3185c201535f8fae05ba9aec74504d539ce76a822d1ce54d6e0ef8196a6b30ecc0b793578fba20ea9aac0b501994d4e98083daa6a31a4405a9210a69f077c0c8534d8d0a46b20a3c147029200a29a5c11b0a4d4d2622e84150d6d4d1e16892ea8f9b1f143e6534591ba1ad29a1c62500c64a529a0c14b24654cfe084812ea67b0fa422e53298d2602cc43788670f92206446e9328a6771a4c05988ab116247843e288c32653482c99480cca67319dc46cc7bd11b14cde129828ea66b09247df53338e0e1e32998c69508b54cbe3a6836f265b1b643c6532b8d2a0a82994c27b0d694c9e315932591921fb2991c83b116616ba990c03901354c7e3cd87eb03f94c76059869324214c6e05980cca63322c446187c5115647840598693239e1b4c11780cea62f45cc0cd923ea62b1df41b853138cba099a8abc59f22ad4c4642d88b0a61f041c0818028825704ac0c9530d831a04c2985c24906ad162e444851683c7078c2c585b4a573077495c52a9a5521ad2984c09725f94c1e02183e2a60b0ab415986a104d54c0e0f485b4a6031fd442552ffa28616ba97ec0b30492033490592fba3c21efa97cc57d0b69047608e831ea5ef02dc22e52f58ea615a296ec1e525b904e609c816ca5e71a0c2ed52f18a620fac977c6fd0226145a976c48d25714bae08c831ca5631a4495852e9816a117420c86b6a5cf02cc97152e58082028a971c3b3257a) (ReplayFast.packedGroup 6 0x1fac11a8df08ff321e42e485dd079208d414081f90fe61eec3fc8f6501ba1b547988549089a3e0a3fcc5dd109a3b942e487f905ba3d744038eb91eb1201e2e38401289a11447738f5a8ff31b3c140823503f21fc446087f30f761bc438e8f5f10f20f2406e86d51e6215242268f7e869b17741e48e6b1cda391c3678ef50b96177416e82ef05d2397c7318e61059e0b44183834d06b2396472d85ff0c9e201c76845c58b9217742e3802b001e00343fc8e570d9e035c1e482f31dfe395478b84b5096e142c2a48403089a393c72885fd0c9a1e942e24f1785e621e447486f29dff0bcc3678eff110621e43fa88e923661bc43138c129dff3bfc36780d7096a142c2018ecf0a1a3b7277fc2f30d9e3bd68c5919a9ddf17f420c804d07e53b9e038864d08793b46327827b244d3ae620c8c129cf30c1c1114e5785e608d406b917c8ff3172c2ee802b00221fe472b82351cf250bc78b4e7d8bfa10643154e7981ae08d4a128f191e724fac11a82ed059e0b4478f82f7060e0d6477a8eff0bfe012c13a820d280a07e23fcc0d70b9617740158011079239e47738235284a427473e907927d60bb416782d1217e0bdc18383591f723f642ff804b00de08343fc879e9cfb08d4015942e9cf3172c2e485dd005600440078eef050239e48cd87eb0fde21e44698e7d1d421b542a4844d22d63b4273ec0d723361fcc90c80ff02c23ae41408b0d071e0b4273cc28105b60bb47508eb91e6e0b4473c834d06b208b47938e7c9e6f0b9c16783071d593bbe06b85dd00560f247728281046a07e43f587f30f763cc47779101085a304a798c0710f36026402f8c129ddf304c216841921ee51348764ee58856304a771c307059d236e20c88da9cd3172c2e3802b002200347348ee322221774367910f1e620a04179918b118d368e6d188829cd33e5c7cc8e691dde3b9428584031ef214347c84ee59f223b942018c27082e3de2793c64f03f247fc9134ee58d9e12848c18f2723361fac43c84b501ba3b92793c2dd1dcb0b3c7b04ee389423b8c201850b23063cdc7938ee522293cde7728f369e4f035c7728f2722f6466a793c2db059e41da772c0d70d9e12d444187d505e603f2771cee31e4e43bc878828124353b8e06b850d28a6105c7718ee51ca61b3c14084b51102231aa29c50d0942309ca28c11b0a45513e26a84d31f3151362e485c708be100400b844aa88700fc0fe514d80e219348a6843c9c9b00dc0188e4ca8470104086801f015150163fc87eca6b315549214205803e0292101c203040a48a293cc1d526b1390e06a917a8fb305bc39688f70fb11b5606e86d5096d0b1e00482c69c4f20f447f4dd58f260ed26d1c7d501f9366e6cd85f10bde37526cdcd431c6a33346748d9b0e2635e4a0282f309ea00fc6d1826f1c86231a6d1c0a71ab6056c3679279230d366ea028d9b09be13d47134d9b807e508c7178d9b05e607ec3f992191b46056c080543f802e02926d1c3a5074e50a41654d9b9c5e00fc6cd8da327d550a6008801f0145368e1738da29c5f38bc15f54239af20e941d394230d9a0b32a11c3a707460d2c179803f044e510a6a4c5f31a9149f600f82ca9c87390c6ad51d5857e08ac6434e4389c2035c8bd4e3d8d9e1bca71ac3a5074e4dea717c2291a7138362eb82cc9be30a040fc4de98c9e48026efc54b087d37668d286729b9b48dc3144db5813623648b54805900a1eec9fe4d9f9b3e377c2148dd89b3f104c20b8e0c9a1f0e941d48d8e857f343ca1f82be9b37035ca028e269b1f0a5c147865d04d93526360863a997721543f04cb18f6a3742646c3a5074e0ea4133942304c90afe64682bf0bca17c46e642bf991a0afc6874c95a7aa203c36947e98cb6475215fc2bf1a9250a43c387e91bd237c43989429175e1c746ef47e9874e0ea41d18c951962390c9eb87e9044e08741a580491976367c20693c08fd300fc0fd87f310921fa41ed84e91c5d331627a927c99631e1c6c78731081600fc1d383a3175e0d2c11381fb0fe61ecc6e88cc50e3a32c26c7c7870e66366c5d74d898e3e2eba6bfc03b04624efa5e2c03f178932566e68c95046a00c420c804d277d35266a48d891afe37526c4d44d1b1e0b5ca27803f285237c47218db5081633140268d8907b638d43ad84e31c79513e72182351989363e6a48d8ea7c70e9c1d193e2a89b352416e8d329aff0b746bf544383f6462e3d287f09b4f4d4c0fd4bc5978a07ea15fc2bf1b4d3746026806a9b4f34cc6a4c3a5074e0ea4668c2cd0596174400c8224997f09b414842bf857e35b2650c07f04d9326e03780988fd3102471742bf99a2325465f82bf0fd23282642c8c90c511fa601f9429190a089c3f48c9b0f3a102c42083d8990b512c01f942919363214205827519e707e45e2c7f310920f623f4d429074e0ea410e821f0092005c2e78c9b1942112c205845111b50afe01f83c31a9210cc3268cf3178a0afc3f087e50fd221243fa88d323160f626a4d4290bfa326a679c781074a1e2c1d383a904de33cc2e78669044a005c1324bc5807e50a40fe87f310920f642058d48857f0e941d382bf057a2f12679c3a5075209bc13a82671a3d334611a8cd128523522668c419009a00c4a218dd1286a0e941d191b303f20b6c16b826f19e6369c1cc828103123342a25c3a507525126333808b04d9))) (q (q (ReplayFast.packedGroup 6 0x38dc70d84dd07b901a604781bb038601a468381931a1a35c42cd87851a061cc438e85a902bf29cc2b78c5c80d332e4034845b02be3f643c2859d0e62169c32886530a96133c63746539c52139462646518b3616a462e81090ade29ca2d4c59d18b1169e2ce8e1b0a9631620afccb900d2116c7ec8d710b3a169c2d486510e3a1c6470d854b0ca6057c38b86d50b5d1c5e2ce85a1187e11ec60b46d5916e20f42ce815f064604245368cb502ce0ec45ff8343046a2b8a0afc15f021229b2329c59b0b3a3152328c59b0b3a38dc714854b18aa167c2ce8533189d16a62cd859f0b3a16a471b8e29099e319a2d4cd710efe1c7470d84d91c9d169e2d3871f0e3a36722d3ce370e4a369222dcd711c0e169c22d871d1bf9169e3c2873088b7381c7ec8df909b235c46fe845b085a329222dc59b0b3a30dc61c8c2d0ade042453244598f96116a22bc483016a076c97f80ce81bb0f1c36a80dd0f4501a665c80691b7a35c46eb8dc70e3a31dc3c287310b36167c2c8859d0b423264016842d0ca2344c9358db9184a30e461b8c3308b2115c2d485a70a9e15342898511117d19466e3842d1bae1c742f085ff247501a63c28731197235c403486510e3a3592328cc6514e9082e2cf85a11a2e49ac6f140699ae201a42ff85fd14ed01a66b88e37084200e42f18d1d07ba21044268e071a32210c464884b0f6a0f0c3c2873114ea1c8c38b8dcb1b1a17440348cc7046a3742034cc790fee35c42c88a771be61f9c32a86510ca61de440c91f70092331c117862900d2482c1054dcb9c6e166c2cf859d09fe38a4633c54b18da14cc6334d1d89de138c71b4c658072178c2e085ff0bfa29dc277927f07b929de2cf85a11a3a49ac6f94a758072178c1e1859d14ee381c71b84e307ba21044268d191b963d1c3f38c590b36168421a8c650ade042453a4dcb8b3a13fc714854b18dd36362cf859d1eb534662cf859d0b861b346ef8f5b1c5129de01c85e30efe166c2ce84ef07ba211c4608d1909fe31bc638856f0dd629dc36686d10d9e1d841c891151b0d346627785e30b3e167407384cb0d9a1baa65ccd710b3e167471f85e1231613348ff8cb91b96346470f83d123e2363471686d108421c7416e92829a33462c8ff91a9197335c471f85e10f0a3f6470f87311c5a1c7468c842d197134668c3859f0b42489c2868de724d6346465c923b809608bc91d52278b3e314a8ffc02d197146860229272a3173d1c70f8e3f1ae21e143988e2d09a61c7462651878b3e16842ff85fd1a3249ac6f3517d8b3616742b8857318a945ee2f2803703f91b562a586d4a22b039416851118be2510a695c6cf1a551e8e43f87a2a1ef495439650f1867a04ca877c77f0b3616742c790ed831e1d7a85fcbab148615bc5d450798bee4a4a7ecc4fb1e8d3ee61ee9301288537a613d8de89f37167c2ce85a10892111c00f85d709953e5e2ce85a10116199c2274f938b3e16747984f9186b20e627c3c03f279e0f727c2c0b726553e0e0e481bb02653e062a08f7f9122210a3dcc1c9037604b23d8c7b90f613dee3cb869103b212147bccf6307693dde3ca848d240e3dd694f86b69ed71e5c1d74f63a55e20e27adc0e709953d1e2cf859d1e7b039c2624f3987b63cde3d288469e630f448f84f2785e607ea78fc59d0b423c6632d84469e2f0a340534eff83ca0d1c8e94ef583d608f2778c05925913ae619e831e9caf4d9431448078bc2501a30fc02b1d723a544038e570bde133417986cf0fa6187a776c63f0c821a6c8fa4ee58c2239e275cc04501ae39726efc0711bbd39ae14088c69cbf0b741798e5e9cd3183c200454984fa1522733c0ff096e21e43e74e6386b20c1c1654807900e395a72dd43b0961393e250856b1c9d3966177827d03f9395e0228e5c900f201c74a4e558e3a14fa728c7470ac5393e2b18e478a96311a695c673230d201e27082f317491fe632e86888ce7486430fc8ef0de51526176816122fe07f225cc65b0895124e333844c87bf4c940fc434d808601142fb83df0bea124c1a644af872e0a5a249c00d001e0044015849309c2135482444938926513c7c84493892639b42698e668927172c2e485dd0b8e12bc339861f09723e0c11a8281089607e422887eb0fe61e7443b8eef1efa117c2498f88897317242ee85c70972134c7bf44b9889a112c11a828103f21fac3ce84511dde152443c84d30d9e1fe425c850b08063dda3fcc235050207e43f5879d08a23bbc26980091eee08d414081f90fe61eec8d0845f1f09187e7cd8f810d9e08d430f844d08961fac3f9854908a21e7443c87b31dde3dec201845f0a163e1c25c842b0192001c03446738ce63e6c2698f928c3f08d430f8d2b1ec519ce32682350502171696381f8895f3bc42698eec869b00ac008800f001a39a42e2834d1dd212bc609842d1f25187e0fc827d04e63dac79e835905a112be2e585c90bba171c3fc8ee5046a0a040fc87eb0f3a19cc7c484af1f06112c22f84511dde3df2257c235050207e43f788d30fe61eec3f5884d079201c43268f310c3e12bc21f4673846a0a040fc87ef11a61fac1e486cf100e187c75c8e468c3f19343f386730c3e304a723c4a11eea100c8c182ce91b70e4416848078d9e08d414081f90fd621e43ce844d0896152422884b70962001c285840311b63d1a3fcc5dd0ff2) (ReplayFast.packedGroup 6 0x488c94580191eb613e40ba810ca5ff1e4497f411f8a4e047c290547b810609a22c5c11307d61bf42c55479965a2cfc23d8b36a8ef161496754758f2216baa39c47f166d51c600f8019018551be0928320a197168c8654e479c8e393c20c8e5ea8db044c28a47df8fbe16b22c5c58b08b9047e08f84c8a8d7003420041518ace158c0a8923ca8d30e0c97452b58f324ad441f54678f2a16baa32c57d0acd506640f8304a1d343a4a0c5463a60a073aa30c47b25d1517e01f83dca8bb03b40e750e5a1ca1034864545b824a0c7aa03c7f503f14fee01f81faa1d728345dac47f176933ce01f8cf2a18f063c6d24edd83be029a767c0ed280d3b1607584c8993700dc64d93fb03f139b67368edd1d9e10247624e6d9cda431c20b90da9cdb103421190ea9cbf397c73682db1d41516617984f51b79515e27c93f8a8ab100405e82aca8a750b402c86a71eb9513e5da8a0d09062f0aa21c055044550d604080a4a86746d419054318f224a7aa17c15706e550b602c8220a84b0ec4a11ce270e594b9e3be92e6a8333b6c8978ec0a60b06fc98282aca80f0d6c16853518f061cda58dd35116360c9459553eb8e6a190a9d1c34327454f7e8c788eca7470d1c3214855801a4e8a3fdc7fb10aa46c29e3c04102594ba60ee92e8a77f119402c8400a74701f40bb80a8a72720dc9c5c81f27694de624c936d83ce1ea2988d3110b5d216e396885b11f54c161af808726094d961af826aa6a30ca41998b12a1eb453487a532b83ba4a7a97fc1d7253d4bb61f58516a5d31e64991883ea5cf161c3ae52df8e3e444a964c18f014d4abe3c18730a53f14f487bd0f70b5d4a0e1078eb8a4e71bec396526b91ee237a92ac18b2845037603880dca47703a41674cc585be331272bce5707b1002607f8009013548ae1538266a24b07ac8924065806201926f9c48b1be534ae2708d2aa4534f349b646a58d4a4f1a913c77d274521a623e8868a30b17a48c24e3f83b238fa375c5e70dd5152601b854890d711fc4354c958d2632526bfc2e71afd47fe2429350a3fb1e5c96f51f783b24b9a8f8c2df23f9431627490c49ec3182c7b04ddf83b6377a6dec5f11b7905be2b7816e98ef179463b4df1806e37c268ac2df1a29469e1d291a6a39b00e41ee51a98bd245aa8d1c3a12861462e0ec931aa30f076c976517f87424732873c5f121cd3af60908ebca2f70e1c96046538062194a75cc1191d71393601f8e4ca2d3079c8ef483f8f3220fa89ec28b272543be2ce913ca1cf00fc1ec46d58bc61b526c4c4e11b11432e56e848315c943162f6842307b5430e2aa844ca1834c14132506d81c204327ecc70f26f13ee6305860d0f193e6e03f807b22cd3e6600f8011030a028a7cbc1df24d93b2e02b83fe880f101c20f84132185101e76584071d813df60de81b503253d8632b85f30bb53d7630984009eb71e2c3c1859f0246149c7acc053039d3c7e78f8a2108fe310278fc48908f6286a761cec30912121c5114ec39442122c62d4ebd842a0c7a75dd0351c8b3a340648f0c9c7f0eb48f186d29c5b3aec7168e45083238fa716cebb1c5a3af42088ec29d773aec7228f1f1c7d3aee7168eba9e3f391421590c09c7f38fc8654e45883e3912766c0d51a453b2676482db05e641c2764cf8905ba3d72727ce4f05ba0b6c7be4e4f9eb20bcc8364e479c8e41dc1798f609c8f0b7416d8f989c8b109420690e69c7f10ac20990c49c5b38b476a840b1d9138b620e84071d990196115943300c9389692091270445387e99682d09c37228443e4e0786ee0dec5234a4586ee0dec5224df98cce022c2c2844c9be71a4405a883b10721f1c41888c325d2033a6f7c6c9047e1a641124de78d3e176a6efc0b3091a4e2c90349098f3224226ebc0b5090a1a4422e4dcb811215742264dbd807e3ee26d3c07f04d536963be875c9b3b1a447bb416f827e075c0b74d8d916e20f48e14d8980760bcc6954d778b3e16742b78c4e9a9b167c5354d3195da14cc5774d23807645fc0fd4d1da7be2dd268dc00107b534669b190ee9a2b03543689169285934462cf85a11a9a49ac6884d1387221d82683c0e5021932e600683e6994b06249b74c79860e2ada637c2eb1b1131962ff85fd18ca34542fd8c6e98ef08d40fd40fd807603f2637c59f0b420ff2633c59f0b42327c9358c8298cb167c2d0926b0bfa353261bc031286929de1458a7580fe02923fbc189014d1f2e01f8da68f4701fc13447238312447a38cc22d1a21194626b8e468957012c9df44a98bee45e21f6d365245501a60348d710e320fb425584a91f363892255c59f0b4217fc2fe8650895312ac2f2859d0b4212a4323844689573e5c39180370fd6194c66144a987921f9c3678e4487db1e8c327806f00d23e5c38c8723006e35c42f2808f052616742d08f9b0892111c6af80170b9e47dc6a685fd0792167c2ce85a1167a2cdc59d84ab07da12a491447a380d23e5c6914723850209cc69847199e3e01a222dc59b0b3a1c62034c0690f72116c01b8d710bca354c6bb82812832194c645445b806e35c42f290791a8e116c42587f50eb635046be827d05de45ea22dd0790b52116a38cc18d0b1d1c5e4268ee68dab109447146538bca468a328cdef24d6346a2d5c65d04d516a627c8f4688b735c422d842107b1169e0ee8799076a471c2d5445b9b8e)) (q (ReplayFast.packedGroup 6 0x3be2a9bd353202d54d6822822d1f5154ce2f98688a19b139427190ccaa6315d4940c8a110892f162f88bc49faf17b401e84f525021bd256ecadd15cd3f567ea8f5509de3d127eac4f309e2408277ecefd1fad3ede77d8fd49ceb39d411a822b1f6d54be30a821ea5431e5495086b4aa5b2b0456d832d15654aae95594ec9f633ec4740552b9c96108c7834efb84ea3beaa94c27522712b76572848115b93f5e7eb82731e65549e5608a81070e28aaa92d2ab257d548e7fd8fed084a3a02955d2ab29c93e3626a84e722113b8627684e509a63e3273ace75045a3b82779c22b1de5394e2fb8de69c9339241168e52a6a744442f8803f26a539be1188e6ea49f035c26f924eaa43444498090e69cef17bc82a4e71aa4239c411982291ced39c67388eaaaa4308c47d8c23504563ec2870c5e50bd617c4870551f8c2a0882738c22d1ce154762f785f12041546e36886f2aa333f1c13a9046aa2f412427a8f4caa2b408480c84ed1e8954467d595111d213eae11a822b1f55544e1198e90aa2308d41168e6e9cf709d473d550f9d1a08ac7d4550da04a40642068e8c880f543420350dba1b65436a86842908363a12a86ce8b0846405a86dd0db2069542e81d82751f8954268128e8d08324112a83c60b2a0b17cc31f55038a5e30baa80d5011d1640e42129016aa03540420e842b1d095406748841f203901960258064a9df3a3411a9044a96f2b6c56b853315a53ed6a5b85350a7a2bca739cfb51ce5444e8418ea7084a423a885cadb15a214e456b4f5b87fa3d74a7795010ab23d6a882c6270c4a317a7dac23504563ed277ec2751df9436e746841f20313b6626884e91db1434e88290db21c6134c8695105a20a1344274910aa20b444c26e9104aa033d74a77801909913ece026804b1f655366026804b1f494b1e14092c6a6731b7ca6c40998c9e09ec0379339013153fe7f68fef081a3a02a7ec2811e153f367e694fca25f43a489794f99d22108c80e512f885a44bc7424fc184ea3f027e1c2751f852f76a7c8a57164a0e045ee4fcd84fe09c47e654fd9f7e09d48084f638f2e3d8c96054fb8ade311aa7cd4f9070e0dec58f54f9946a0de452754f78f161e24a7ac0eb098902a60098021015153cea3386211ee953c631086b6a9df1e0c309948b291153b63cb83b4a9d74064a74c5f119e5539e788871f1e2953963cb86b4a9c7410c80c902f0ca240faa70c387075920567fb90450e3e412214fc305102a0a7a954c7952551532e0ee87990b5e471c512549da5564afa64dc2731935523692f949d247d4dc60788504a59f079c3c194ca905f0dfc8dd882f26e141c6a3f948c88c3197c23084469d6b1e2c3c4866104da41c404181ce9d5f16043ae447b940e11ec50140c38596007c061420d83da0a3a027c04f0419276e2c3876081870b2c00c80c290430e141bb89da8aff15fc9674815902a2082713ceaf1d691cae713872a9f130bb47c454df83ba16baa12c6870bb543de3c886f90a6643da061c0c32849537623f8bf8a9b7046493854d981e21322a6bc57d0eb9535678f8a12a147046485154d38df60cb499554d1822606c2a67c6fb065a439294fc1db253d4cae3c9932aa53f1e44244929ea99b4d5c20054cba69611943d454c983aa0e1487254c781ce13faa62c0130042028a9abc00d26ad5246a1482d0a8bb0dfc5ee54258f161e24074945ca6231e5c1d85071810e3b4a218d311086141762b78bfe97cb0b5c8384b95a0ba0b748594a5f8c26101252aca55172a2f941bf8a5e981b1e443c98c0ca1cb1e4ca1250a380aa52d2757d0a3084210b475750a3a146108c75b4eb5a17242842128eb49da719841364407880e439476950ff9da6432421290fea913184c1fe53b3a9124eca87cc1ed052543ce1998bd4980f43cc86490f90ca243f25f9cbf3180e14d42978bf09817303c2988c0a970f17cca484a5594aa29241bd8b8694ab0e141bb8a54a96b1e2c3be87892969530e32f844aa98301f403d81cea197432c4f454638f161e2415382a928c552fe90480a6a3271e2c3c494a928f6464aa5ec9f108f627aa1adc0ed06b60b2aa5dc053080152e63308268a96f2bec2988af4a8d7021c0e74c098f064d2ca3585b4980f2fdc2968c0897e7302c5f9853b180d51ae309946aa96b490411254b385a20c82a58c3d1079613faa57d4870a0952b60df8372a85f07b40f789a1285e2632a55c10f064152a63308266a94f15f498154a58b0e4c0a9c2c1ed03d607bc9c254a3870a4dc2a50c20127694efe30993bea93f182c31f4e5f8d321a6c3c1947f02365224293925700361002727cec91cbe104c727547d83ce1a6434d8783269616d4a35d46b28f92c160f5823a8dc313043704a3183b6120c2d746a98ba2175c35445658b021592517ca31145e0dec5824a31870a0ddc5184121863a0c6c0908220a93b054c134549b897a1492909c13d06fe484aa4cc1eb03de0c6aa4bc6610f4552568da9182a927182c31e54918c1618ea6f3c6570d111a8e3518de6868b07a41a25481a9022cc459a852f165d523e108805aa91b52242ed548b8a4a14840918400a9130f441e68520a90f07bc1e886df0bb552161998a7aa907520c5a9853116a1520e29e8535169d5206a4085350a5a2d32a40cb470a762d422c5c47f016a162aa3fc4bd244551f63c183fd0802) (q (ReplayFast.packedGroup 6 0x10e42ee803324ee211c44a88c110961ed41e185cb035206b40d787ab278201ac113822b049a1b44af18ce500f21e6c06f88bb04de47a4161d145010201fc693424d905a165c3ce859907e21fd48d5881b078617743ba87730ede06a40d6824d05ba444413a866d06ae1f9c1618609104a0c12126c813035e1dd4151882d0b2e1e742cc83f10fea46ac42684390bba49dc40183c30ede06a40d68355117222ec06f800b00f2193c12648bb91fa439a45cc7750ee606a40d681af04ea19b403c87e70f36037c45c47ab91ee165c3ce859907e2213421c85dd006649dc3da83c30b961dd43b981a9035a4f040358227045622ec873826f0cda1f9c36887ab001601b4672914523d33374678d5d919ad339667b8cf119da47a4672514583164dba873c84d0872177493b85cb21ce57949ac87730ed6165c2c99144abcb170c8c255e38c9e09d48c255e189ea0bcc00142c38da20b7416152058bba238c660803f24095776aee95df89d213bc71555dd908e228c2ba8d68abb713e49215359899a13a42778e2b1c324d646fd55d989f24d622bac5950b2615d2873d0e710961fd44638ceaa4ef13741ed92772baf16542cb86cf0961386e2ca85970d9e1364aeb8e1b0961575e2ca859309b215d2aeac4d31b89574eae98dc50852325aae9c41f083632caae8c5950b2e137436788ed24ee12c2ae7c541009a223c3ce83f08967165c2c984d50a8212ccae6c879111d572e44a8852ab9301ec04087fc887316642ca864d08710fbe2cc859707dd571e038843aab8b058c2bb44b38b2a165c06b84b2ab87213444f55c18e06488a0a0c5950b2621f4450857480eb200c03a825102821e6aadfc55909921314383934a887f193421f55bd891a12145d952b583ba4ad2a6ad4d51832120c60855bba95251243fe55b9874e1c143c655b78dee1e0c18281ff05654bce33e92f281f71a7407d53438f2e4d0a249c08b092556d602c95b4ab2f18cc31685da840b00441025127a24e08920f4c1e92b2e4a22adac61b080156c63858526a33b0d849ae41e98746166c34e83c1241a3a7498181e92b62161c90487590f1a3ee48fa95b52b4208e433a830f2339568634e91752b420abaadad2dd2b67173c2e48640ab630e3490655afa65a0b329f4c4091d0d3a761c9920c9d3717bc9f44e999d3a3a6c2048e98ab5b005c05c822322e956ae14380a68db71b6c36b878c8a531c1c3c686db0a5156a614692c8ab4f17dc8a455a58172459aad1c4f725a5568605c826aab3f304c61e83eb188952ee734860f297601648ba559d8c22088a417c2b9105d566e1a38a72ab3319d40965597a41a07a43ad85b4ab2b08e492c472b83b21e4c39583b4a5971d241b9504183b211fc96540b7816e4102ac9c69504021b4aac8c5f30c75563e38086ff0bb5509633f9424a57b49bc37f8732a133076495e5093a126426426e9086ab1b1c141a08734a52b076405a87970d22121494a54338e1e50caac5c34122a956262c385b2ab0f1c0c39852bda57a033aac2c70525050aee15d8302ab07125434d86c8aaff11e436451d1a3a205a28e7c7952afd45fe311878f0166473c407917eab031dc435b557f83b612342d7451b8a36015c201557d8e06149a9bbc32526ed55ee2f688a90da219ca9a1c69301664d0aabcd4f91d1a41142129018aaef412482784e3204153e6a7c842d08423a12abac6170f1955ce7dc863aaa2f545c32155718c2208eaab7d221032555b677882b30d4e52220a4c10702060ea493481cf02924c3aab5c621155d55a60f582b4a1d743acab38a0308fa281aab3c48b090a2e62875d0eb174155960ec9524aac707641d955578c421a4caab93c4aac307643cb8df30765557e34982a3101e53c63c794f0aabb4af406655178476184431d4be197c2545c58683771645545e1c1837917012f865948be117195456310872c96332c64a8b9514aab71744a5d4fd59faa406c82784f51e9d556624293d0aaaf49ac35b55558806014c3fe5423a8460ed2aa9c04507c555463318446aa9f16343b2554d872649eaaa5c77d0d8955263be81010d895256a4a918ca9e71e3c24394f2a86704947ec9183285a50caaa3c77b0e614c8e3c981dd238614f499155458efa1b1a9ccc6330c5a4762150c119064106761bc82490f2e1a4c0ce82a10342069c9cc419d90224784415883306ae067495f55439f0a4cc44188816820318bc31a91d881f718e436440038202000c07d55418be6173c32c91f50c7950aea1581f4aa7f13d49a94fcb9e2209cc7e54d898bde362295dc1dd2575540e35e8e52a9371c1ca4d4c0d8f1e3032a32c74728c92e1e35d8b86a5ef1a5497b522b8cc248aa862c033218931de0188c769be317ac6f854778e8e51daa3fc70728fd516e387945aa85b186ca16538f87224e3a22cc59908b11f4e06b87d29ddb1684776534389164d0a619cffb1fda102c7f74c27984e540c61c852b186554b61958bd6a96f54b45eacbd5065e0cdc5e354538c2a514a7dacfb5296d2f565ea832b17ed54f62328f5caa0f1aeca83518f8ce2463c1ea4725902a1c843929052aa7754a489c82731e25540e61385392a053ede30585f50c7d309e6148c2d0a66309a795cefb1f6e09cc7954b19aa2a13a42758f5496032c641008b00a23308dc3ff88369df3446477c55398cbe111a77cc28104ea) (ReplayFast.packedGroup 6 0x12b62eb84ac9caf178c2ff8e56abf30a5c03f8290abef1e0c36447d38d0a0a42163c4d50fa509461a782c704a157d62d5826701060acaaf9c4450ff91f2e2f887caabe340d481c871d207957be3818736abdb40f481a84e9202d0d361f1834d07c157ae3818524abd3075c2b785acabcf1844a3755e58cba0a2c6d355e3865e2dbaa3ac1db28e951be08c94429e2709fc13e8f129da31c3ca3746d59fd20b6c7aa43ed884a0fb436a4805900a3b42256c257222d0f2602683c90f3a1e6c25693f49cb7396c9fa55e1867a509a285c50b09955776331855b0899574e22f95b4ab9b18ccac755c789264a6c22455c3810a118c22455bb8ba2172c31d558b844645740289166a89b13f4aa95441a89a117c8a4800d001e5104200506188be10027b6c55509913d5e16e82ef05e63d5a7b2cf6505b60bb48304f659eda0b5c7b25581841e0acaab4c7052b15545637c85352a294b061bd92c084cb099405d95baaab301c40b3809aa7ff4ffc9ec540189de47329ffc3a507460a349ff53338ba2172c3204e678b3e4cca72cc393077d0b4e99682d28a931b3c06b9400834317bc72c40d181ae152417685bd1ccd032e06581a101a151ae3c78837107223dc46195810e59139e27384e51ea94f0e05a9558a72f0dec960813d272d4f061c983ba9d8b030436d8ec4a6d70994041946aa6b30cdc8e15309845208ac7404e6f9cde3e7a7bac6930f2a473c2468f74a5eb1e548e7848d267549de0e99308a40b188c11b51e98cb611328e3c6310c6e176a8a2c1ed21cf54ec4b04fd781ce1492797c4d109d23cba7bfc5cf0b9218f273ec5d50b9a18f272ac5cf0b9218ea721c1ed2ad136a67ec942d28b535fe1d4869d0f1935d631c833f0e6d33ce2fa860f0c8133c692b86c499cb17ac6ec8df0987717fc3144c318512500a611d4250ebd2f1619582011f3d26c6327867691c7167c2d0882c827304e447148cd8a1a4fd225bc0d709c21b3c25b48bb8be2108c67948b98bca08d432993251cf922760f3812c910f50b406095b49103473c8e394ec90ef15c49b548758aa621ce44e888690e3495c364482d8c1e0ff2409c11b250d1eae0a681df03251e869e4803b1c8519c61a383ba88db26f4221c1e727a50176412805c881f38c42768d0887ab1dd43d540df81be13a427284d31b9215546e140df9b8a13742778e190aaa38aa02ec5990b260f54611805d01be103c2148c9c81bf37842098cb280bb164c2cc83d51846017406f860f0ce101762c9859907aa308c02e846d08010f562c983d5183106b60d68dc487ab0f5422187a1097601741f095d28887110c1ea446d801a4524ae944438f4211e441684430f061df423593c30a49110e08d8479105a0fe41e687a100ba164c292877b0e0e11b43fe84430bb6004c8a489b1102611e4416805d0a4a1e8422183cd0b2626f4182446d837e11b42b4482d8a4614840e2878308e9209623c936c9027037c40947a188f24db43d048139c62106c6e747a18b26165462a474f8e8e15a23a5c15725e91ab63a5874f0bb5182634d87fc8aef17bc26c82ef1c79123e02283e6884f17b493b43d58b2e164c62843c381121132182c60d0e0e176a161c0430102028a06fcd7b01be1ab416184270b32164c2478875112a0f0a161ccb31af6037c2f0842b07a906b62728dc8828301e40b18863114615da06fcd7b0bc2017430480df1aea05040d683e726c646840158cdf199231ec17982350e3a13b43d0806b000e4fca0d6cd7b00ba1334161856b252613dc4128305102606b2412c4cd1a023864aeb88830ede06b2161c05d058612461f28502858735ec26682c3060a22643fa805d09f645e466481a318f50b0e02e917919bd050630480df1aea01746bd85990b260b0c94991a1099a13ec41281412bae32b470c80c9060a12444398892904b38ac70e83050fb35734aeb42c38c12037c6ba8d7b05861f6426681ad10260c147158d0109ee1dae0d1876b1c31204e266888f113221e43fa95d7102613dc0d18d049027068c67e41ad899a32cc65b830509ee223c0d68cac8fb3037c9698d748fab32cc2768c7e8f5734142768e2a858715ac16192d28eeb13942798d008587140c2ca859705851dce441876f8fea068a3b5c8812bad037e3048d451af6178406f46558b32165403b8655088106be2e7868880bb01740d785f50c1219c67188429197919b621c95c30ae91826213842b19650f5611a86ad0b32164c247887110ee234446686290b7e19c20d7c05d0bea17dc23c8d630d9606bc6bd871d00ba0f5435685f50b2e30c4ac38c3a87ab17dc6ba43c38e3a165c2c98546860b165c2c98e548587305425d8c16849b13f468341af80ba17d46b741a9a40636a202ecd451af606a402e41ad90f2575a0d4c5dd2ba6037e06f8d6283470bcc63b40df8b2e164c274871d07aa3dfc29f40798b321654ae3405d9af6574c2e585c91ade17cc90288411096577442687f500ba330421c803f2ba2328c6568555281a576c63d8e6b18fd017642188710b32164c6ba8491091e0324420884d0872177401992770b96172403c805d19e62f14137827505e6037c66e8cf11991037e1618cf9281a33f203cc03310961fd48d5856b108e22543ea85dd0ee606a40d1876b0b2e164c03c84f505e635fc7eb95e10a821f6203cc59710821e742cc83f1109a))))) (q (q (q (ReplayFast.packedGroup 6 0xe24497496b86fa0dfc495494592b225b41c0892c928307bc0f5831892530cc41bb89449207046cabe437383d654421b5c7950d2247cc9aa42ff85fe25ac48196392c92126a17fc96b2c960bfcb1e89c50906592449442ff923a590c4b581ef03d607b49e682ad0f061df40df938506e60bfc4a2894306d6250217fc96b05fe4f343c1938513024b744bd49858a4e26124c0c96b279a07ac0f682ff25ba07bc3be82ad037e0dcc4c6896f06d70ae47f042ffac96164c4b5890303d607b41b589c9295a47fc9e682ad0f061a2c056938505fe2602a56c36b03de07b41a7cfe1069e3f124e4d64913810dae4b5964b06d607bc0f581ed279a46dc156877d295a26524e2c90303d607b48db89c886d7240c0f7836b257247fc4c88753138a15bc9c78936a3ff55844d4436b920607b41ba836b132259344ae820d0522023c33591feac9b09f413f91feac9758e44b58903138e590c4a9964913aa1a442cc81ef03d607b49e682ad124e58f43c1877d015a06fc9c28373130e264c17f92dd13450bfe1cf81ef03d607b43cb81d91fc23f147d3835105fb0d4c17e82ff117d59260f581ed236d590e4b581eb03da46dcb215647a5960e62b22c6f70641590e4b589032c865914b1e892909062722b22c1eb0155590eb1c81eb13aa58f40555641816a4262b1ed63912d6240cb20963d124d5906b1c896b1206123424289c6ac7f246c48c837b121d461e8c392b92c7b120448f563b8996140a6f9c1d90f2e37ca724ce4912560dec4ae4e4986f20e1c4974e43866e188c7bc436b83de07b41b5836d037e1df472147db8fb63922481c0c10d4e390a439c873120558e64b581eb26e607b48db82ad277706dc9dd532389124c8ab1bc1dd2a4958d616d8168ac6707b49cf56318cd643e2a62c685298a43e2b17c1ef03da0e3c92f562d83da1f4ab15c1ef03da0e3492f475382ae1d4a9dcc79321314bb661e8481189522161f58867110a11743b892ec93a7274c9dc562993e627bc29989f08f4719943d155578316496e04092e49a63496c698422d8bfe1794116862aa9632eec2468a089e9f3d342738f4ea43740cc81e921b1e91528624689fca8db2e7c4848b88a78f554c096531d8f324262984d2e525154bd6a88894ca42754445665185a78e028a895d12b20251d4600a874d0ea2565a8a2d0f92289450e16e8e9aa23b00cc8c250d189d2134c86850d589ca138c26790d4a15f198c2264f1b9e3642bc0b18f688ea707bc0f6875306e542de0ea81d312354296a62820c81a305840684f798f2e3de26f9cdf329d942562f683da9ee7076c79ac48d263924f63cc893c9e5f0a1c8ce49af8dfa26ba251c4a31abd3c962b992129e4318e43994a31816a120c91a8a309cdf025c1248ef69c074c247374d8d90da4bec36949d78efa1d824e9d14310d91cae37483330e5527360198e02937f1d241c7924c93671dec3b049af894651b24d5c48d0d6921de26e8876865f189c197929e92970c8c8e9493d9b1a537a26ac69b0d890f3e2c6850687971e3caab40279f7a09d47fe401d83b64bd200ac01d13ae1354b1489ab248a27344a5893d004e00541e789d30ae20f2a4d6c327294113564d594b087a3079c48243cb821a26ac1e583d1223a3dcc26a90d09297252c4d592a7135e26ac95389b313564a9c4d6894b93560f2c1e8894a84830d2431c824093773cd427484d1212926e63cb86b6935726fc4dd89ab0a5a161c4dc49cfa16e134485249b3939e14ac4d949ad939a14c44d649bb93ae26ea4e5cf2f1e42134c79249af9396273c4d7556382da558a4dfc9d7137e58a64dd85311355589e1158e7eac4b1f5c41a83aca4f3025c93c53fb9f8e09cc7864f2d83861e32791cf2d1e454c7e1148fa89f0f17c49fd431b8e0a0c6a6bac03700e24c7a4b8c5f11f0d252e08485008bb300c42f585d39bb207e21e6c7051ae9007674683cb079a543400e822720320f4481f85d31fee412417484dd0f95174e74683cb079a543400e89710bb2009c82482dd1fc60cf4167401d803a174c4a5822b04623ea47fb8e791fc6412416e8970ac4717c40fc56218ef61cd2303c119068249c2027c607009d587e39995298ef61d7a7b2c66b2a513d5e7ab8f649de70c3c11147db846a3bca0b7c7db02dd0ee60c7953a83c307841ca83b89ca33f9416e904e879f0f3c1e88e50a9e70e4c14b4fbb9f7609cc78052f18a7a53ca435c3eb25e214c4435561d8e0a1cda86bd10321ae137488649d7879a0f44a2849cf87a214dc29d852d13ae57044e74cbf818232fab0dc69b08dd58669aa92fb1f09458e0609162a72b4e548dd56178b8e17443168cf0a4eb1c1418d92750241585698395530325584e5659372a90b29fca428a8ea217077c0a55091a216424457d853b15dd424629e853715e10b8684882e1216558467618accac1f1d543c6560d8db61322b05c4890a7a0ccc974560986760c62218c7950c4214f421847df83ae15bc3ef56078cca0d8413652df8cae19643c64f958be24b7a7afcf9505ba3d7ab02c7550a11580e3828734ac0346743c655ff9da257ce0789182a79f02ecaf952df807e4b7a642c7ed0b7e321296fd3cf07b5443e96f910ea117077c0a4812ea10b4dcc33c4af58a7214ac57a4f35a10a134c8454f2d9e5e3cb426e8f34abfb19941b755fb8aaa1412afac65d2be9) (ReplayFast.packedGroup 6 0x4cc497b8f85016e01c40a1854d1962013a0a1c417009a0f1c0548375144a20f4419879903b6164c17f80b307421de428891b110ae214400588612816050c2b687b713320d540878f97130501de054837505fe26741c88397131a257c12495431f0a10cc408947710564b6c4d0404f805a023c17f81eb03da4cc497b8f85016e01dca0588650f5a1ef4027809b1f5602ac360953a99634cc497b8f852b26105ca058cb110c943e64e081e30042004c87c93cf002600840509144a79f02a49e2c75b248943e634280a321f14e66b1a8f00a70f0ba45d753859e4a04b29c0cb9d173e14ac5cd4f5980ae3d6225fc4bf09fd4b8e04b92e2a62f055c98b53758116199c1345345a83a11343318762a68702fc01445838b064e0299ac09f013a3c7a987d42d08e656d2930c48d03b64982235c65b0bee183c8a4800d001e1004201844d08d60c14356878c9977010c05243f399760fca979c5d50b9a1902967c6330ea21ab40ac40658bd6019295ec7470ebd49be27c84c6a4d3176c480863aa4af14aca655229872e06623fdc7fb009d489e017806aa117184caba487390e626ba00ac0152115484600a9424a3f30054b0b51f3802a4dd28ecc0152b9912b600a84aca38f00548e34c23802a308a356c0150d590c1600a830499e300546784871802a21c28dfc0152a91051e00a8146820300540805193802a4e628a1c0152579450600a958e829300540a4411d802a047289fc0152b2d449600a92f28d4700543514f61802a3d8288bc01524511a9600a86a4a1a3005498750a5802a4e1a820c015237d3efe00a9226921b00544864f8d802a49ba7b9c01524ad3d6e00a91169e6b005489248f3802a23ca797c01523f13cb600a91d89e4b005489f4f1f802a4502014c0150051176e00a85da9df318849e24ef78cf2571ca9c95a49d5f00ec724c6d1228538560e08f2c8e4b172c3924e1383ae3c92707c4e521a126e634989b8865f1bec1974e0b8f1e54526fac7471d5d22060ee88809b7f3c7ca6a42bb83b24d0a088c1110575361605a90409aff02f4a4742fda8c60bf21a8c1e706a1356601f96229a531e64a6f4cfb8d3a56020d0c037034133662f6940099530764a764c098b3635fa4eac6ff0e61269603f8f2e8d3f1a7c9e7405d80ba33ea4cbc05d1ab1265602e8dbe92ef0174654497580ba384a4b6c05d1b0925ae02e8d2892d3017466c495980ba38524a2c05d1be924c602e8e0a925b01747074809802a0a6417f92688fa7184c7ad47258ba252ba1a9c3230e490d469678c0885fb19848c9429d8666532214ac4ed1f1908360ea94a281530bfc0f6820d295a4cd405481ed0fa62582054c0a924120a5214dc14526890a560f68295052219ac147891d01520a6c0ed81d912590a6e0f5820d1f4207b47df94ab1a7e023c054829b053a1e543cb892c853b02a44d2879903c6275214dc2ff053652b41a9829d06a2083405483a105fa20244d2898923ee266423c92d113a9202605482ff1e6a484423c92d113790a5610694ab052a52b417f83a103de07ac0f6891312d2257c059869303b21e5c95f8fbf1f4234fc419835106a61edc17e88bd021e59144ad4295a95a083417f81ed266908361068809052a0de41bb962d12b10a5614a8809041a58b44af837d12dd24a60ec87bf0f8a478441c86d30ed20ed2404c29503de07b492f820d131a58b44b5895c863709c477b420d815248241064295a41202a2106c0a903c6083417f8809125208340f781ed24be0bfc48c899512da264c0ec8693070612344ae829529da0ccc192831a925308340f781ed24be0bfc4988919132a25b44c981d90d260e0c494848d12ba0a54a764931841a0bfc404c1ed06f20ddc4ba891512b225dc4cb8808841b02a40f781ed24be0bfc4c6891b12de26941be895f041a0a44047866b03c6268c3ca8f72925b078c4d1480983ba0834148808f23e502a649880a9101252aa054c931015227147a1480990120b6c496493183de07b492f8809125e02a44a2892d06ee3a744984809a14a20224e2c02500260f44086497981ee0f444904809901207bc0f6925f0042004c9c289132c7e2712404c0a9241a25e4724802100264294050956112c2074c17f80b303da025c77c8808aac307bc0f6925f2c662572a72c57d248925e685281ef03da497c4c68021002602844bc895e9c934e14724837b070242944af4e4983de07b492f9385131a42947245385a41a02a28f1ca2523c60a8a4cbc79512ed02a685280a892830cf44a040a9932e07bc0f6925f05fe07ac054895d1256259c09e81d7270a52ac7d08353053a0a6ca72895b133249ec4af54e5857225629c2c1ef03da497c4a249998b260bfc1d081ef03d61e64512883b106606c49c288bc815307bc0f6925f128a02a4b194997a4f652b44cc899706f624caa56c1ef03da497c4c7499783da3efa407c6930f2a482c40789aa92f30e04b19431b92f20c6c4cb42959072230c41d87c705fe07b4a72829523150d5641991e110760e8405981d90da60c040d8424b86aa092c1ab431b83de07ac19f831aa95707bc7ee4dad80ba36b24e4c9c91f414e1637b94aaa70305340ef9380a3ff00e49fe51f38cd63cd214ac66b011e0a52302c1ef03d65822125c24b0c0927261158e82938b0284b194981811e58c24b5c38312d925164a2896b12ba)) (q (ReplayFast.packedGroup 6 0x2661d9804f01520dd417f81ef03d6026418c8323067a39f41b9894712aa07641d6869310722524461848b29e102661d9804f013209ea1d9c0a10c0a25fa050c0a105fe0074100807502de0d0c4a64075803a07bc03a43a183de0c067f082dd2079028617b82ff003a080405042a39e020b7478a427b86962ac40b740a1803a02644a480a10916255204cc099009f013c1a48b0480eb0be41748fe8809f3bfc00e81ef24ce0bfc050847926da013c10080751311028617f80b301520dd4180820112f626240ec82a30d2602849c692ab27a209ec4ad430185fe02cc0548375128e25540ec82a30d2602849c692ab27a209ec49f401d83de07ac00e42a386620c944a1424b83de00820b7c1ef02bb3ffc16e8fda828712544de40998b9a07ac2ea863b047d01de0ed80cc80eb12344c3404f92aa2444246895280434dfc73f401d9f3a0b747d74001923a00044da847f13510006054837505fe013c349802100ee02cc03a80012aca4f44a658a2523c620ec41988390f8e4784461886d241626e4016804b0c9e09ec00e407583b602cc3ca869310de219c99488190f9222ac46e920b0546033c06691cf27aa1adc025802d0c9e00762ef842d045e19dca2288d68003013c03b81430042076c17f87950b261a4c9588dd70132007400092a1255215342a7830080030bfc1d98435086e0f1c0598001240e49846ef8d9d115600b402685df0bfa226c33b919f119e1cf403a83c90aa5000617f83b303b615bc2a6854f00024d540ae87c51162519a000c3c703b60bfc05987950b261a4c0548375074200047ba94671462177c4559319005a01348f08829117a201412582a280030fa43ca859305fe1a4c1d081ef03d6000435b915f11ca237437b851123464784087816f0545000630e85df0bfa10541b9916b119e235c468879d0f7623249fe862b000214cc1fa43b3886e076c05987950d26482cb0c881723c222cc3e388dd2bd2033c9ea86b7005a177c6da401d804201dc0ed804f0f2a168c2c986ab05fe07b400e933b0b5a15342a7815d011e0c0424d8efa86030fa417f8693074207bc0f58c950d6a191447286f70a22468c087816f86020c844c2415d83b60bfc05987950b261a4c1d0935506d61f343df88690c3a144c8f088bd06e60a8c18087fa813301dc02781430042026417f8693102e482c958879511ca4f5435b85df04ea26c48a5940a828702a417f899d07260e541c68963126e49dc4c8409983b60bfc05980a90f8e033404c899d07260e544b18097126d02660ed80b30f8e03340678795116616b48e7859307424ac46eb8071082e0264289852b036205742bd889f109a10fca05880e813302cc349809911ba478490582a32816456c8d840998d264f5435b843f22b64fd203bc04f00421e5405482ff123e01dc48d839507260e344878913123224540eb813d04923e1440b88b30fba20c48d194672bd2384c97b810f0a26249449083e9124612ec2914077923e008417f804f0d2602a41ba9187144a0774a92883b106620e441891e111864cc47c289b90866177c0a1890f02de15bc48c940b049221348a7402185fe0264027802101520dd403b839507260e3449d892b125e0a6ca53893880ef0264010893305fe02cc027869301520dd40f6839700ee55949e8866b011e439a04cc021009e02a417f890f123e249c1ca8391072e01dc48c891304920674aa1873b0e8210cc2bf89248043013c0108753123e249c48c8779122604f417f869301520dd41c990b7123624547b1879723fa0ecc4bc85df107620cc3ee91e102d23e1401b80988ef304f417f80a906ea09247c2881123c220ac419835725821d0448d94a712491d4e02780210ea6074c17f80b30ef203343df91e124160bfc4b08249131d1de604b89608ea702a41c9804f02b607bc05089a312de27142b180f707a2267a050c2ff01661a4c05483750141158e7aa82dd1e7d0d5673e8372814355944c093d0804358bc17f804f02de056c34980a906ea008400980a106aa0e344af95650cd645121aac04f02de074c17f80b301520dd404b931b27a21f043eb802102b6004c05080a906ea07bc0f6838d259604dc9cc896e82df056c054837505fe00840f68013071e0e34050891312363d948fe404f86aa013cb17898e809f158c1aa804f21f21de44de893303b602a41ba82ff02de1d4c04b931b0f8a20e4512898d0e9250ba0b7c0a906ea15bc0b792b912bd1de61aa962b131d1d4e4ae875312c905be0ed80a906ea0bfc04b816f2635158e1aa804f21f202a4487892712321d4c492856f071a02a41ba92b912350d561aa804f298a27021aac355009e43e4054837505fe243c48f89271226075c09e82492a863e142198817102222cc41891a310564bdc98587670e761d042d685af124a15ac2b985130ac6248425d892286ab013c87c82ff06aa271c4b3893b0492074c04b8f8525f64c6a1aac021009e004c050835505fe07b449b8e6f12c50d564b082ff0492586404b8932809f02a41ca89c121f202a41ba82ff009e247c493891b144a20ec41893310866050e05482ff07220e5ca3b891912264aec492404f81520bfc03b804f138e0e441cb899312ce0924aa18f8508662044a3b882b273a2742027c9b505fe02a41ba879923ee289441d87c710da00b441991e110624ae4a65815b0d2a) (ReplayFast.packedGroup 6 0x1d740ee866b0d0a0a242b9916702be15bc53886912a49057e62b8a6d23fa2da20a2c59b028a167462a856b0efe16843ae8f1908aa357a0a2c59b028a300403481bb1cb105162cd8f9303862fb45d5859f18a20e6c0af83770946317437c8793028a20cc21b83b0828b166c2ce8c55028a1d042d08c41039a164441488bd06ae1a4434a824718b64a745b544a38ad61dfc3b0859b00d22eac7c981c317da057c1bb85a1188215ac3bf8785072e29bc0ea875d0cd61a1462d86910f2e4c4441c87311186187435841c380d21dfc0e1838f06dd057e0e4859b0f0a0c8c18e8bd9064a2eaa034c59b02be01a45d544558a96354a21acf311abd01a6034856b0efe1d72034c59b02be01a40dd8435064611548e98c0088ab0c8c2cd878506620ccc5728f2118b910d62cd815f0b3a31543bf856b0ec2128c1ba8b3f00d2073421a819f08aa0e541c88c0117da0eb43a0883310524e741ab8b6b048e4a7222ac59b02be167c628843502262f643bf856b0ec201a4340867b137a2cfc33b81cd03921e1496e8cfb067a3ae475e821707320c7482d85da886b166c0af859d18aa1dfc2b5876109460dd422a8a6f0a9a2b9496e8c0103aa10d22a6c59b02be07c459f44558b36057c2ce8c550efe15ac3b084a306ea0e5422a8c00894704fc0a28a6f07222fb222ac435086f076451044358736166c2d08c410b220eb441d81b1016a28820b4d05d14b1057e0b4860b02be10d42e68a3687db216c217415f82d2153421a8069039206ec93692dd0ad61e240e6859b0b3a144c6a68a6d14b2128c34a815f147614cc67d82b3149607fc19693b5104622cc4468d2908aa4bba0b4c0690ad610dc2d683ed0b3a05a4302454d8b3a1914302854d02d31ad42b6816916791ad659c81f115bd1536034854d0b5a19142b583ed8b3606ec0e185a12c2a0fb46df86b487db089c3898639069235c46ca8c9118ca0fb235ac1c3037658542cd85a1092e166c2cf8cab1b8238442118c268c8b1534305c1c91f2d16b619181e1064601a43c2859d0b5a1814305856d17f60ccc1988c4d1e422b7a305c3230f0a16745ff8333066231647908ae28c0b2ea42b68ba48b5b0c8c0e481bb267d153621a856b0a2635342518a730a9a181452c83330b59181696e85ad066a28b22a6c43500d228dc2a68a5925ba17362d681f1145915362a683830b5915360ee839b1a9a15ac28984a314e61be43c885330b3a29b43c485910b424394974883f0c3a11e441986c3117a3c642a68dfc89471dfc3c287610e6a18141ba832314b21734530443580d21e142ce815b0ade35dc2898b3d086a2ffc1c384a318b21cd41918c170b9b14c4a3044a38b3a14cc37c8ba90b3a2cf43c48333053a51a430e957e886b16742b78b3d02b64b742d6816983e22b8a034c7850b3a1ee407984a302b6144c2d6860b0ae610d42b781d718ae2cf434883890c8a2ffc302816918b201a430e85cd21ed19163c2859d29963d8c299861d0e6231620b4c1d70f0a16743028c590a66519c45687d702d204f45f5838d1b5d182e2cd80f3167e0e24322860b068619de0f88ae48c8b166c2ce8c55027e316c59f8c0122f6075441d87dd02d2025c51044a38c8a19dc3dc85a10946042435a866b0e7a15b459c8c4b187a2e949768bfb0d220e0cb1b473d8b3a2cf46238ba917fe0e0c39e46b58f7204242b5867709461dfc3b1837507221ad439ec59f0b3a16842b68c4f18ae30fc5ff848124ad1ad62cf87850b3a168459c8c4b188a311c61e8ba517f62fa40f887950d221d0495d937715be2d9c9418bd68947166c2ce8c550b3e31440848f470946312233bc56b0efe0e543b046458ad6166c3c2859d0a2635345378a3714e215cc34885ad0c8a29643028a730b3629bc2998d648c8b166c537877f03ba0e0ca92866b0eb9182e0dd91d28c0b0d1c39a45cd8376252a2dbd1d7167d16b62cd859d217d15fe1798e288af715ec68682dd19dd15ee17982db1b2115ce2408a710ade315a21bc59d086e15ec2b994fa8af729b42b68a688a9f175c2e586888a27166c2ce85a1187e31042b78a668a2317dc344446d801a50fa21bc59b14de166c8be8c48886b35dc6a643c98c7209121d9c3410e0a55a439b8611044204c48999196874313243a1876086ab0e942cd8749211509ee1f183e1001a171c20042518d4e16841d48ec4849750b47ec42418c1617d4a448401293632e20b7c6d10bce193c37988e91006206c1284143817602fc85240a18be200fc26e8f38809f17b42778f3711d900764238843118223248a9400192e607ac000801d25e64bd200ec00103de499c00e824b009e253417f820100c625f2027c2ff1222080448b4001809e07ac12089c3123a25040b7804f014200040a1846d05fe076c3c889a9091214f42d788b10f8a44ea0a1d2dd03d608fc4d4861d0df602a494f814304f6268a0a1c61d0df64a7c054837503b2533c2148143074109ee34d849503ce16da0b7c04f0002245c96e898b12f602a41ba897d0886582c4c340a1809e07bc0f583231dea18e496e831902de0284199897a82df0bdc19480a193160c944d340998e061cd203acc370ca5013e027807501320d54488409983d608fc03a85cd0baa18ea03ac04f05fe07bc9338917003a01d4100816f06922442027c1ef03d6013c050809913160c6419e835512ad))) (q (q (ReplayFast.packedGroup 6 0x243e4378d8492031ab42b348f58e8e0562471c6412b6616b41d2826c917b22f45844751874a1d441ed40db919e036a46bc27f11a309f479948cf8a7a14d45df42ed85da0bbc7aa48cd9ebe0bcc16d9074917f520c59a8b310a662cca45ecb110a622c3a456c69b293d22aea5e847f09122baa28fc51f26c122a634994f090df0cac100892890d3122449e486186f2532a42dc3a70232073a42bc34929b5214618293b2907f09740a9931522cd20ae15281ce90470d648da45598a32155c2ac83db00ce54f240ec05500a2073a40cc0f10dbe3b8a40bc425046a1f2a09cc033027120462f09146900b17b4946480389ea22a490a90948ff718040b881ce8fbf021c0e747c985e654fa3dcd053046a3a523dac2a71da51ebe7888f07084a392a3d6c5eb03ed1e365588a9b175e0cb454f406780ce3d623c4c06721151e16033926888d7019c235477f80ce56ba3bcc06725bd1d8e033960c8ea7019c885472980ce583a38cc0672c01005603380148de7019c9b542d380ce0b4a378c06729e914a603385288dcb019c70f46db80ce55ca0a4c067029119de03394c08c8b019c36d463d80ce449a305c0672a81180e03395b88c03019c83645cd80ce38922d6c0671f7116a603391a68b43019c996414b80ce052a2cfc067208103ae03380ea8b3b019c997459b80ce46522c8c067232115ce03389008aa3019c920454d80ce3cd2286c06723e912d60338f2e8963019c8c444ab80ce46e2251c06722dd116e033916c81c3019c07043db80ce1e320e7c067039d0ec61189512841b191457841c983aa0e14b12820c8257077c09541c3a2821cd20ddc0671eb210020a2c5d10b9618fa06dcb9f0a662e7206cc53118d5019e305806680d303247b840679aca036c66381c9037604b42f780d900ce01a46b585a9195e1b3c26981c30de223c43fa83b11932116c0a243b180ce01a46b58d1920f231f48cd8cc2828b326401f8144838701a46b585a9195e134c1d840d980ce01a46b584cd198e17bc1ed81c3193200fc1eb8847118203642d48e3d195d03661ed81c31932320428284a1039a03620e1c5ef099a019c0348d6b09fa13dc6408caf00761b3c06b84a3096a143464f8c6711c635c4632871d038650e2251c4cd00ce21e44748e3c87b701a46b581c90376116c1ed8c9888b70f4c204857288b314e42978bbe81431b3c05043b180ce166c2cf82f5977614cc5db424f8b9618f206dc24f0f0a0bd406d873108b10bd6033859b0b3e13349c040db9f06093c22c80db05ea019c2cd8b9f00ce01a4484834717110bd603380c91405036e2cd85a101b636fc17a92911a8d0bd617a8cda81b700cc1e9824f08b21c4c2cf859d1afa036c36886cf07611166033859b0b3e2e745cf83f58a662eba1edc4fd02590bd62cd85a1092d093e2cd85a1085a105c2148d7111c6125c6ed420b806208ac25541cd8bda33120a2c067193247bc66340db80ce351c8f78d7c81b3167c2ce8c8f1e6232ba033c20b0946093c22d80d9039206ec09680691ad613f46a381c9037604b40348d6b09fa16b426680f30e320dd433b860b007e17c41ed8841108e1e7444a80671c520bd4663850d119a151440e804d0a821e4447a83f50c061ca2033c4cd0be200fc0e481bb025a01a46b584fd0b5a0f6c423889510821e7438c8f830f1207340338caf0a9a1514183871d26f62adc6b883590ba208e48b3821e80cf13342f8803f07b6211c44a884b0f6a1c640348d6b031a03cc0268dd100ce07c406d85451abd036e372871b1abe211c44a884110f21e7438c83750c1601a42cf850d07e212d425885410906036c95a87df1472553452d40d9839206ec09680691ad6093c27e845b0b5a0fa4266820b094619dc2c88d9118ea361c2e68d81028a1b3c018804d218a210442588470f3a21e43da889507ea0fc425a84b100ce15142a086010c0602d406c80db03b6120c38d84590aa222fa22dc1c9037604b40348d6b049e13f4105845b0ae715cc6b888e3193e108c6dc445b88b607240dd812d00d235ac27e8d4688b71334645844f1a21093e38c80691ad607240dd845b0259082e38c80691ad6166c2ce87631a0606342c78cb500d235ac26684fd1b8e093c1058de3089e10944718d70889f00c43a983d6849f01a46b584fd1b8e133465a80310cee362c38c8f830b3a16842d683d71082212c40187b51ba21bcc113823503e2345c6b883070d6a4dec55b915d002e0d642eb82991a5a113c1278dfc8ec70bcc71b4573884215ca3a9c7af0de51d0614094e88e7b46bc37947199afa0bbc6a046f38062012c115806a8d6b08e477244a380d235ac25085a909451ac600f826a8a97105c2a5467785ba35f2322caf515f5182e1918f828c0b09d44d8454b8a1a152ca1d93ee886b17c417384348b5b16b465a840d1b8d173666382dd191d16b620b8409193115fe308863e8af70c1c9bd45739b8e10b464c454d996a320c657854b8a1a46c2289c0371d3504e60648138894716742cf857b1e6215fc67f44558bde0b74a8d443785de09fc0fb87f10fde230446986f30b86480221ad45f26023e1a1d8c4351a6d0b7e16f957a86af3e1c2f8930128bd070e0ff871882d314d463441459b0e14346c140698ad61dfc3b08069072e05120afc1ff2ad105161ba814500d215ac3c4877f039a1674289839302d2) (ReplayFast.packedGroup 6 0xc948794efb882e420277ac6450a4938f671e9353210d3bce9f689669c0f0e3c1364c7181da073a0b4c16918e136be6d78bee97c7046c9a587870a512976445873694a7294c52e8b9306fe2f8a52ece07070a2e12529ca5d1c0e294a772c7650b1f4af42c74ec59d2a108c8104eb78a763172759ced3002e52d2758c5d70cca34a41ed4eab9e3e1492334cf730cd13a1e05491932499036629b853d01b139f607587629cf72c9459a8333161139de08083da9ccf1a047c68f2d1ccd38f684b908d08323aa269bcd3728b5085e0ff82bf03d6085a4e2c9c507b51b5607986d49c6f18a49928d589c531a74a974e25917e24fc3bd89c49c3f0cd46f18b2a9c2702242244e11903a08825a9c35d0dc92cbe98f8ff68a732cbc29c8b330a762d4a29cc5370a722cd26f1c331066e2eba5a8c9d50e621dec3808f8d0ebd2d3e3a4875e969b24f45a94b478bee45243a3800f23d10ebe3c983ae8a572d1c2958b530a5e2d3a295cde30a562d425a3cb4d168e2d2a649c2bf0456324a6fec5331b522a22587c1ff043e154615f855087eb2c441fa8b0e9bc714e45a3c533168d2cbe5978b4d0a7a2d2a6efc78915e9092e1258ed0947b04248d046c38efa1b0a1c0c96724c50de61c08a3e86db0de41c38a3c829f0dc40a7891506d9376e00f84b892a30dcc4a84dd7885a3a1a6e3d5f70e6137062848c26915f15bc60c43b1876222ba6c1cacd1b062d7a6dacc151b6a3072294c5292b62176a6dccf1504e63f3a6dac533183136be5af8acd178a2f42114cfa704523fca6cad02105ba3f7a558c3a5039d04d609a8e848f1b2ac43c6440580ae046c2024d91a2263644215841f21113646751841d1d55235e46b8f1c9b170ba43e54d878bd213bc8c74d8384022f42097cf25005203840974d818cca099a6bec3a70bb6269c2d081209aef2eac2d38b8a9ae319941ed48d191a242ea6b5d00108463a0a6b2caa115820c945594d5fa55e1b126a9cad315a214ac56b4d4d802e08726a3cccd050235ca6a0ced11a6f56d47ec478d8f1a2ebc19b95e29a63306495c8bee9a5b403c11a8e82925f24bc7368fc1081a39ea694c60d0e213466ad682669a2f350c64384251ad9085e10b8cda9a233d0c17990129a1b09fc8234d0384e2347a67fc2711f7933ee1388fc486374e7c13e831a996b09bca018cb499df3fac13e8f0299b719ec3408f2d14d9331e7898f0505024042662c63906920912661cc1716be30645f792bb17cd21c63408870997356c41124cb59a3e09cc6664c9183fe0afc3ab895c8bbf178c2ef901e8bf717ec2ff85fd08023e925e7c31d19221e0c5e74cb1989224245fd4caf8bd639da655cbef127a3062652c6771949327e31786bb0d8217cc00085db1b7e196c3fe4c998b4244fa648c9a70639323e4d392ea9917071433a82b299074c0c7da4c818c6618b463ec72f096931d6043936498d74e0c8ba4c6987ca04c2633c51907b519a633485da9883310411d4c65810e09aa62dc78f0e59315e04084769883184431e4c3f8c8a141261bc65d0385303e2f987570db5257e2f9895e97db0a9c11d4beb8f061cd25ecd5f323192f3630795b0978f0e941ed874d89561d325cec787038e149a5b5cb6b1d46106c7534b6b884610a48414b3d8ef62cf24c5c98b0de52da68a0873096372c6c1ed43618cca0d8259ec669134d2c6e3c484030e0e3e32582d18d1de10d861b0826695f7191491e4af580ce100a106cd3104192bc640e821c95d7154431e4ae38eb20f6a54dc67b0d021d5c536c9a707b5296e3bd835d063928e61d482af22ce01444e34a3180a2088a4e8d0a502590bfe34e829905fe0ea48a083da938f1544111474d8e9a176a4e2ce670e16176a4a3c947181d270e0e281b7026527069d6910e8dc31ab437049bd81d648f24dac789080126a61cc89152595269e38687090bb5268e33183da93430f4424f499f9cce491a4ced5f5055d266632e85da93270a9c4b34991a3ca282a4c7c35f073126361af80870b55262e1af81ce93131d5c1ed4673978e0ca45fb451f80ae147a07fc67301fd104e3a185da8823104c75b84111d65104e4c490ab082642c24c4c989082310442158eb08e67450439949898832429a4c3d3512795261630c8ef2930707fc15f85a1062a1de42ed474f8e9e163a4c0c77b0e6525fe0c28179039d167e03f859f26dd25f6a588bbc92f74a6c24d459f80fe16440be80550b3d25e60ef915692e7039448a496f87520a9c308896e922f245c859496f8c76259e8a084b4803b1c74274801d218925960f180a692c70c1ca1349618d523d824aac6bb12a9257e0d7863a92bb1544112495b8cee02924abc7490d0245041ed84b10d32450a4aac0a90c5e17cc2ce85da92a7051c0e7494d9e5a1d724a3c3291799250e58d8b03160e0cb45d74941a9fa40ea004c16300121fca49fd34b117d24ee785827d200d24e63c186c6801300d490c87bb001124de0ac81ce83eb50440fa46d585e61b52497cfc3205124ae2f7803b1e4d24a69d78ffc924f46942dd49259e3e148a491d5cb0a7d248644a853e923f0a043268ce481b7036c5d7491da2020b74837491b93e2279c29889ee92333c2c1398fc488f711ec505491785e63da248ac5a1059d244e8aa95690c1a190200dc0190036005c31692ce8ac3158470a436986d209aa488d1190769)) (q (ReplayFast.packedGroup 6 0x3a5c5659195166622f476282e929fd22f6701861117aa3a5c8ca88bc84bf380c308946f026606dc5ea825f253a580c10f425f97aa097c8dc91f517aa380c308946f026606dc3198e2f0d8e47cc02c87350dfe491c23b8496a37304c4701861128de04cc0ef81b723c618cc0f58eff23ae499c8ae869d2371097e0988e030c2251bc09981df036e478c74b8bd5198e097c8fac6bf0d3651e487f425f83d6588404c87350c0647648ae825f273622f2599cb2516662c54598832b272622d28f9d62121f147be8ec8734a3cb15ac48451d38c1e2bd25eacbd507613e4e6f18bf7066a2e225eace2f0262190c74b8e030c2251bc9318133036e077c8f18bd50d7e3e4c8df88bf231a1c3c8c18da907b646d41b2929ca37f24a48e991be9f27190c0988e030c2251bc09981b703be478c0f292631d2e2b2c8d788bf0dde14e25eac1310c86380c308946f026606dc0ef91e303ca498c74b92f32b6624e45ea8bcf01ca475c45f8539127e36a4085930f00b23e4c94e51e3a74e167c94e92d497ab190c701861124c624e4a37813303ca077c92c85f51d2e2b2cace8407127e4e9c5ea89289c3f378c70f8b06a3af331c88c8398a3a708c41408e92a37f08c472551b98732097c77951af8f1a24a283fd07f230e0ba480942f585ea2eba74bce971fed469e23a91a3817e4b5287fce8b04623fca86cc5f524a50c7e4d3831e9db7516c1fe8ecb0c2e0c7a15ac6a7056910ae3818402883b43fc2158edb083a3b02215c42b083e436215ac0c10569467e308958aa13b005c0ac881c824304848ae509b9e5e108c847ce930502392a2f1c5e30bd2426a83dc1ed186d2486423871d12411bd6a2185268ddf3f648c8944309f2494429345bd8dea16f43775059a11e08d47534f6785de41ea756d09d05e60b747b38ab720b13a5e1188e8c9cc33ab416e82f31d2e25cc730519b903a4b528cacacb288655f28c8d18315961484291861928853a9621184091d49048e6d4821d285a087c09195b0a31f183c31f518998e20b428c3d07f1fd545f648a819b01ca140a8bdc6a308dd235e47b8e0a91a3234414088d69f130bbc7c450e3942212145fc5069a1c60b74834516f965224245a5509f8cfe42ea646c4e909a6427a0dec1bd191945b60c3817b039d3abe757903482df401c81e8fe11f8a05bc81d516b830605dc0e7514f9f7220545d74b3d8f062cf2638c0e918e1451e0d99464a287179499381f8a277175c2235105953e24f45564e7da186175c7b645618ac239f2558c0ed01d22ac41664fb985ce3d041798ffe8c472ebc7dc8aa10c462e827dcc6272ad52b9e7dc910515ce188457451278cbe113288cd53b06b2331a889c78327d5268eafd85088cbf197c4d1510f93c22abc2468aaca21713147b7506d84de41b2880cbbb0b4e2e327e1c555098926467e1803d00723ba2173c2e705d23d521efd44f2b7a2642116c22d0bca0f7a3e4d017207a1f247a450f98c06271a879ce491fc1439e0729370a1cb3c0416850cb9e920bcc81e50c99efe54ca5e2c3a70e0a1de236acbad140a12345d546b9978a158e36a85628a531ae42945097a12e4dd285fc1b708ed2e765ce89c494db0e9c53650bb8d0e2da285bd613274142ce91e8f6e84cb0994a9d4f8784ae3e1a858d29b245e458a855d5dd08ed429e2e785c90c7d425e9d08678978b36f45e24eaf9e9240f47f084ed1d5d422e7a484f3207942269d58f2709da44da840cb4129422cfa836d3752a75093e2e8824e89af135c8834b6396c62b42827cc49143a1234625501baaee406c80c84ef2085406e27484e52035139e2738f4f09da413a82ec1b90321416e65a8989063541062f9863f0b9e54ca305c60b2a6520561a988151ff61c747ff5029aa4243227e7c6a308e93f0e78380351e893f063a48d8e9f732b3460e862318353eae9c491169f4b29c43118a729f2f54848004f93811600a2401d0171fc240f44018f489f1b313456f8623189506be2e381ae9f0f086c2ed4f83aa423fb21e3c0d5078d3746786827d20151c36384870d224a222a646c1b50321167e646859e803b109400e4139883e04e2034c41f00d128be20b8dd08e570e1c97142d9823252ca0b7c2d902dd1206297872a86d712041b5414983be05221b6ca2f07060db2454c48b1151258635d8960900700f440146058bd6181225fc581097d3be63c78ef89eeb4f348f944ad8b9212b27b8d649237d0b7e27a82de8e4b175c39246a580021a927adc0011eb520fe05c883e87af00fc1eb4f69890a4ac26bfc1171afd2636144898c9ecb155427b85c9089a007c2e584c89ec71a0433d80010bb515460ff85509aeb074cab143c7878e35d2357c78f0d5d1c661d187188a9313842a449ab8f2a26aa7afc38724f110c6243843081a300ec0684ce5850233927acc0ef2b7d3d1e0ef956e8c17195c3054f399e823fb43e48ffe9e6f3cec1398ee89e6b432c5724f33967e27f45938b37090624f2597d3fb165e2a0a798d18d0436521a686cd0d20153cbe80f82811e0d3c9e7a982811dd12fc66248c3d09062872334c0010cd12f4e9ab829293a712244e94bc5a0423f7c7578f4496c72d8c5f88bc517a53c7605490d1269d006e35f801b07b53c4e149826d1e030a4c1ac8296993307bc35d8c989afb1aec3088d7c823b526408e45698ad213dc48046738ce6) (q (ReplayFast.packedGroup 6 0x116454686ef1fed2a362fa92588ddf04c4082810b08b21844a37813303be4f74013826f151a17242e586ef0ba6048c11080db002e2aa435f8591230e0c5488a8a5b07b52aa60138001179e028c87246ef951a172c098810508b218449ee8acb043e0b3c34e8df50dde132c06d8d2909fe2b8c82b45919fb6164416e8ffe951b496422c45d38d3a3eaa2c8c59d1f0514de0008f872539116609884590c660f94000845923f202640989603242e4f7490e85911c06359429b85d3151a0064201950c951b246c20191d3001a077c086491baa1a35922e9c4590b2204c470185372c0600043198713004e09bc26681050386175c1678e8d20923f8c80c80331c9114de90b81312c063594000863301321aac013826f123614dc08281c30c8e175c16785d3155a14c455445d3951a108c0308fa30ba641a2546c2e905aa3a8245dd0bd2142137485a45378a6e354a2c8ce0300021164319960327ba1aac013826f0386191c2eb86970b3a16445504459a42e22ec2fa8459151a1e3222cc4591fed22ee22c8131242e009c7fb88bb0f1a455418c945b0e12183407290e514f254349ab840288b304c4701800116d611642fa8cf3178a1afcad98be31f692f1649c954526960dac1064b6b938645d490b833488b304c470193dd266642447da84cd020a516c16784590d7e16745508e611f3e4ef46ca44598262009c137893916d611649118ad709f216947fc4b2fa696309a579c9390e692b3e00096210e6a180c8ec8acf043d2bb67528efb1d452b3e12b919e8deb3f6437a4ab58d3a3dd2546d259122529e67c98ac115420ccc56d43358f1a36a406d8fb5066a0cc46058f92945f17d424749278bd6249c0fc4a27aaaa20b245dd1330f19116675388bb21050bd65d7845905e926f62418bba8b233ab42ec8e60805b17dc1f24027804e1ce401383b1005a16424d4c4231659009e01389658bea31a2013c027005a45a490e89c327ba079c099885b23a6045cace8e0315122a04a86852d120a2a1a2cece811fda108c7fb43bda48e1674917402d877a1ce401383bd135200044b29245005a1d6c18d49a9877a1ce40138131248a50544e1921d004e079c42d8133022e56749ee916923a604c41de924526da22cca9d8f2f275626a45f582b320da11dc24c49a983da270c90e81e710b604cc08b959d1c064f748b491d30d5647bc56686471cda108c6728e4a8fef29a404b8a1c877b1fdc1de93c5004d1fde01383c1243a270c0f3885b235e0ef43fb8130920f279c04b8a2a917b1544708451d8a3a26f21dec027077a48744e181e710b622f43c68cee91cf33fc7f548bd92ca009a459c18b014d097eada8eda804f009c39c802704be1ec640a8ae88f2b2ad45628325154d098e13190a48b232054547451f8a3e11da1b5c4fd0eb90a7608d8fd92b62088a013c29d2082009a016c5f3186d009e14e80270c3a097c90e85911dfe00b494d88bd2a762a2c54689df14fe29e424681db0d2626e47bb88e511ce15ac3e3883d23164afc1ba816726b6289a016c0271dfe164414e861d04be22f4a9d8add15162a344ef8a8514fe0dac3ca81db0d2202d494a8d9d005a1adc48388e511ce22cc418883d239e3da495f8a2f0f62556245ec5910262097c05381891f9a2a0a1b5ca8d13be0dac542486b8936250229bc53715e614b457745378a6214dc576429d804e04c49ee89c304be487400080992c0621ac36086bb1dfe22f494e829d13522a2c54489df150214c475d49a980021aec45e8eff0d8218b418d89191b7e11d420191d30032077c4d4429d811e0104a1a84a90ffa436c14e89e7159e2b5c5608a9509061e6467d91f690d704c401396030132270c12f8591253a18b410f886b2a762a2c5448a810a622cba435d291014e04240c4818b1f9a406c54345918262097c01389c30b22026454193ab159a2b942988ae0853b2a2c53e8a8913be2a044358a84804f009c8648027053a270c12f929d0d8235f46d48bc517aa3ed49fd4d7da42e009c360813104be37f471780a71af938be084820d0f1a3fda6fec001004e1aec08d91df179a06e473340278c860a744e1825f0d564a740138edd2a762a2c5478dfd1f8e411c7178f0c9dbb009c5e2d133014d009e90b829d0d56097c0138bc52a762a3c53f8a7d065a3ff47818fbd1c5f193c6724027804e2a2c5478a7f14fa2a2419685331fed009e3c68026978b3b748ef429d8c8604c44e1825f0b220a742f9926328061b0492c860d0c1e16b48ba934b06c23ed46e88bd4853b04c44e18591242e187412f8bc5226638bc7da93ab151e29fc5448a270df20a7453d4e2fa266485c12f918d23ae2a0a5e2c1311386164490b861d04be2f1408d8bcd0c8217d47178479235e2a2c5478a7f1502534c53e4e2f9272149c565917521b636ba6bec78d1fee3a047818ff3019258a25e2d2170c3a097c8d78d7d15162a3c53f8a7d1512277c23c81d9178916460f6804100fe4fdc79285909afb097c8d78bd595162a3c54489df0a663aea5e2c32d21ed0ca656d8ab306522a82599caa9175e14cc556425f87622f5470181eb0c2251bc09981b704be17cca83863f117a4a748cf8bc51af922f632e91ee84bf380c5ea8beb2c42097c301919e84bf2f540988e030c22097cb108beb28de04cc0db859f237e180c70186110c7e17d45ea8eff03fe) (ReplayFast.packedGroup 6 0x7ac5b4826f04224a6c4bd8c731b7e26d48da86d72696309c48e9028804b0d2c39889d516d21c0c009802512a248f40868f6e897b0cf414787571d4e0dcc1c7875b0cfe1a1c1918119093e000463989a714da46d4190855128a61bd46138ebb14250dce1478397071e1d6c3ab867f0d0e142427f80e7236a18541b9823f03d607fc2a88b69057e484425f8645097a04a484e94b512f6385c5cb8db512390dce1a58b6906e6252230ac28f067a1d5c753867f0d0e0e3c3ad84ff236a127c00089a714da0a8430a90711c2e36d481a4ea7a55e180a752c6210d6649ac62d4ea38846105c8314e1586120c2c1b38e15039d324e6498d709d4350b410e952f00a211da738d06f215a0b5c8144e6187f23f6271bc0bb268538be9f285bc9c3f2e2c52c837f17bd293e1bb8a4e9c2f3b0c8968c1a9bb31b545298a55091a2084508441d883a3762707c917222a2e52704c475017647a26fed0711de1378e5f7838514c1376e60d8bef14c247f45af4c738b6631cc6eccbef183630644408a1298e72f3c61342a185420d2a261c53b0a5a31ca0a8c4c3247a376c0a84c0996ae2e845018c09171136be55885249b53319c0964d9da12a17b493f4b9597b62e526bec5f3231d319e0c08175039d302e30687288aaf576c2ab8c67181535c67ca8d429aa7385c26e8e08981307646044d3983c6127a67fc0a90d0e33be796876086cf073c1b3918898bb0b5c1778ea1046a41da354c2cb0efe0b3463884690d51315e00c8e789817191426344d789ae302a4abc76111e61cc226bd0d509ae13bc4ab44d7a1aa135c86e4c37975215b45d54c2bab82460c1a5497d971a2eec4be89089817435c70790df09a24422604c69325552f963bd878313892f8e55b82cf022a04b20b4c169184d2f6e1778be497ab2f5417782d720e92f5685e82dd20bd2f3e9118ab18ef61e0c3c389c48787196c1e14a1595620b3a0b4c0d902d126ee48b8f5703363dbc6158a15091a30a24abc4d9219d245e7c4891691eb387ca42470d82fa256a20fc21f0aa21d240ff82bf043e08745788551002e006447a411f823e1ce420f45ff979e1b2a1b4c67b12ad021e0438368823f107c00085ff023e19f48f741fd8c9a07f208fc11f083d17fe20f8639004d107e20f89bb0486485c38689bb083e09bc3558e710bfd2f3e26a8496978b2fbc60e8333172d2e7600b85aa8e1b1e34000870d22a926ee20f89ba95cb27a42448ae49443288404b8a6e920f241c5404b938a6a2e9a384c709175e2e4c1968b7696eb317429a8c5096e350a488f4b6b975e2e341968b748bc73ff47f687411e05107e20f86c10bc52d8e0f392b295c33cb43af494780ce073c0dd80bb00511c264a3832506662f6a02dcf2500b5107e90b823b15c21c243c6841e8e1300048aa87090c1a449449c441f95c209bc701841f1fda3a047cf873d8e7a3562579c78d1a712b8611d802695af2fbc56acc131426307460a8481172d2b4e9ef85ba8ce719cc56947df81061f7a569cbaf16e20cb45c44acf96162d0c1998b268f5b16ec8d287ac931751ec4c54aa98cee4dba515c0e50dc926ee12180268bff548c2ff499f905a100c00b80bf23d21ff248dc1010eb91676754859d210d10ae380842a92271ff48bd80bf0805238e90792f68ddf28b404b89e8823f18e408f462980f6315a20fcfed083e3a022ffcfed1f3e3fec2f885ff1c6d178e11d811e8b3b1034846456fa7ee35c46d3441f883e3fca29bc749073114863af92bd2aa1081ea25899e82471d6c284411fa42e048c08f888b0e6e081c944942d21d229e47fb4123823e552c445820703fe0afc90e812303ce302445e4123823e222c39b82072512048c1d88fb4840f047c4458737242e45543c689c322ea047c44591552a463ec43558a9515663fb47408f9f1ff6081c2f18033009648e431444ad95ae2b045158ad50ade242219ac6770145047e290811f0c5a009c29b8aa9066a0f04256811f0c66167490e93dd03ce244c8e98e03123635943ca852d15c1167604c811e895b12b4290c335023e009c94b92910c6645241498045002218b400081c30bae199c33280990b0e16d40d985692c7512b608f862d004e14dc08f8001004e148425691ee8a430cd41e0811f0c6616744898dae823f0cd4013811f0bea000499992591ee60f848bc91491376003c14982972c0e238a08fc11f066a0f0490e89c303ce216c3c6411f866a1bbc24a811f0b8e3fdc55485211386079c8ba946f026514861e09169243a270c9ee81e707fa216c8cd8520823f0cd437793332b661afc1e080010c8249643078aa9023e3fdc4e1891322ea14867018aed15b62b4c2978b62823f183c3068bcd023e14845ce81b50aae16d2554c3d1066926ee15981b712091bbe9b683348ba726ec8494591979a176c1828ef483fb17ac6ec81fc88b319142614335804e116430883350a6f2bcc35f8ace866b1164308946f0266077c90b93dd138604c40138335232e4b54111869d25c214dc2e585f5222a4634778859114f254348488de317e5164622c8611026251bc09981df066a465c11192d50d3a009c4e192e127ba14dc2e591150bea09bc2c84537a53a095c34e80010a6e168464743358262116490b80270216041454686ef0f1a174ca1683352a1a29e219ac0270262042c08292170dde1e342e983348ddf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e465bd8b9116de21cc5c74ddb9f1e443427091029ae33cf40a6890081bb35c406e420b8bde082a6ecc211222d370601680249b3b0b747f34d7da22e08922a5d0031f4240247ee854b1d0503767459023206e3f848168f0b206600c402680dc9ae340f481b84d9206524960738924995732ac1a54c959dc6174473c4bc3806e501a1aec30b06ba0f6a505ca0b141a12245e14a0b8916121c5054c8d874a0b2a62ecf752bfe3252376c6ed03ed2f367e08760804b00944e78c5d0c1e2f34ac84c5daaf200925e6c3491af92b6674c9065081a41aa560c0f1284d273ea8689bb9376108c9f449bb9d0a105c80a49b5847215fa49bc4ff0a16132a078d29b01e11b86ab680bd01820ffa023c107008d0d8e94d849881e326d4ada85c728a9009607881e301e226ec01280f10be61b842bf83630c7e273c3069507028a35f456c860d04de2b042d687290e9216cc49b849895b3406c56c8729003e343a5cacfaf04563a5256cc4cd203613243948d5b1a8613446b049cfa5f21d1c0dc85ac8dc31b8407889bb87a250a488f821a8dc3009411c80f10dc20d8e3ad8e9d0b6611e424c937306c51b86078936d004a0a3c123823901e23a74191849926e61b82050d03d202e02848194305860a4d2a1b8cbcd2afa56420b3c2cb0dba0dc20b2c16502ce3baa078d54d01e1142ea638508895b3b7c26e8ed681e30094256839701e20e943a493a505162e5462e83a50be6487ca49860d0e5248c4094819881e312b41cb80250be6127c70b89bb0c8635f40a2857f0e26408c7d390171d1640d481e95ed24ca00cc8628d9d10821b3c368879d20663f848d880f10a1526ee4dd8397139d26ee70b849f072e0cfc3188cff0b1a2e5c56c89ba939f56442e88e17093e383c5cb4937a6e60a3c6c789cf126d12b601284ad074a1d245ca864318bb541c28649d193a2401a5cac22704de127c70b895093a30bbc81e405b80b600a2256c0250be60c8c4e8863f0afe127c70b8d570b5a1d1c05584ac9583350c8ea8f9493a3000433f80250be6127c70b8ac1074e0cfc4d38b97170e56444c489d09583385c24f8025044e17cc1378ac1099a2e543ab83491ae21b6a5cacb971c2e127c48b8ad9a6f62e52560cb97044e304c560875b206e4334a754ac1869256444e8c5d11c1d273e8429448926f020c23b41d793b2075c50542ad90120ab20ebc1d70b5d20fe4da942c804b5534012436386ea19ac1cb8dda804b0d8c9e280248e4b32344e746f583ce27421b1c3630de9155e322855686c724dc054802503ce0d8c5cb883f0e4a3d5c47c812c8e4b07fc15f812700821c9419a483f972e07fc15f83d118ba3d5c40c8f6f18250d8e49b802503ce20fc5cb81ff057e0c8c147824715822b64410830706c62bc241fc025126e0a3c5cb833d03fe0afc0f3883f18bb0f440f385b503c61d548cb8dc0926f24dc62e9212992b47ac1594937804a24dc1458c94926f02a4012828f054a094c12a83a903ce37640f3812701c2078c97c89369bb3011c9c24c5d847e009433f8687042633fc2be8c5d192b4a6c9bc4c5d8152084c79683a9054e27144709378987f3dbc0cd856298134d4c8504bdba5364eec8b34b7da6e612624c9d29b0926458a370ca1318362fbc9c68b5e84372c64609420783da084c4c94025804a091c19182070dc22b0410d951095b331748954ac195822b644f3938d15291b86103823f043707fc3358a131832306c5f78e1716be1e6464a4207840e009432e81ed2175081e103921304361334103849f0d0e0094144826f0dc244a4a9b834b060e2e52370c1ed08e642dc24984bf1f0d086e01286f5054e081c24f8687004a09540f682a506960c3c7c3821b060e2df425c849308ea1b84ab64b7da61e2cbe7ec8ad6840f1a1c012825507520a240f6826f047e084410982a72422081c8528c3e840f07b411f82131e5a0a94153849f0cba2cbc25c8475040e55b2597c3a9047e084c796849f08e644a44e285a1184e39c24bdd01d046a3a1241fcf5710420d8c1b28aea853b027404f829c90430c1c668429d83be43449c24025804a0a7437a828d01521c960ff82bf013e02740ef938502061532275d12b1f2d0dce5be8b8906f6290214ec6f5004a13ac1b9828d0cd60c8c9ab9429093e0a7419e82250ba23b8c92f8dd917b6302214ec49f01520c8ca16829d043a427c183925f1bb23a9a1b9c02509d619fc343828d01520c8c94d8b6912f626d49ab942906e6084c19e92110e4a447c91092d92466459c4108783165d1c9694d9129285251fc75382cb0e4a20fc9724ea7a4be2f6c06d882086e70c8c894829d06e5324e7789183284d13ae012828d04de324c2754e8fabc208fa275c28d20160a34137900f1d0640047a1823509d63e52649d429223e4b940948127099a324c33b4dc1847e0cf44ae4cab934e0a82639c47108de02fca8f4901898e3cf42e88900941f2e349748bba936b4a6cada8f5b2ab60ab24a8d4e9202d25262c69228904325245078821140525265298a551102295ca2e8b888deb544411f8acc832306fc0db81908c2b40e411a8e8a8a5320248b344bda09608d4747441d810a12e21b9cdb51955009633f868706460a3c3ab875b071e0e5c1b984bd004a08fc0f581ff0aa22da415f92110c2a509c4ae8055232e14a46e0849f0839185611f81ff057e) (ReplayFast.packedGroup 6 0x1a6c4e28f69272251ec00b8b1b08ed3da637091629ecf19144e284ca9eb7306c50984851821302685490a12172102c6044f598d7a399a7a7c68500493d167f382351cfd35364c98d4d08993cc61fc8b769e3734e40534efb9c9608d47884ef5903a2612775d0211d2a10948294edf8b0e1d924aec3db061e257276ec77128613b6e3d1913d0ebd298e1c38a629baf17dc0124daf86c20bf41ed4b4d860e2852595cb4d165528ce6d784151bad0db61b6837d14660de2328cbe10ca12c965928f449347268c2494ed7964e4ad459f4af3874e0e8c9f193d715e53b56054938488b705cc22d4ecfa5722e2a766c5f916d13b0ea3d95fd0de53afe2f592c71be1295e9228f5928a1293e211906686e70dcc52b8385149d3ac62698ebe9a3b4d2c2954bcb89260f1a193cd1d06620c9c5e54de39bc62e5a620cc4104891946804900d200219448024ea78be23e8a6d1cda323013a8654f924915593a46044844a96270cc41938b1299df02a46774e0d8dc2264a661ccc31659295ea2e8a56964b3d442128e5c946b09140134383870628d41c28b249bfb54049f884069b8348fc5ee4d6b939e4fc4abc4b1d9ad6402a1c1c3830712295a2aec55d1c2522be6988a61115e305a519cb1d06fe28ca1bec37d06f136be7488417204d2cce59991049b3b3c047068f129b131884a35416782ce2f8a6bbc1d51ef10dbe7ab836f06f12c4616387f287eb0fd458840fd91de486407e42798ac6036a0b7d03b200e3f1413c816e978f2f1c5154d71953e4ae45564d4781b635da2afc9990de511262af84489a5717c42f2901c9a1f291c18d4cfb9a0634f225cc4b9290d31c62b18c7099b72e344848bba996b439c48a41af835e153c6f387111311323638e8d9c922b323448a4c73a0920b747f1470d814e01043864c718f963d147668fde96232c1c2d38b10937b2ec44de8a0898474a7451882ae981b57b4a9b4015838a00525e6c6850726075a5e0c69d2a3d2efe2a882248a97152c8054b9183be4e125c2cb8b256a2eaa5bec67f12cd08ce82c823104663b523d9c5e51a45001e3d9800700d52dee1d38cda96ef2ac483842e3a7360b8a238d16308e1266665a8d468bab17548fc42a98cc20aa24b7c1ed133101d611780748703541c1c043f383d625ba1e2c3c507e515a6356856896a71984758401b8382006a4c1c1ef13051fee02087fa886f179c21b4b5181024d1252ac0a91845294e798945a949b1df45a94a4981522d42438c8710d95270619189c086d30e941b447e78d1a1a3c3f344c79ae2172c26341f5856626740df923e832f00dc0fa4147828e065a1bec38906da0df45264a478cba523498947c98f92291667d900681db0b3c16680ed24650de61b68b7b06f22c1a51fc097161521ce842937485530aa4a3d470990c21c245854861986e2e92384c2f5147e2e44384893d170a2f045df887316ed1c265d78709065a21845b64a3f96d644024ecd115156e04643a94557837a4a1a1a7c34f200d15360ff82bf0a990b862ab82e905c1155e7b382e085e33c7c6d742e385c60bc2172c4f90aad0b8e1728f5505c6404a172c2e505d63d0a178cfeb1ffe0bc47a049a198e20b2a03ec0a300fa01ec2514957a1c6300a4a4c5f7122f0f944a446f583961e2c3fe46db89720b32357c659074a45840a784b9874e0c2c3bc41d7804a17dc1f083d109720a346e0911b0eb60e3c0b2871304de127c70b81d68c47362481941d783ae3d2481e8f0b206e46d42f78163219634ac81944b98972059401285f7136612a43119149001e2f342d9895716f9188e25c8dc1004a05943b08781093e1d244eb87130bee09bc8a48e172236004437281d6897312e49b684b9004a370413795a31c2e486a273c2a725a912e601281650bee000433f875516d24a5c4ed849e83af40f40eb90f2851f139c7a7904909e6410a0b2c4b902ca0d2c08c8dc1025a079c5c1828f000200942fb826f0cfe0e3c3ad87570a0629b48da94931c2e3a9a25cc165069604646e0812d0823079c24f428f82ca190c0b2834b02320a3c6e08001004a17dc5c19149001a003c37a8e17122e188c81c43c79596458c75041d7a11640da0b2c1d7004a0a3c0b285f70eb61d5c2d98e17047e355c36d4165804a12a414781d71b8200942fb832322920f8411f800f12920f44ac88b871a1e385c30689170e522ebc81b8165148227645238a49147e14f4440428f804a17dc4d083e083af009425481ff057e0cf400085f717064524006800f03ae196c25c844d07a21d1c24f828f05124a6c4ae428f8b020a3c4d993172892084c6fe93a083af00942fb9149002208e45c184a9067a37040eb89a105122b0413783d1071e385c1658ec9078d075e01285f7229200440068239170612a419e8dc104de19ac191828f0cba25241e8849f1c2e31cc48b95b5175e075c11285d11dc60f1a0ebcc0d1c2e127c000821304a6176c5cb947f0822233c5228a5514a61be431086af253e075a639c239067a11cc7478470976b11cca168c72940f281cab38bb4941b3b3c0c94a07940e11f4506447188de11c402894b4878f3a2c811804d20723d2481e902d1e163f842f083c69d5b47c47f0420b9e9240f4179903d1d16082c7d34ea7abe23aba738d1291aad05960b28f1a9c1f079c9454b8fa5b2459a5c1d2d3004929165c18a45171d)) (q (ReplayFast.packedGroup 6 0x452400681c32a1e27a20e1c67d0be6000492c959d0682070a124c2490d8212a42358ebb07a610a42f9861d004e0c8c37a873d24c649642d6950f168e279c4f789f113e6586c455879107da27aa39ec73d004d1bd601382490ff911ae21486c10d7617cc00091490492003400786f5004e1ff44c692591f6a400c23580aa8ffb17cc000873d2b660c1239ec42913191bd62f98249000219f4182867d04de17cc8a4800d04920f9421486c10d764b6409884751b7e1bd40558fb50e26326475746f58c2239e4ace92672b2910a6360842903721ea435d82491aae072c235c4751b7d10a636081b90f5235840e381cb0c7211aca018d57193e10a44cc8d0327fe34f2235c62f044e1b0415f86bb000209bc892873d194e012c23587fd0dea350a3fec5f3287911ae6b084231b3e11ac6a1473d800218bc892826f044e1b040dc87a903961aec6df847508d635846a1841b1a860afc39e8c868deb17c47c44429917e526c29c42498d821a1412486f51ac2321c2148d568deb183c2f98641131a009a124c60f0be6190434280270e5e092430786c10be600042ed865b0ef21bd43fe846d0801092630785f30c821aec0008685004e1cbc3a885d71306099c4c691d515022aec54a82491a3d263635d90048ffb26648ea8a8088d7183c2f9914925a600347348403293607140e3846b0ff9260e1d48ffb0dc219148c8483f8d82436a28dc0f10d7617cc307883f19263bc456082390a3614644c1831c929318bc122480589ea20123e5c4230f95245e2f7803105d208c40fd4795831204a40938aa885db0bb468846ed903a56720bcc98d1471047608e839702f20a5a366d1590d8905e61cb8794808f0e5c023876502f206140c5809f813a027c76a44af815218c431b8ae083c302fc8684179872e011c14b411d92924b4a023c11d013e011c0839228808f047404f858d252e011a08ec1e302f20e5c70b849f22a23d3c170811d072e12bc054867f02f2089c0f1849f1c2e454438991c70d9a09bc376411d872e078c0bc8e1722a23d3c24f82e12b221834add8b87023a078433f86870152245c2c685850eaa1ca45368d431f1e3664aed8d5316d5245e0bc839722a23d3cac8860f0c22078c70b849f0cfe1a1c0549135063e3d3c0f0834f9fe6101c339411d872e45447a781e302f2385c24f809d05160b849a089172b2256ec3068611023a03b41a78fe11f4e3fcc17c8b6c922f0e5c8a88f4f0cfe1a1c05481c28ddb40f4a8e86ec895f05e448b863f072e12bc3cac09f0eca062c054809d172112be48b8179095e18fe7a7863e864f0c9c3ca4f8f8382417248bd297252217d448b4949895225220bcc1790d0a0e5c0f18497197f55143af41798d0a0e5c14b8397249a409c7c793d9030a05e404e869b0d0a0e5c05487490e8a577465f81cf08ee4cd48e95043943a12246245029809608ac7c450278d0a404e1cb876503160a5a7c7c3970d0a1d92798d443026528368c9954a8333066410282d0833328340cc4f238bea15fa723cb2d1c8e2c2a71ec5cf0b9225325c0cda7170131c67ea8c709773165c2ca8c4e93031d744c087450e86471a5c0cc7503252d6e2b1929b161a28245ad8bb9177a0a6c5c04c09a4861d0c3ae4a49a5020f724c0c9810eb9236601b94131f1d0f0e8ce82a907b50df69fe88d913610dbe89f954681df127c3af86c1149219ec9268497000249ec07787871ac20dbc45f8f31127d0dbe1d2837d1a7903be24f875f24f6125c34d80010cf629b43608a490ec2160492680a7138a38340778ef1023e3a3c1a540ef8ec216044e28e0d14da32d43af84cd01de050c6878477117e250c1e18bd5094638f2077c9c514da32d43b085810ebe13342828f6701de0dbc7ab8d0f04f2302228fc1c50a3d272e4e58f22a013402405385f30bee55e49128f0d1e22392c7838f151df600722b3c5270a461dec2b38762a01b133491e84d6a0131a0469c480f8492203a771c739229d385670a8a1498af172c2e38c571dc540160008c80a007036485292d89ff74dcca5d43cf8b1a0f3c0ca839123693fe605591771b7d3faeb138f9c9fcf12548bb4fdd827e4a8a7edc6c12a65261611c89849f8345e47a34fbd83fe4dca6c4cd8919513ec61d483db0b523cb410995a081ff1b4406a80fe9f5f12548f64885816a477444287be9f47187439b46b1aa76446435882ca9f3f52744dc4f9589ea0d5a717ce2f12553e4e4b88fec9edb3fb47fc8fff09de25c26dec971204118fe32186870c7e183439a4d498be6259cac84c278c1e41823e9cf93203235846de8d5912e253ac61387ef139e234c30787d32092406c26e903f1f2a0d24266904909ba40fc0738d49208e56ec7b691a9205d3e5635f82e48fa7133480c8d612092406c26e903f05ca1afc232814502521f4a6ded0191ac2089ca8790491f2a3e7c6de952109ba273c81f945305c93e7e8248d6105de31cc80586b5060e0d6c02884a29f2b412480c8d61203636f41778c7320161ad4183881901ca0d6c006881d09fe05fc0864f93a9de55e4a75482b98ea049c094882b131513c6278835687db14d437c83eb07d9309e86d94ea89870f6c185877e82d318e406c9297088620b496e89cf15ad03660b48c2701b2130a7c7c03703f1167e152859e9f1300c4a234f8783da3c94135826910121d4a7bbc65d03da) (ReplayFast.packedGroup 6 0xa8c377c6ef1505279e58589e1153a28a47378a908b9b4b7493d91bd03ca0e8c34e8a392b4231d42e64179a5ba49ec8de81e50746544471487572412107c0bc85cc933f40243fc498daa6609124c5d03d202e3fcc1748356851319741448c3113152556aa689549307070c3644955a5ba2e5c59681f11599252629285230c2e100249fc0310076399248ec91d0f221e4c5fa491d98721e645fb407789124f6c03b48f3852e381c14948dbaa2208fc54048ab852a376a075d40d0aaa175cae184c91f3203aa430c54f040a236c053480385aa27823f4c50d004d160e360904088270b547f443cf88be1fa2171c65b0aaa430c230801f0ec5084e2f98b87181618ea091c1ff057e4d5c028805512fd03be0778681038608fc34282130d7a085c8a48011001e00341f28123122a0b8c0ab83d1092d0b8e34293911922509c18d8e46842708fc1229149001a1b248fd833d296903be109858d0b0e048c34281c301de1b2434d95011b7e489478540ef84261d6c340858d0b0e1d540774213879e0b8c1918681038607fc109868b0d7a1a6434e950108260dd45098b5f1c7e0eee96e8bee842707fc15f81230d020eec34281c30aa2186430d82130e924c4c82d912f16590b8e09186810cf61a140e180011006160c35e92dd10c21dec79687570e923ec4989823d20b6085c30d82e3128630cc58448618b061af434081c3047a07fc2a882bf07773d8c32283ba8b07070ca808582900700048a08f208b07048c2c1868503860f2460e94e7244a48245e245838386364434281c30d923fcc781869b0b06489237acf851821160e0f18dbe8a0351e49fd8fcb0e3a36e21e7c1c3047d048e09186f527b1048e34280a70b1a1a040e181230d7a1a6434d8413031205dc0c181e302b612a46df9501079e200a091c685014e163410286810cf6000425488612c0a048c28085831ecd21863428109014d20fe179835688f711ec23f84891765104e000841285634a74158894904491ff6a138cb88f173e84741804b1d0640448008b1d0bd227323c4d35725a91d868cf869d22b91d2e59e92ea80fb1cf4020807c8e7f039ca2b473d9af21d2c39e873f1a851d2e6bc808f0e7a366c699873d1a8600fc8ea94370fe2230422a473f89d2358239ec1b90e7e1cf42da873f09fa50a49fc473f8f02062ca0f473d8dea1e2c972849f2b9239c237ac2bf03fe1bd411f8af30deb070c39e91d50de91cf66bc808f1ae64a446a18d9b007e34cc36882dd009e22cc6b346f584de4a446a18ea71ab21fbc46986f50d56353c8cc8d728deb496ca25818905211b86787828120990b0639f82c126d10a76000829c832b077c91081948b033b3c5d543c381060f0a281c6e1274112462d08e148853163428143eda1de2aaa1dec30b12290e06244838086f71e4c19b942286ef387c1bd8a5106ee290a1bdc37b070a2dfa1c0c7910a7a018c91a93b686f34b94098434f838a1c3496c4157875219ec34080010d7a3ec45f286e125364dcc7068f692162084c0ab83bd1ec61d6c36b917283eb4db424a81c30d021d542c383e103ea345c1a78789225d0d3e0e180011eb209761fe912e83eb4db42d8875b077e00040e186810cf62da40f18685014e161c1f0857d244a07d42e88c131396576c58c41f58d0a489435e80011ec63c145ee83a51eb21914a408bf31396298a0e1c68503860d3c11c86c10d760e0432e95f510e607d42d987a90eb606cc4aa41f5870217cc36081c30c5e00041a782390d7657d47df842912de168432284911eee1d2c6df81f5148e4e443ad800f077645441bc41f583860e042f984290d8218bc000834f04721aecafa8fbf1eee36fc4b786450e961684248863904ba45d40fa80bd20061d6c87e891d077621821c0c1c3070212a41a78239236e124437a862f0c7210a436086bb0be600041f6846d014e12c46fe92d10e2219142d090ef271e482466143818922070c37a862f0c7210a436086bb0be600042c083ed09621c4432283bb25a605a441f83808b0312440e186f50c5e18e421486c10d761ca438885a10eb60c6c1e98ebb17aa27d21e9c3d30a370f4445f44bf92322cb2248c6bb0002070c31784291ccd0eee24884fe86f305a4603434f8d0a1b049b686f5038618bc31c84290d821aec2f9800106f20fb4258834f0e22289c32285a12c3636fc1dd8407060202821ddc5f318d10d3e2f981c306f21bd431c86c10776586c6df92dd18d20d3a1ddc429000217cc0e1862f07da12c45f2865d0a3608ea1bcc1c30c5e10a436086bb0be6000432d8379245e4dd47df89c50dc2425a1bcc5f3038610a435d80010c5e196c2ed86450b021b041f689c50e7a12fc87780a706f205a49fd84d716710de62f9865b08521aec00081c30c5e176c32286c107da271439e90ef014e1bd431c875b1b96255417183bb01b60de418d894320f91cf64cf8e091e31160632d83e522924b4c00785030b02113237ac0010d76070c3178b7a88d70c5411d44138ec20fb632c841283871a140e143d3a6da03621c0cebb27f627ea0e1c6c10be60f4c21482490eaa16cc47987490d7657d400083810c1e464c3bd87470386101c1f6941d2c3636fc0558acc87db416c4fd893f1d750f4e21487792b661cbc01341c38d824db40e142498be6000425885ad23b219020e1c6c1095211ac75d85f30492))) (q (q (ReplayFast.packedGroup 6 0x7560e981d514211a9611d8211048a18d434e80010262270c94e86a504aa42940b487070e791fde03781df12a511f6245847d14351fbe6ec8f748f7747ec0e191ac8f0f1a14445873d80de1a1473b86c4815318bc0e180a88e2f1a0c33e81c300022da22b7c7490add1b463ae8747181117c60378e9500420bcc5158e5c8a271a6c14f441b8eba1d1c3a18936874b01bc0f58a6d074a0f6a1d4c06f12b50e968a083a3800a0d2a1c1c69b2742469a1bec7170fd50dee2fa918e85f30e0c5848b89070e290209cc06f02710b5634286cc857f189c1bd4289aa7640ec7858fc5045b00dc2f5837c84570e3c5a741c78fee2ce20dcd0391fe640f46378f4882f305e424f409b806208ac216822c80eb0bcc003406fa7b235e439e899900ea35b46668e351a6601bc16e86d11ac21c7428984e5289a359a03acc8700de358471a8d330e7a333415f81b90f0e01d426684fb09fa488c6ad85b51af21b3c2f782dd0a26233c8144075945e01be15f806f0c3a345c643804b00ea0be44cc406f80de071c1d283a91a3e026c98993f704ce35cc666864723aa3afa04dc3a9074a51246a78d4304de4f6439e8ccd007201c4144815b01361eec3f98d4323aa3562144cd3d074a0e8c1bb406fa7b2091c0e38d4307461cf48ea8cfb199a356403787f30f764c840ad87fa838f4f646a181c703720ea439e8ccd007226648ea85f103f21fcc3dd87ef1ae60a2468f8c9b23fe074c8ea873d1332350ca7482d50836358216acd6d075206e40e387ef1ae60a2468f873d199a350c2f891d5007226640fc87f30f7647fc0ad81c31c6a34cc1ba83a507460e643ad82d5004a3db23f7cd430be2475439e8ccd007226640fc87ef11a60e941d483a71a3e51248d48d4e874f17c401c81f90fde234c4d842f98e7a4f6216ac2bf05f20b541d383a907462d545b78f9f16f10486308812090571b7c63c4811845e204226dc0d71b450b1636882c4852b22ac14a84f309b6441a3fdc3a506ee34f23f6d3750de63604a54851f07b51f6e1d3870f0ae502a631a80a884fb11e49b686d484e309c413e8f51038639740188ce91eaa4a5cad18213099a3d2c38986cf1d361d6c176427d9eaa39747a6842d0e3a09f426692d284fb397411a86530fda23243f888c122a509c613e8ee900861d6c53b8f4304e23cea13ec27d0eb63d0a3cac2c71cd51e067b284f707ce003c0088e7c800f00ec49593f3000e1fca39bc58d0b0a4ce2386c11b0cee4c22163c7f300760bcc16341c185e600ec58888c6836707040d946dd8e7a1fea1e1ce3512e5072e0e583c28db71cf43ca45e98bd24662357c5711fb91a8e3c38ef4883f1cf438643678f020d9a0dac1b5083d0ef63c183bc8a3f1e0c28f4449854e3aca044c0890891195e3c08a4c8c1b1a0c6eb45fb8d46244a2efc26f23ad158632b86ae840f0ea4103414f874a053a0d9c1b30ac1173682d953a86e3070c1b844ad9db212b22c5c5d70db50d9e36e83668a4b33fc3b2451d8e7a2aa2054c0a915c1107e0e2851c87a71d1ca6b438b8e021cda14fc6c903861b1a0bcc69b092d051e5cf8b990906280a09cc7df04d101ae05481df028d001600281790d8a01ac34d86cb02724c1c9738496827300148de92dd02f21b1471495110d321a6c0f28139025a101434b80c307a62a8413786b10ac5030e519950880d705e400286c50d32079409c869b025a101408b810f018646f496e8e290d164a2490b83231dfe49ec355912f0716107c137951115662b6c54a86fb00d6091ca4b829f2762446c72b8f2e80d709bc362869b0d5601ac9648c832a3101ae4c891c9238a536403585df0bf6373220fd51107a73964540438ba0a23a4c7d98fad1ea6177c1178c3b246e489a09cc0c302f2001496e81e5237a49ec77f9217024e1b14714869b0d164a241d1813907163ad42e68292827354444f4888b251236bc652953b151e29f45428a89027214d446d41399f523a34822858b0bca40a2061c179000a1b14a3e869b092e1b2a002c0052a9a2c2c90b927b2a9a0e34904817925ba3bfc0f295b302720e3490483a30d7e030c100c26704d6322c3ef41398d8e46b4a5480c3814e54ea034c4e92a1d001600286bf24f60e348de80c326f6485c1d1954d0f2a049c904817925ba3bfc0f295b30272568437980692a76169463980211b2a108c57e8a81162a2c7c10082b91f3904e6415919e80d33bfc96e9333000a1afc23c927b071a46f4061937b242e0e8caa68795024e482430e81790646079420f86f32a7628dc03486f70ef61834694864128a217d43ae81390fb6543c09a82a30042108c91241398b0e4f4c8cb8e6880d3553477f83a315c6149498188bf18e5001693d838d237a030c9bd9217074655343ca8127241205e477f81e50d8e46b449c917726da3ad4a9d80050a4a51e41e99034800b1694151802106023a9c6ca8069000a04e24a8c0ab12a1030e93d838d237a0e8c0f2817901861afc3bf856281871b1c8d691770186158a3edca8115164bfc54745cd8082062419a45a5808a13ec94741798b4a1b040bc45a593061aec0bcd27b25ba46f40f2875b0eae1a1433d9209071a3c5c2e6841f262605e435e869b0b66279c7398e750fb651e4a9a85a51441279e79a8919150505e6342927b071a1d5c33d85cd26264b749048f17242e0e8c261817913ce) (ReplayFast.packedGroup 6 0x569c009800f001a17dc0049503096e187c00185950b26328c0a08cb680070bcc26681a30fe6486403c8dff02c6000a03cc7eb109a01e230fc59919ae31ec0d187eb0f3a2134777865519aa332c32e87f904d61d243c244b7a5a61334ad395a31af6187c25b80078bc2386411a82f3085a001a25bc5950ee612da490c5f712d225144bb88c512ea41e4ad1805d126224b416381a2918b16542c9807910c621fc45188c500ba13ccae248c5891e13ec26695d712610b8e4cb865b00123f6c6bd90090d1235bc6b1871d00022da4171842d1911187e30f8cac884301e442e91cc8817431463d43cf99aa16542cb859319be102461a8c29185e2ac49d442e38b32164c612849518710b76aea8dc284e31084490909480130a2c0048d7a82c3165c2c981610a864b1400141c18fea229a004c001199e17bc01b899704de00246b481c11a8a516467582710342444469f82e905ba34ec69a860d004a039432b867d0d7a28c2138c9970fd61fcc426884900f20f746a884cd09ba0b8c6ae41c18bee0f94ad182711ac607046ae4009851a35142fb92d307ca133467588c705e60022146c5950b2633642779530851735ec145840b051a265c6908d3f191200c446287eb0f3a213432a8d51079e352c25483671a89205e2ca859303c651dc636440b88163c6c4cb440b851635ec4cb86c11a4235bc20580a703c6205a205c4a9051a351469f803f118a1fac3ce884d0caa35441e78d4b08160fba40bc5950b2631544cb80a71af64994053818919d656a46b486c11ade12a46a284f305e6205c644428b9af6283c4cb828b00fe32ec3608a771a8a32246b7804119d613d45264a0f941e265a526c2f3102d283e1458f1a94070fbc8ad86548bd33b9c8a585e886cf16642cb804d081a0fc218ec77b06ce0c724ecc8cd141d154e433889b08ba1db42a9489da9ca2ffa361c4e508a908b626681e3252e4b4c11684791b7e47b470b422d899a0f842e483e3001e1b0c101834d25a6172c22680110992155c1c8826b03c6077c0ad822d092e05e440e851f278d08b687d8f291fa63cac1164083820e040c9c7934113b2020c7c346c384063d1a262c6c30eb911a62e485d70cba244c67844598c7a116423484990d3a53dca3884c48fff0764aae4771940604e42eb8be286074adc44e42bd876e56ca11bc9670521080e084955283e72fec61f8b8a822320e44618837103e1ffc031848b0c4a1e5c35990990d6e08dc2f581ab015e1dc432481f30606044415e8202948f1a04520c67b16d10afe0ec82be9467046c0f3845f08c6295c0e747a18e321de216dc2db0f4128ae5df823e8b8b17ac2e245378eca14dc3ae429594560a547708f54946329b448a4a2b852a376c7aa84d91f1528a63ef919c941303fc7a2470d94122ef45c693c3176112164ee8a67090a29c2037c06f0e1903ae03780ea8fdb01bc3f642e380de0b8a158c06f0561084e03782128fbf01bc3ef434f80de0d3a2b3c06f0acd09260378248944f01bc8024a2180de3dda50dc06f1a91130e03784c2892301bc248495d80de2572501c06f1d85116e037845a93eb01bc6d449f380de31024d0c06f13410d76037835c93e301bc70849ef80de2f1a0d7c06f035d27ae0378a9a93cf01bc5be433580de0cd2172c06f05c9271e0378c668d5301bc35449c580de28aa2c8c06f0b211166037845892ff01bc4bf494780de251a0dac06f036922f603788bc936301bc57d499980de46224c8c06f22f9262603791d292f301bc893497380de45b24b3c06f22d5197e037865e92b701bc87c495380de320249bc06f1ccd24be0378988922701bc5a948cf80de2712455c06f1c4921560378dde825f01bc097481d80de2b8a3f4c06f15e91f360378c0e8f0b01bc58d477f80de2baa3bcc06f138d1d8e0378af08e9b01bc4bc455980de1562394c06f12cd1c66037881c837701bc0dd406780de019a379c06f0f091bc6037877e8ddb01bc3bc46e580de1d8a33bc06f0e51191603786f285a701bc169463d80de1bc2305c06f0dc9180603786768b5b01bc32245a180de18f22b9c06f0c0114360379156896b01bc2d644b180de3bb2251c06f0b410f6e0378572876f01bc286439d80de12d21cac06f09610d7e03784a281c301bc07042b980de0f6a0e7c06f039d0a8e03787470b5909b64978b9a849f01bc3ef826c840329fc95a8a8a81db03b492f40c9893a542a063c06f0fd103163bd874c80430d0c01083b7000a3bfc19d824f17c60802010c0c50472184415c8005067628c41db8eff049e2d340108b0a818b01bc15c8239076e52fc3088005067627f43768137162e0e7c518915d15962d0433a861d1dfe2d0c1278f7f169a2c2c3c78c750546467c94d80c7019203143c1868b166e149c35b85991676534447242b9876e08e415c833b00de567442a86ec85730ae403782390386182a15cc06f0cea08e41db953b05fa1f7c38c872f0d460d7c63280051efd0806100806f11560d0c3059145071a0e54a9d8b0b16422a0c19d8b1705723faa1cac06f072a173c2e48f7f0cc231f21cac06f04d6099c63280b90945080603783430c1622ac1ca838d076e158c5858bad14862dfca9d839d027a3bfc7bf826b04ce08043ef86a7021e2e8c2cc8a0503a6025c05a84850f9922ae1ca80a68ff74bc431084871db91fbe007801f0fdd)) (q (ReplayFast.packedGroup 6 0x1e744cb80031ba600f46e4866d1b7601c42cc85950b2633d40d08db708be142463183d318c106862cc8597009a0fdc2e082f3121501c664b803d1af6577c01e8cb71af600fc02ec5ed00b9019e6bd85ed0072338402eca490ae900f66a28071132e35ec02e8cb300660684680803d00ce109c4028e19108215543ce91e706ce117c6f04067881a10946f080671c6106866598033000638cc6bd873f1c3213740688163aaae37ea033c45f184e157424b85b100cd01766bd8c8909d2017201ec0031af638cc6808dfb007a13d40684071807201c466940df89ea01762cb859300b9034621c885d11d901c601c8cdf007235ec2cb859309d231ec02ed0c508463e0201cc0711af6000c4ac803912ea24b4068893109ca15d445388a3114a1fd446a88ef034237a43618dad12d6208c4b6403980e235ec0018959125a179c02e8995007213a41ee8847112a13a42cb85930a82108c4bb405d81a224c43c089450b323b9c43287f50f7a03444988037050239aca0480df00b9034606889951c3625d4496816309fa1e5402e416381a20d344ca40d180725742038cd7b00e2058c01c95d11aba35ec03880d102c600e42f383dd108e228c2ba88950b2a164c0d181b50aaa311c2c38c54836b165c2c98e2b196e108c2a041a38bce10846a84163834635140b180d100e235ec0da81f5038234142ba88a7114622943fa88d511de06846f484551e86339c4118cec838335ec03880d102c635140d181b503ea084c0e08e6b0fd61e7471594411bca16642cb8cb7009a105c1f841c181a201c40e08d7a842737fc67c81c18aea070473541f589f6554a0dac5970b2651343c084f719f24a5c7358e0119461fcc44b81b503db1c74216853e834735140b180d100e235ec0d18df72bae220c43e87f5114215d46ff944d1cd633e20d1cd450b2e164ca2081a303da514462841ed80060f4a0d1cbb9288251420b1cd7b03ea01c206fc15b0b4903466bd84cd01be0344aef83d52aa63722068c4cd00e235ec0b181a303da513407381f51b7657640688fc30dae4d2a0fac5990bce0a048a641ed899a068c0da84ed0b3233d494b8781081e33e414087d506fa194a0dac5991b8a51343c08d011bf60df473541a3899a13a427a8d0101ce0a042f38599229a37ec2aa84610dc9058e0b182dd007213a4ae88e1882c71334a26834d02c613b470c4163869a33f206fcd7b09ca13bc26687752aa63712038c0031c66000c0388cc080f3165c2c984150e3a248c1f74071800601e46e980df00e237b40a0c5990b2e164c20b95ce81bf000c6bd84ed09ca342ca268e3a80e3000c03c8dd3288238146608071000601e46e98d7b0b32165406f842d1c8217d421d886310fe228caeb8e2302c2050468540df80e2000c6bd85990b2a165c2c980df0bba17d4720871d046a14fc4478895109a232c22085bf0c55037e00185970b26037c71181611a16150444988a10283050471d84f707c1058627d848e81bf000c25983e51a1501e60018d7b0bda00e471984e900f210847208e0502c237b406f8cc11c46108c21341619af613a42cb859308123e0484a40df8b321654307845f19820ff42118c210976307a004c5990b2e037c4298161001237aa0b0c5970b261c741f7853f0fb2377206fc5970b2621fc44a95d70a7e1c7471040d188be037c89d95d880f313a40b0400987e2013465e400381a2000c1458d7b001235142f695df0842337c670840b0b2a164ca984009801235ec145800301a209c4804807905c6068c109867704ee058c6698cf51b8a07d40f684cd09a6370c2d6926f036a1c2c1b8896f1b9e280c69241f59b8a105c64b41eda44a163440b416384ee09c480485ed02c6337c2748409051a195466581ed0cba1fe40fa83ce851b16642cb885f109a213c4208d1b07e109c64b4899504e224b213bcdb71bc23354138c5ed09d210820d1c0031a8a002480482131af60a2c001807901a209c4172816319be068c66e427199ea058c66442138d7a379a0d1cd7b09d20a2caeb887f108e102a0b1c5ed084213a46b140d180060b8c004828b1af6165c66b89451b7600e41468dff201237ec27481611c021b04109875b1bce267c3aa8ca3076e36ac6938099084609dc598407980060b8c004828b1af60344667803500f236ec27a8dfb02c3165c2c9827080f335ec145800905c6000c66780d10bc201e46a241418b2a164cae240d181a2165c2c981630282335c67185f30d823f6c3fc8e5519961c4c32a8cdf10c622542a1414182c605046dd8e010d8217cc7ed8de70cb2395414683b70e2637ec6ff8d970eb60bac0b08daa82c713d42768dc4828305042f68420828301c46e786c10be616642ca8fdb1bce191c32c8e5508821c4c1db88631b26230417585bc81a325a44a289950bda01e627a842080070b8c004828b1af616542fb800300f205040b18945118a25d4ad192d312621334068875b1b59058e6bd828b0012000c171807905e6058c49582270b0635ba0b1c1630d8235ba0b1c7f111821fac42692d3099a17dc28887f90b7a1c4c72a8e010caa34ba0a0c96919c61b047ed92970b063954266822705e61c4c717407980f200b466440798bee16642ca83e500ba342467c86c11fb6160c03885ef0ff2191c1138ce7088209cc5e18864800700b46758d7b05160b8c49092d3099a) (q (ReplayFast.packedGroup 6 0xec16241939fd23cfc7f285ef09e624ac69187f105821e920bdc391153a0dd415b91b523760fb20a6c563060e3ee207fc08f06ea544407f8da50eba1b1439d8747134a0abc0a685631f720b9c15b8491015a05ec4f28ab915922b1c14d8a9282f705ec57b8af9157e4aec54c417b9ed620cc414817b157a278c24693d082f706748dd8a96829b2a7c54e8aaf033a2a4207fd511011e0dd4000866b01fe2a7c55689e1153a05340ee899d13d62a4488792fd155d03fe2b18fb905ce46d418482950c0232ec2838ad113da2bbc56294f910d1032608e83752412078c06487830efa05ec33580ff011e060c0bb87a12a2205347dc8731069505363458a9f155a2784512883b10721f1c461935513562a9434d8aae81ff027c0bd811d0eb603243be81b50722056c0e0814d0ef248ac88d80191b723f2c79b82cb0bc213cc2b180ff1f7505360da811d0722027c90481e32a22077c0c9814d06b64c1412441c19efa3c3c1398fc903be0bf20bdc0c90efa06d408e8375013e48240f18da50ad6061c0c7817b0f4254440e084792c2245dc79a41c1aa2235c42b1953b0cc21ac2064c1b5023a0e4404f80012412078c37881c103ea084c3ac87470e8a0324a88822d055e09262b18a9f155a2a7455592bb152108b63bd836103960aca064c1b5023a0e4404f80c92a76077c5c040c9813e04741c881b50ac6078c0c181771b4e1d8c94d83df0191084e0f1809f023a0e440da920900021bc40e081f50eba0ae42b5818702f6084c30c87190445084e1ba95112c22158c6b841f58de219ac3ab892f0ac607b4a88899d155a27845578a9d101e2a420f6cb0f0c32088c5ce8a3883831b243628479125e19ec3408563156245043c6834b07622cca0deca0d0c0506e6506895a836b06542b1811d0722027c8da90ef036a04741c891b5013e48240dc8429165106e60f19209013e04741ba8391056e46d487781b9032a07640de8833105210a40d641bd875a28941988a8a837327e450089f713fe4e5451241b59ede0a540c7822c835b0e445918375056e46d48dd90ef1691065604f8b0a83232c1c53d88f506565634581411d823a027c1768b0a823b0644191809f023a48240ef81ad032a08142c2858d26c64acc3c683270132442a0c8c09f023a077c0c881ad837a0c6c942865d03531f7c1354191813e0474176920903c608140ca856b0b0a16349b181910daa153c66d84c91edd064608e81950b1a4d8c2c2941d0eaa15ac04f846d05da48240f1867b0d0200cc0c88fff1e823fb447384f5144226f466d419180020d2c551824914da2f04a88411d8aae04743b2858522b2553c04f8f9b040a029402181910ebe1b943a1874905a23d5c7b78b0c832354a48ac8fcd0ade1d7a08ec09f0aae0bb45858edb1f99027e04f8397008e0b5469c409f813e04241cb804705aa04740f18e172a0257b4609409f83be0e5c0d48765013e06440de89f4813f0e5c0ef809e83530e5c02382d5023a00040f18f4f0cfe1a1c70b849f0e6606e20d1cf490c4640f20d0c58d07c5058e39b8f6e8283078c24f80df872e0e442a780d103c6385a068c301222a432a03cc6d5140a2eb4ab28b8a80cf1af40334071a086304a033c65b00021a043ad89830d361aec7b9844729863a442b2800f07ce54041f3901b1825017639581a71ebd00f64a483fe8073049c09486dc8067000438b802f0d824024520402f8386371a004c057003201040b8817d128d001e0f19196800700e466780330086000c26683e2800700cc02183e31ac600cc00384f7005e00244cb80031af601e401e805d1a0a342c67b866d288233e202ecd7b00ce1dbc44c403d9af600cc00384f7005e01e464e8033000e13dc4cb8003288232dc651866d198100be4cb80332522000c7208e311c7219b470094411bd6050465e4007801200cc9488d7b0b2a00f40038d091c4200bc17984da800f00246bd80070ed63402003c0091af6019c44788792bae001c67e403d995a35ecaeb887911d235ec367800900664a4465e8cb318fe0bcc403400980664a4402180031af600f402e80091c8238c426995d711061fd448b92031b4236cc0c480a3024e04a4300400980664a4401e805d1af61b3c00185990b2a165c2f08071001238cc6f0804d0bfa106472d83c509b219340b18e2a80131284269842d001101c60198997000635eca20944d2aa61334aeb887b1122019c6fd8e2b0cda38ca033c5970b2607b202ecd7b0d9e000c65e8cb31982134c38e95d710f223a4375403d806600f43ce81f5132e00cc94880030b2e32b47118e2127ea3774a20944d2aa637dc70e84cd0cd900f601992911af6165c2c9888f007a38646568e210e3a10b42a3403d83ea00ce6bd803d006606b4019803d2bbe35ea019c071034200cc02e803d034201c4019806701be01040018d7b1c7603446ff943524b609bc0c48db105de4d4c21181a880bb01746bd40df807a068403880331af6068c06f81a99af6017471541a39af6017468241a1807a00e40018d7b0b2a164c6698dd31b9219b46dd81a10fd6227c2bc815b24b6029c67a826f118d068601c8cd31af6000c6e9803d1b9219b46dd85950b26068c2bc815b24b6029c67a81a104de23c43fa88c6834735ec0018dd3007a37243368dbb0072334c03888a7114a1fd447781a124b606240d441a19af6) (ReplayFast.packedGroup 6 0x1a0433d80ef038608149b180dd02820dd41c8875702961af434e80672a0251dc661414b853e233c518847904f23f544ec4141819202dc07793630d0a081490489b313ae49945a883a10b523dbc32840dd819202dc07793630d0a11b40e1867b0d0200e400081e30b0a1d6c3aa91cb01ba0a7c4678a6d092e3da451540dd8d361af434e94972a0236fc3e440c9816e0004064891b020243b2064c6cd218e1b12042c75b1e8d00e601c9013007202dc0f180850eca03240a080a901b905060648039010a1d9405b81e30d9a03760ba818100020cf40818107024e271c4048e370ee2126c89481672bda05ba064c039010a1d940ba8181016e0004a0a9293047e171c38c833d024e05242d04085807202dc000818d010a246c0bf83910072459400081e302b6040c083812708b6202471b8645093644a4144408583c602dc01c9165072206346d286c5040617e40b9817f047e1c640c68001067a040c0838109024e116c868814926f638dc3fe80851d1e126c894890101b900e60648141016e0d2401c802d1e9e02dc11f81398386257a01cc0b7019200b408e82391e9e089c00081e3067a0424093875301fe00e49bd80590422343c897853929d504761a480b681ff041c3fb40c9805a0322071c919207a3c2c81685ef11b103267a781c5016e078c20f80c90386038c0bc849702ae02fc11f821712ba32443aa913081c719ec0e281b723f61b2409c869b2a0236fc25f40c98002032420e808503c103260f18e17093e07147a7841f016e089c064818d1276274458540c9a8ee078c89880df202e40dc61b8356816f02dc0648a3d013e032407180ff2412047400081e3029602ec0f0414ba8f2125c80b8e8b13523cca08ec8f5032256345898a7f064a29f2071c0c901c603fc05b809f2412077c084812708b6271c0a5811d161a2f84543912b0af6272208ed1a1203503fe07180b7013e0324000920903c603fc3c1877d023a0e440c4817f02e605340e282a902a2040c08381091c6e0ab49fd89610e6254441a59433041905462cd88bc829b03240a0c17f08b5047607f809f0192275c459831b0552049c4e340ff819202dc04f81e303be041c09380ff023a0504344865d07520c6a0a0d0091c2e0ea449d411d81fe03240938109020e040c0ef80b7013e000490481e30d0219ec0e1926507522da43728dd10696460c06c40ff83be02dc064800124120e440b9892f138a1a8c07f86810cf6450465540ff8192062404f80b7072205cc0ef892f0d4657d49fd8103020e116c40480011c6e1d5c0c68109241203fc1a5872f0dfe1c0ca8881512342050426b8aa681ff1d5c1c881e30c0650cc0a082f4816f027c064916501c603fc1c8817f016e54ec22d8103020e049c404855e816f032408480c901fe0634928817f06ea038c04f80012412078c08e8a8716962ca4512883323c220a40d6845b0206041c09388091c6e2d9c5a280b703fe0c84580411d832a032407f818d1b4a0e4404f81e3023a28043ae89c50e8e39442b689fe823b032407180ff031a027c0ca817302fe0e4419191652412078c08e834b10b6040c0838809286614ac8248e450dd22caa08ed2510da2135c517873081ff03248b2809f198e047407f8b0a823b4564064875f0e92271207fc0c90eca05d40c095292a9e027c8b28cc701c648240f180ff06960a8442d8103020e24345ea861b1a3903fe3b2809f01924594663800103c61d7c5069081245a2742071c09f004d0326098809f019206d408e8391000248240ef80ff01c60534ac69599025a4b649108813131205dc4d0856282ef078c0bd953b2a3244840bb417b83c64304007807f1efa4eac0d0817793764e020a6d209000204741c880c901fe038c0ef809f036a0d2cad99333023205342fa81770ac605ec0d4953b031e259c7ea888704d905ee04f811d072206d406481df2412000407f834b2b66190c999811902ee0a84ad0925102720ee20bbc30b13320b440e58011075254ea0a6d3332b66000492c89a705b2004400f938481ff1d5c2f99507057a0edc26192591955038e2c680c90a1216342fa8fc08193053407f80e3019206d408e8391013e078c0ef8119145219143ef82fd02ee16ac9b986c515ba21aa0a6c0ff01c603240da8fcb023a06d4a9d875b1e6e36e417b911b05e604741c883752412078c0ad8a9f155a2a745128833105205ec0c98d15058a13cc75040ff81c6032417b81b5023a0e4404f815b2a22053407f922b2a7636e479b875b223612f427982c507620c1c7a240ff8192544407f830f076105de1c887df054a16ac4b9875c81ff027c08e8391036a0324071951101fe05340ad881d125e32bc37091371e4e13cc88d8a0881ff0c5430582b90b9a007c9ae40e3819206d408e8391013e48240f18183031e05dc07f819d01c6128c0cc419d8e32547c155885a81c7038c0f19209013e04741c881b50192060c0c780ff02ee00040ce87572bca27ac49788bd0d464a6c894849b046506760f181b5023a063c064809f24120e440c180ff029a0a3c04783750eba1b143a389a5033a2d6c386419d9dc6142418686011975038e0da80c9013e078c904811d0722060c0c780ff029a0bdc1ba815b153e2ab454e8a25106620a40bd8193051e06747aa8f5108aa23a4478881b0fea038c8d9419d81aa06743d99052833b))))) (q (q (q (ReplayFast.packedGroup 6 0x56547fb800100fe429431c86352b2a270c317814102561f6c5bb412b8c7218d4aca81c300023bc409541418002089415882610d3a1fbc5bb851a80ff18e431a95950386000402c807f1fee04ae576812589fa246a03fc0010c7218d400b8059042a0844002807b0386250c149807f08d223ca04ec971203101fea288161139d01ee04e9357013a4b9431c86352b2a01ec03f82b1024a01fc04086350386000459e86392b2a18bc4f7874a824b18d400f809d008218e4aca82270d7e1a6c08684cd26da04761f28dbf1315027602086390c6a56540e1862f000206240be81710e320474092854d013a4cd414880e717b20bc412b87fc823b05f40b8871903164a9c31c86350386089c04281891a1a0f9408e412582e205f40208001025605045ec8125128d0506560859f284d04ae0be81710e3200047ec812b0d3a168201cc26f007245c4a8c412b80823f641128f9b124a00a208ecd6b29d5040e69892b90b02301429e8c7281c711ec0a340df861611aa06ec33f04750346a74901f00621712064c551044102de18a86190446006416940a581661ffa04fc46507f9021608480d881071c0c1ce4079824e0522001c00322bd01b600187e280d7000c0d8406780061eda01ccd0d03124eaa00ac0b7014a0054033806b031a00e483f401580ce01ac0c5818d002a01e404185d700da2c2c133831a80db01ac03381750302005401c806d016d020e0c5818d222a020c6638b0a81074d0432e808280f32c2c6878cc680db0b244f9406b8072019c2c6806b252e3b8a035cfb916322e92033c067007204c2033c06d00d6459400080b700722604904806703c6126c8948ff312822b3a036c06b0eca05fc0b980b70072005403680bb10b627ca036c0b700720054035876524a2021400090d080d700540338039016e01ac036817302fe1d5c04f823d0efe032449780792012379a064c71900020c5c0e780bb21a1027e036875700d6019c00081e30be612d43e68de7125e286c38186ff0cb6127c2fd408582fe05cc75e89f280db275c0358039016e01b404282450be6183c677408588ea11bc8988041286901b60338d3880d700540338039016e089c0f1815b00d64d041c8913d272241fc036849d225224ec0cb8f0a80d700549898067016e089c0f1854f093644a481e806b099a44540688fe10bde115447887f503ee29140c4891880d7078c033849b002a4824894903726263f1481e854f2342405c27780d117c21c341398b0c80cf000405b80670386246a033c0b70072091200ac039016e00040f18067010a027c00a83c90d3a03240958103020e2ad42948211245e01aca3b80de8193027c00a80b7007203240e18244802b02140338039016e000406e8da501c6005415740e3800202dc01c8067010a03744c0876503c648bca3b813101bf077c0b981090206041c404850d098e037c517824481bf406c6248c45189a14cca71408580ce021206ec0dd01be00e405b86a11319037e01c80b70002267400ad1670422005206ec039016e19744c640858e92344a033c0850f76021406e8473013e019c2c685850072078c0ad912905c2401c585893b04fe4954102903b0346153c26440dd8b0a37e494d8ef6814b00e40524085807202dc04280a5808e0912042c067016e078c916849702ae3dc43af4067a61a00e60f18141072e0e44033808500724d2489480de8073029401c8f4700ce48b2042c06702820e441cb80a5023a00e405b920903c60cf40ef808508f23d1c2c2858d0d52158c4098708810b019c0a08397010a0e4405281e301ba037e0428141072e029401c894121962c2a06ed08104ca44a2042c141014a00e40424079925e1a2c904866b06ea078c06f807880cf05041c88397014a047401c80b7044e48240f1815b01ba03bc3ad87570d0219ec0e1814b125e1a6c35e869d00ce4c4c07185011019052e00087832bee269c55884c308f21eac2b1870881bb05041c8839706ea029419180b72412078c06e9251111624e42b58187047211e424b93730fda54ec76b40dd82820e441cb80a500720c8c05b80012412078c0a58da50d361a742b5858d295254eca3c8b0b22de158c06e8821252e08fa0a5c81d12361b12054c0a90d99050605280390aad03760b18fd4814b052c1c880a5072e02dc102833d05950296052807b02960e5c65d80390ac6052c0c7814101ba02dc11381e302b60534505849f206e3d242789016814b05040a5818f03060e441cb80dd007202dc11381e302b6259c19e811b022e26842b186d5014a35ac0a640a5808629d40528081093e40b4a85903b127e506a0a6cea718e1052e0a080dd007248240f187652a9e15ac2c28185029601fc0a6897f0646000408d8f250c7a010c7b782ed12f905360e28039250d052e0a08765023a00e4191920903c60a447e6834f0ad625fc176811b07e905060a0811d01ba48240b2803903c6056c2c2858d040a153c2648f1b1c2e068a0a0c11d01ba48240b28039016e089c0f1814113661bb417685111faa3c6c36a814a8283047406e920902ca00e40f1815b0eae060c0a682b9028217dc65d86010622046c0d7414d823a037490481651ca6047406e920902ca00e40f1815b0281052e81e8f49107e405a0a0cf1b10c2385c7f0903d1e920b7c80b40dd823a00e419180b7000248240f180c90d0a) (ReplayFast.packedGroup 6 0x226042865f0cc6118c923870522ce2c3a042c47722c6468a03bc7930ffd015e3c880768013015c044800900521afc042807d0012015c316817d02e226240dd84670a19002602b873100021c04004408980024a448bc85c70e620026215800926ad015e01985d500ae02242c4849529990226019800102f217fc9e5929112a6021608f873500b21dec4ad405780ae50a400c829d0409015e0008057010a18b431986bf27e210ac15c86ad0dca488a042c057006654f4362405780ae4a1c9ab40659eba39a436240539a3209aa01ccb65014a285a014c1c3044e4b740298029099a019480c897106ae09bca8c80391a1a233400a8f9080cb18d41f2805300ca4a4478681c3208e1afc01484cd0c6a18bc00086ab044e3d349d58ce505b6191c04e8fe280cb014c31a81c307ca45e40988239208e3a3475d93ab00ca3ea2014c63507c200a402992dd044e3d3480c80850112304c5fd8c49143a10d4434408980522c62042c053203200a47a6862f08864db40f386bf025a045408d84051362409481f84df2b3d00a602981c30d56089c01c8085028200a478690472032110c1d386791f8d021600a8b7080a70224042863500a601ec31c829f1cbe01c2044c085038618d4029807b0c5e18e400080d9023624e414f91770de609049a540858c6a014c1f086bf00a611e40008101038618d496e807b06d6448c044856b22921d7c0088375122a158c2c0407b87a20f82029c05300f6079c08d812d0c6a4db435f80010b22175c92281e308860f442be9243232e252203dc05307a205a2029c63900a601c66da8b750a6214f462940538052014c31a80011cbe4b740e1912302620c8c080829f08f2142465a875f0ad6158c1ba8b8480a700a496e81c30002448c098832302022c643ae81f300e247946244029805218e4029808502d201ec26681c3044e00040458971024a407a03dc10b00f6041455a823b067a04a40938639038609bc28e80a92a75022e014863900a605a4085807b020a2ad411d833d0252049c04281c3011609bc13a851d227202a63ef891304d1022e014805302d2133431a822701160f946de408b8052014c0b484cd044e25c431c88bf01b601ec11d833d03861aac21b808909fa3a146ca878b0bb24dec78083592aae3f42044c1c30002246a029c1c3044e1aac82380391d1a00c4493402980f618d40e1822700021aac01490470072014c2ec8e8c80a7191c326864f156240bc7e3808b04761f4c0b080451d5500e601c93aa805301ec0e180010052014c04480171cd202ec304847925ba046c07f823b064601f4094835f0fbe054c0aa953b05260ddc2db8ed68113014c03d86350c72070c00080892306488c5e789390e0e11e424b83fb214a2adc96e800104760c8c71e80a90ad60dd40818cb11d6e34c2044c0150c5e18e431a805301be1464073807b011239a434d823b0252055c23381b30a19055e0e1917681bf146408d800129361bca029c11b00a6070c0b98526811300340864053805218d431c862f00021a6cb0d847708f206fc0e280bb017e0f9429192dd21a2429407389cf01be159c60c8de30ad6040a014c635038618bc00080530082020478f802910a24ecc2eb893924b650d40ab84968053014c040800100823c7c0e1808908be0fec49c8fd70051022602980010c5e1004004925a80a701ec31a8639038618bc00081671ff641b40b782930a722ddc0298017088a39a2029c62f0002070c03d90a507f6014c11d835f0112522c0b9c497127105be31a862f0002022c9238667179e130422641678c6a00040b386670609059e31c81c3000254ec149853928a213e448d416385721ab44bc4157a48e118c11b41519d323a8c56c40df80020f0c06f89ee829b0054053414b8b0e36fa0a4c35d0c15051e25190e482133ee47f68fff1f2a3d0204ec4a30bb5023681d826f04fe250436d9006809b01344e68f2f1f1101fe4948f9280f70274517807f00f618e431a95950386089c002808d052654ec73d85e2811b001404e807f00f618e431a9595038604249d58929198e05a40468672823b13a489b41098212001431c86352b2a027403f8e7b028e3fda084c005013a28bc03f807b0c7218d4aca81c3021219cc0e1807b052e09bc04e8a2f00fe18e431a9595044e02340b494ea8213089c2f1409d80fe01ec31c86352b2a070c113809d07ca178a04ec09d099a01fc03d86390c6a56540e18227000248744e180050ce639ec10a885b052642940f3825904b6323c4e286bf0d36047204ec07f00f618e431a9595038600041378929198e54ec00281090bbe19cc1cc8c8f042a098a03fc07b0c6a070c03f93ab07ca426a03fc07b0386089c355807f145e051c86d809d0281051e31c86352b2a270c90e807b038618bc0b491690e9a14e414b82930d4a02348cb822482833c34823891f205d04ae75d809daba6273a046d1831046463203fc07b0c7218d4aca862f000248744e1800500fe4294095808d013a04ac000807f214a0414085807b0386050409284068283001431c86352b2a270c90e862f0d7e051c7ec8140828f1afc31c86352b2a070c31780010292051c6be825b020229b20a3c1471285052614982b1028f22fc0f3885a813b18d4266822707ca02720a0cd7d1285023677895b516ee1a7c22f808d04b62b3a095c6390c6a)) (q (ReplayFast.packedGroup 6 0x1f3c3e8879b0fe2024c9e4403d88ce00f2087c1652a650416174841282070b942e941018c8200a431d40438086029c05184a92bf1036e778823a81b300a401381310202070c8d680530d3a00043558005138645d494e92e10c222a34a3782550266079c0ef849725ca036474b8ff70282503c53c81510256200a06cc61128de04cc0ef81e72b6603648528df500b2086406d40d9a32e0364a4a959c820300a434e8101122a004400c959d22a2047a080c02900a61a7400095b302020acc08f81c50bea0c7a080c029004e070c34e8313062a0ae4080825314b60a42080c9c50261014e080869d0002254c08081c30d3a00040de81010c6618b4014869d0002308cb1082ff04ae014a080c001020103167ec91830ab24ce412582511a81014e319862d018e308c062866500a504065238d5e81ff54f44dd40fbaa0e24ba06fc12100320b4206dcd4d078d01b69af806c817700a436540a581b6027405280df145a02ec53586f913ba298415f8154814b02ec53580a50139036e05d8a6b013a036c052c5330a5e029453740db813a1c4c06f8a2d1f4a29c406d80bb14d61be462d88ff107a03ec0928a5881f7036c65489dc81bf036c05d8a6b013a4b7452c80df14de14cc07d8a711102277207dd2dd14b2036c04e80bb14d61be406f8a6f0a661e4c8e1883711ee1cb430e893d08f2169c2b589dd1486120453480ef0989037e04e92dd14b21e4c06d80bb14d61be44ee81d9076a20dc47b8a610a6a1cb444481e701be106497785171496043c87840df813a02ec53592dd14b203ec530853501b627740ec80df14960cf475440df813a02ec5358a610a6a044c06f936c81f74b7452c80bb14d6036c04e879313ba07641da883711ee29c47058a6081b7036c0888a5881b7040404e40bb81762964081809d14c2036c537853d0176296443489dc81b702ec52c80ff013902ee05d91bd149502ee05d815513ba298404e80ff065a4c8c53740bb93ba027437d8a6114e20494310848b14b203fc196932b14dd02760828323013a29c40a98a7306920d041a38a2d1496290c52c88b501b620dc535881f276a26b407d80ba820b0274538815314e627742468157020a3bfc38295692b0a29640ff8a3b0d261b4c8f088dd1f4626e2082ca73020a3bfc52c41059496041404e8a7102a627740af888082af054c04e8a7114e628b40b18a5901b629ac0ab816714961bf419588b5106e20cc40f91e1276a470407d4167ac0629ca05dc09d14e2299c348815313ba12340ed81130dfa0cac45a8f79017620dc117941882af054c2d1809d093627745388a2d02c6296424681571fe5058e77f8a72813b027490b959b013903ee7de8a3a813b054c4ee8a59013a03ec191886914c103ee04e80fb14ce1a6c52c89dd02a629cc4998a61091221a4a65837702c600a43a88a2d0e0a0cac525416382c6298404e80fb14ce1a6c52c89dd14e6054c9e59289145a28ec03189d282c7054c52c89dd013a298424494cb06ee29cc499836882bf29840a98a730a620264535409d81f6299c34d815314e62984298809d14d503ee52c8a7302be03ec1e68a4b020b0c9452140fb82be27740a9848308a229643cc85a314e6470c49e9641107620c45308497082e03ec082415f93ba054c52c8a2d14c202d4241879900c6115c98e8531020629aa0a9ca73011629ba06fc9dd08f212544428a6681772774538879714ce1214b20408b8176022c52c80a9868e4f04013408b811602ec51680df02a6299c0ab80a882a7022c06f8a6b14e21e5c4ee81d9017628b49b684790d22181c525832b29da3de4b208837045e4e2a045c0bb145a4db423c89dd08862984533806302a628ec0f48a591b0a1efc3e288671072022c0abc3311485022e4ee81d9016a0ed40458769255a29aa0a9c44314ce298405d8a2d26da11e40a98155800a29620a9c69513ba018c4878d8d02be292a05dccc501760d2404c936d03ce4be4706849881770d1452c936d01761262092c11114c229c44ee8125078229bc0ed87fa824b298453889dd06760d0c9d18a4b145a1bec031832f14de049447f8801240a07fca8841258c42316c29d94a514d104460f2894a82070c8c04c810114e503fe4ee811b03ce03fc2218a6714c216d4081808b00c604b4516944d005255e2082d2f71475040e191832d1a6e292a080c333148503fe8b48a7113ba0c8c530848b1b1214ec05240df94e2036e4ee893514c202641918349068232a45168a430222292a05dca6126da11e453889dd03b228ec34982bb145a0d2442b8a4b14860c940548f790c3a57ba054ca6126da11e453889dd195220ec41c87c7118602a451d82bb10da26e4516842d06923fda054c9dd14e232a441b881f14d61a9c06080a90572180c52581132b6d02a606081e70152292c1a08119063902a606086a713ba32a441b881f1112491453593b503fe0ad405484770ab6124a054ca6114d60fa4977852d014b0f44534409d8e0624cc15c91932a8d022e0ec80b5011659048ee93b90ed21efc5398867267a240a045c47f14c102260728e6280eb178411a8074806700a411f4009801200cc0148987069200260198d5f0d7e4a44000808b00121afc00080330372048c953935680131afc319862d0012000424b8629013a02140b186ff0112476204ec6bf25220004045c953023d) (ReplayFast.packedGroup 6 0x17c4550400380820484149815f04ae056c11d820f17da091430880fb052e0fcc2e58637000649148b487111039000e06a811502b603ec36a849f0005057e06a815b048a08ec30881210082003c006822524ce043c47940d582b608ec02081210022003c78082cb21ca083c06a415d8daa2e245d08f9f16ad056e0ad83b1001a380c02081210526139c008814702b9056e0208121008a057c0ad85e3065246f453c415b82be01140ad8d2b024209bc020802b0022548c3d79501225e07e43f5884d02c23c041658eeb04be0ba4228845f175e1c7c4e08ee7206105860ad8045225e0584582831882c3056c022952302be4f043c6415f82b60114abc801100820114090815b0026178c0af926721ca175c2e5873282bf3bfc6b2415b808204841498045001a056c273811f2225057600680450236190c933959c8237046c08f415b808204840228011001a056c0a3815d022a2a820aec0991ad5056e137864326661aac08f90e52b3a04548c68aa127e21eb47364121824201140ab81c30c7d04860ab823b0c2217cc07d9517002604820abc0452af20ec41228acc82a7198433283b682a33ff47408fed1fe2193488e404da9d23a1480f90150bd6013209ec33317490456082815c81fb045461940fb8052091206ec30d054a073a06ac5d71e25034e12b820681571c1431b839c8143465c07288f9192a04ca04dcbbb17362edc5c6853112790236906849e81132b2c7d5942c80f33d6c23e8c4308fe288a024c015014900ee09e937c806340f40018f4905e617bc01890170076012486d80ab039a493c7f0881920650126018901700063d24179903509da1f2c745403b8062054c80b4031800604c481a80031e923a2c01890390bea17bc17984ed0076082c055841712564fcc81182c701a6035430790331fc204040cd91b5290e0ef406e84ab214d00ee81a80031e9200c481c803b0c2208e4024871321b2070c03c82f7060e3ab203cd1ad043d012681a80031e9217bc179803b09da152481988191fc2035407e93e0806313b42168074800702840168003006240e42f29035207a1c740248fe106024f8447887f518ee3a2a024ce8b206a000c81c903d0e3a00c481d80a1009213ec81986cf0dd623ac46488f10fea03ec21692030ca62044803950b01123e9a024c00301f607bc81a9039207a1c7405080450c2a1794683808d1d1610b445c809b1f12408c7d3804900f2258a07dd035207240f438e8ff30e724e1a050d0170062000ca8083d71086232442388c10c2a40e481a903d0e3a454a018d5ed1d16000c81c9035046a40f427284d3206e40cc3c0902d20f2000c81c85e50e7e1694785894102b62362001d035006240cc00184d1099e054480b4003806240cc81a80031fe640f436780fa8007000c86d901701423a2c18089d1089e3e9c11c83070112315c3b0857e82ab016435a400380060546a0a90368143000c81b94150062436c0504003806240cc81a903d0d9e000c7f980fb82aa3a2a001d417207a405c81a8e8b218a211c460800308aa3f82001d03d006240cc81a9417202e3a2c8628847118215dc803884511a6436c367856b09fe18746aa80e50e4603ec81d89410dd644742dd87150e36192c324800281f7039432b83bd02a20d2407d41558bde0ba439093e7122d00c60ab8155207a057c7458031206e40ec81a84e5202e436c1eb884b108e21143fa88c111a646ac3618605200e3f844118fc482af055481b80e7206a17cc0e18157207a13940b089b51d16405c05587cb0602274436f8ab7077a03ec19f87cc82af055c0afc4fb145d055e2f981c302ae40d40aa9037202e138c7f9903d21b6362a0abc2270afe08a20aac4f9207a05542f9907902ae3fcc17490db181a057c0b1c26f0299057e81a903d1fe61c8417495ed181a30b483d891882af070c83c85f32bda405c4da8e8b21b6113c7d34155a07a13e4073903520760554a0a90172bda00fc74590db218a212c3fa91ab200e1c8c5cd8941060220ac4a8415589f20554517901682ab40f40a9cff305d240d427490ff06ad05461ca87cc828313347ea924309ad04e60208334825700b4a8041258be60402090cbeb13cd02b60569590822b04542ce411b81b24b5208ad3f115d9015608a80550cea1844a37811b044e04847408ff71ffe00c42f781fb0fe6212444b90c51fda17d49f88a2f02c204047f784cd1fea1c4c20b8544824319d4098411182223fda08ac1150cea057208ac119022a0b3c2e595e7005219d430881eb0c76046408a82cf0b96175c5f58ef282232bb42f1410f8b9e172408040f9896a040202bc05712c902b6ab8864281272eb45c58f9f16b1020e74a8e491cfd015e2fa91490026003402b860f2a7a4fc4041810080af17d41f09149001e004c049810f01f20404aca82a307a217d48a4800f0202173c22680150126004c948849f092e00cc8b1847711e609a4056953b1156543c54786ef13be2a2c02b8a8081f30edc07c8df5215d043e04985f507c24b9c0bc40f992a6127c48290bf0931024e36089650126395409c849f1d3a043a049c5f52292004c0498f610d82003c948872f076e1bb4497839d0e921d1c7ed860f0932264c6c740938bea0f843609149002617442eb95bb0dfe153c3a1872902f21cd45e689da806b00d404980f90122025ca154093806a))) (q (q (ReplayFast.packedGroup 6 0x304a09cc10d088604ae23c851317e10436086904f104a043656f810d17f62e94aa681f11671043650e80d103c602940e98c4d18961e3c7c68adf02ce390c7bd8693187a2d9c9b98c1303fe018c48840ff81ce1b2c24b80e70d8a4abc94481e7000a4914a26812d214600cc18140ef8d96039c365868318d21b2408f94531c5a0ec456640e78d0a01d204ed36d02e901d60e1809d002a029c3408075000a00c4364869b1b7e0f442d983e10eb65404016409d802a029c03a800500021af4360810d005a027424b83d101fd00b617c802c813b1b0435e867b0d02039c1b68749013a0e94439815e80eb005400ec0ef25a61a140538029003a01d459287af028e071c07b80a480eb03bc9698685014e00a400e92251dd23c447258f15030a01d2073ce83201e10b4805401d8d0a039c09586bd038604a400a81270272001400082f9003a00b4086c16f13d60e8a016cf051a5a241a00ec0e7005a070c0948015024e04e411392251e0e3c447258f0d003a3c52073c02d02f500f68cb8573021a039c01e412b838604ac9b681c30252005409381390d0a48940ca8efb029200c20cac1c3002a0cf407787bb232e37ba0c9d21d0fd10646a168acb1de2294c8c1418b8daa00c2049c115014a0754049416f8d0219ec8a0892e82cf2b7c19b8c4c82c700a4a16816682b70ddc7cb4155817200a41d181c3009604640f381e32bf2461414b40b98096055405c849682ab1a1465f40b9802a012c34282972bf2010c97282911d0e043c05c85c7137e149477289a3194214148b1937302aa3d5c002818a8173043c07c95950e924dcc650404b82b6005401481c302c602e43b286bf146e012c0008b2d15fe27f454181d30166161c59f838112a62d0a0adc015014e00a40e181630172015c3b286ab0b1e1254726852102de02f65418b2d00c627f205cc1c3197d021ea3c803080970054002819103860a640438e8320223c1405c82f7017a27247d08df10096501410440bd8386058c0298029151a0c1c58e84ea817300a4029834a810f014c014834b01721a7404380bd06160ae433283652b4102f604381c32a5231aa043c69d01720c3c18382b9010e48fc1bb40b98322070c0b180530d3a00a415791672536467c54681bf036e02f418383bf1cd2273c05c815b09d502e605e80b9037e3c720c8c69d1916029c20f928682c7058c66340878cca021a0c7c725117506361a882e4828f051c052418b8b0e13e42b58001031a070c340867b01de2da45d78ee306a60d2c0c58d46831b161c0c6917702e906362c685870ad611e40c683770b01063623c8b4f06ea16020c5d1830d02062c34e86990972092a0c5d1831fb214645bd85a91cc246d46a041899b4a1b120c3c56b248906167748f1509ea3c1a0c1c88d0f8e14540d5819f01990136256804c830303ec013417fac2200c20bec49f02e105ee0e1957882ef125c0bacdbf006105ce90e85a082e3385c018404f9b0e170c027416f9d263a547418e8905de07f201dc37f0075022e0f1808a82d31a145c1416780520e0a04fc613013d059604b81d324b9058613786b082bf1a04510415b86ea37020a9c48b1b11053e32e8560813709f404d414995ca2b320a3ca3f1409048694d8bcb26e5041e34286c481ff55e413d80c281bb21b42168f9e81af017c058909881a3127c018407b870e025c142402f805e00c402b807a805f11e49b68479005e02866df869b138611d2017c02f014233cc03d40a1805201ee0178035902a09141d88ae8805f259439c40138bee01ec017849f0bee452400883e507c200bc02b84790d7a004c061895517de3064098832312122e5c2b5856305da05244c84013805e1af42fb91490026004400683e522f2015c050803501a21d1c15c40d18bee00bc02b917907c20f948a4800d0022004ca2080a1006a185c9108568814310ac39840358142100c77880710ba254440198fa91e1a3d3474690490996253c4f4804b05e640fc06b803481431af424b83f9126d00be01780a10bee03741f0917903864db475d8071000251fc438402f806217dc01780d08143028406ec0310bee034670b958907c102862fb80a101de0f82050c9e90d0a27f40f88a04813b1d24536814e810700541cc404d9d823ac476340419806122c5084025893a0272001c08300820044001802501420134113933321ca190c1d18045001a042c094800501a2273c59740d185264fc4734824b1da2460c387869b018206cc06e404d814201040418025008a000c137800d02161f4c0268e6901a24dcc11c86431fce4242068c0a10082020c012810f001e23ca026c9cf00990286001804101060094022826f2af2041c07f810b008a55e401581290fa60344113951112f602842748c2d191a2e6a068d4e91d0a4074068871d0b7e450a07fd05520423c543dc874081ab0f6c4794083800601147a740258006011404187170049027689480308107000c020829705260034007804501aa095c0098ecd0e5e1c4c137802b00221f4c04e90db1d8a03fc0a3881d2036020c2118e491fbd0276009804500820a4c006800f00060a5c06a82571d9a1874029838f29e6005412387130646048434586a7183602745f780791aed048638983b70e76306c04e8bef272e2f9a06ac297071e0a4c13788f32c0e3b4c323815312ba55e411f951101a2) (ReplayFast.packedGroup 6 0x17d42f985cb04de008c35f8037103a02dc049c1151f0500de355875d0e8e3c0c7fe8fed028200dc5694025804217d402393570235008e9a6893901be4b52010c6430be60084928873480430344321875900422b2ca2986028043008432180a9093e4e840124021803e0154938401f81a20e4c05585f3003e008c010863301524db404c85030049008653c85cb005218dc3398021222a04545cb402196c63ee40c5401f81a60354010820f0be603442e585c911e6007c872802908f20e4c1ba80470c3a024a010c0d107260084b0180d581a20e4c30880d50f1a510c31984110265035ea1088f281ab18dc06883930ce600a42f980d3052602ac22481eb0112270c09882110fde000c208812e81a703441c98375015617cc2e5861d01a60354014820f0112046489194db026644540e8811502b903560688393050e0084004836301510086321802114f1034e068839301a600a40108633296d034e06882870c22011c9ab849925360892068c5f3008e034411c82972bf20de2068c0d10be602ac14b804701a617cc3b295290b9618440919429268e088a069c5f3052e1d94023867500fa04b42d880b9093d03462f980ab052e57e40688023008e09bcaa685f525ca3d5c0ad40d18be602ac2e5804729220a5a055c5f3045502a62e586110c6e4b548ae927500320b443a4838f14a9022601f80890472190c1a0915c8113008c02b8089284e273a044c03f015202ac321802300ae085404489cf1de254f42d4949481131c3c04440ab8c6e1cd4382915c815318440118057007e26d4080809901133bc44e740238c2200fc0f590db0bea3c8c08084af25220e3c14980d328920f9404480ab00461ed2044d42708e233447278a07006100fe01f80290042070c044934d285a02a492c85f5080d02a6014803f004218440e18089269a4b5400b915d000218cc4a6870502460352044c029007e008405492590bea022436340a9805200fc3088021000218cc8c9894d018e1a74a8f8089006200341f3869b029502260149453080d00fe01f80212522436a01fc03f003a00843638cbf06ea36942b58939235a45dc191802921b64a5c8a895890296003c7fc894101aa0014100403f8386008449c87352a8a03e42fa811e8043025401486bf002a008401f8089014e4d5c96a8f9b25ca05541438b8e8113008400a80a7007e02540aa89bf004200fc9488095002a1afc0148287055e0e8ca1993571ad500fe0109291023e008406c801500521e22010c095021e1b04014802101b200fc96a8027002e23ca01fc057023e008601480950746015c00086bf011a1b0401089bf007e02a492892452036041c038850b0a123f64085808905b102a601f8021137e1b0404a815500520e8c02b86bf0eb2207425a84c30e1e0c3c014829304de0e8c08780a91632158c5c986b8815304640948003139e3174127403f8d82008413780570d5600fc80c402180ae1b04355802120324eac01fd0470fa600fc58c8ad28043015c360909b005202540aa83a3002a1afc054870f0b5200841cc40a98a36520204ac6c10d7e000401481bd00a6254c8ae8057023d02362e885d70b961ca4999406f83ce01ba03ad14725f100b63b3876d0d6d007600a802d003a01d40b8849f00eb4db403a860d201101d6046868903c601d4053920d029e162c1b68f052256051a046c075241a075a03acbcd00ea1a2432d875b03c6153c1cc92c307a24b4c0a0803a80eb0d0c016c07503ce1ea403a81e307a205a405380e70a9e4104016924501520d04398899f255e1d6c3aa80ed012a07b4a88402d805a039c03a92450eb60232016c07507a205a407381e3014e4b4c82080d12af2406c3ad802c81a3029c7c681c71e2102563778f0d1e0a3c4404a952680eb039c24f80311c2e01d470b81c31c2e11e40774095885a392a048c4af2c3d022e1a480988077304c0838c4b01a204ac5fd8797143a122c0f180a500762ce40c3805c80770344083812b0116078c0528c4b189a18845fd8a1d03b2122c3cb810d01220c8c19e83b51be63de45d28bd7106630f43b6869310522d9c01d936717d10246068812b011631345fd8ba506663fdc29a91691889022e5d2810d01a2215c5eb92450ad6041c9bc808b06921c4c0958bfb143a0764625848b0f2e168c4db8325070a0ed406b8ff7106e20ec40f87dd0f8e4b5c07a8091012a1e7c4488543276a07fc9b980dd16cd04ae96e810c81a3041c62580d11891041e0838cc50219041e08692dd17f628746268107189204f49914107821a4b745fd8c4d0f2600a40f181390256041cac18ba528fa5224199959f225e03fc7f7412b814a2fec50e810d005204aa09cc10d143a00a409c412b96721cac05a812a827311fc095d5831879043656f8c13021a018c50e410d9826043409c8c49029204ac50e8eff17f6057c4e9805316cd057e0868eff17f6287456f853100a631145b3890310da50b4437956917ad05266248c131896034624380d08273304c0868adf26da3bfc0458a1d17f6074c09c8c4b0932189415d879716ce4dcc0ff89112b1a54b209cc10d1dfe2fec50e8adf00a6110c5b38c3d121e0ecc5eb410d95be31340868a1d027200c460980630292312424a8c3d016a00145fd81672771052650e879103b614f42d788b7107a00149ac8bfa8273287409c8c3d08fe)) (q (ReplayFast.packedGroup 6 0x4caa5403580261752000c0290001004600880032165005e04d80350026010c00b801d022a00d400e809900261cd4380950501b608ec2f980650cb61bfc4b7870517d658845ed8bbf00a211dc87584990061029e90e80152c8d00d600e87390069005e05380ab059e1b642e8801d0e6a04940568243002d02b604d80a701560b3c2e8801d0db21cd409281e7048a3cc2055c0e501d20074925809a814f0074a6d809b802605f2046c013007e1b12040c013007e357a03ec49f274101e6355804700460e8a039c00527450006000878680e300041b7406d8002050a032c0012281006e0098a5d00a6004c2ea80570052047c4f8811b22ba1c1400d40238066306a00fc01f027601cc036401f8c9a10fc21e813f08a601b2004c14d00ca00241c993c1241a02e2004c071003e01942c39121002a4d5c01f8029004611e400480470746046a011c065002a01c400f803f0b0e4484a1480230e46086a011c013197d007e032814d002a004c03c8023197e02e4004801f023d01e600a935700ca00a403887592b5601e434e91b705724a444c2811a80f3053400a95ab00e21d649ab9429137e019401f802904de15ac00992d500f237d4040808d0c6617d404d8a7900fa0542046c071002a019401f814d137e1d649ab802925aa56ac03c80131bea020425a8669011a029c055408d8052000434d808c815700a408f8e0300ae3cd401840a780e21d6403284b5011300a40444081896a50a4014856b0586555c8f3811f013612c203cd35700524b5425a94290ad6004c9fc9121013601e42eb869705a219a436380eb08f2047c7b783230ac6336a03cd12126ae00a496a84b500f2020422584b1023d026e01480130b9618cc1688a7902ee158c8bb847928d901e6a1493f9096a004c334807924421d3a044c4b102ed01e62d6869b02ed0196049814d013601c42d88e590026002400a935700ca161c98394292512552c064811f27f20c0a032c0710136161c983801526ae004c7d7803300ca44ba038c0130eca01c40148013031101c6000801300f20054a1480a7072601c43ae9251141a195c1504079802600540538071023e1d74948954a80e30004009875d2a96283400f4047800a2fbc01cc031008e01c41a08033007201de1e881e7018a4912023c047183101c6023803100e2125460c4071823249c40bb40478062011c03b89090ad60eac0098071002a36942d185a905720dcc3a388ae80e301dc49e85a30e1e01c203bc3ab006600c41918a79012a5872023c013012a357a01cc3d115a900ce013801500f200cc0238479198a0eec1d5808906ea034441991e10052004c01c8293048e02ac7d7805b8dea2d7a01cccc507760eac0448013244a016c48e8039121215ac29b405b87760eac9128cc5011200a40098faf00ee016c5094033814e4d5c00980291116000401980fb067a52d439e40798052004c03c954b249901e61dd80bb002601e47e680ad0f4602da068c3af075a076450c4079815a023c66283bb13f62cd457e879300f247da05dc3ab002a0be2056c3bb075600a411386ab002a0be480785e51e0a02b46f88c850d56339205bc0130ebd02b6009901080b7076402d87ff019a1e4c3e28a651072538203bc9fb166a016c03b40ab802600a42ff40a98052028e009888a8143004c362409b802617fa049c0130d95022653c832301f5021e19194db0ce501fe009802923d901e623c8047802602ea013c01300524a22009c01d004e11e400980a1104a009e00e8685004e00c4360804680b702cc05a8b608027070c009801d1469004e0e180470cfa1a0c00e8012808f007412240138322004c08f40458efa0a7a00cc079008a4b64023807900b60d0400c89d51429006603f841126da01fc03c805b008e0d241a089d52a8e0b3c00c87792a2205fa03fc05b008e00746af4045808a00541264079808e01e403f801d00b61b1203fc07f289a127c2b180470692016caa38aa3068251340f392210f42544203fd44d26da062c70b8ec880f34abc02dc04706920d0400e85f500ae4db4948929300b622b47db86970d3a01e4018856301c501e60b080871b3a0a4c12c927c80b7011c1db805b00ae0074aa2405b808e17d494992d900ae0d24000814506f63f3c03c8030808f1ce4a0a8130808700740564037a1a60a044e54017aa221ec2006c001001a005c00c89c300b5009600e82970095008e0218296804302d434891db2599007e3088101008e17242f9801f0472008496a801726ae23ca010c0250042007c11c80d100464a6c18785f30d3a46b440e9245092d009600f8021061e08e4068839306ea17d42f985cb008e0a9c40e8025007e46b43ae84790e8e050408683d1115d009600f823900470d04321402181a2007c11c8c5706460e4c2fa85f30b96011c1a5959d1596240c319872f00320084153881d201a491420d809b232e158a010c01f047256742f9804717a5007e06880ab0bea172c137801f0042008c10782cd004a0a1c0788fed022a53fca9040258156172c0108023041e0b34113801f0bea17cc1378293054e024ca7f8f6d0212040c03f40238046007c2fa85f304de022479c4023804202ac2e59115008e18442e485f30bea007c1138023000600a402a80a30c02079c24f8e171fe5008e06b918d1de20442010c025004200fc00f80d10156) (q (ReplayFast.packedGroup 6 0x79c1e8924526da126497c80072aa600ec2b5847908a2273c232845f08ce0b9401e80e106be1244007813702b20d543a484030572460c37b8027140a2eb45d78b7303a618843c7853b24e6054c75288fd00421f74039816b0506438487a40278646009c00081d5070a05b41d64027868601cc1c68ae71c4e0b5c8398a4f1d3d0046005801b001a03cc60d8a13183a00441a1833b260616e45668bd108f212648bf8b5f0afa0482008c1e303ce009c0c38010804f029409f92f9182d006e006800b024e079c303936d248a00641a48499003604dc0e780bf0182119c036821d0076273c0348acc8037078c0058347248a15ac00680f30132004600080a51836284c6f187971ae900360058127248a0034008957d031a57aa008c00b001a0d2430381e3014a00140ea80010646004460a8bd11bc60eb441b881f276a014c6c1401180160264006c00b26da11e4922944d000a01e44e7800d06a20b9461580a924450036005936d248a513423c8079139e079c9e9809f105a0282005c00b001a079c0f1801b26d9002e006800522d2079c922813329b64f4ca2681171d96002c043878d005244ba006c1e70266270c07094db26da45a40f183d125f2554c88f85731e7a055c015800f0076005c24c85d3006e013411880710c8e113428f87352b7648ec00881051615002e08f80fd00aa00cc028821c8003002c601807d03ce49149e9936d0ad62fe423c800125f22ffa000cbef00422ff41f58a11016a0004561806300fa078c05281d523ba1efc433845d0eee1f0c42c813f0aa6019c089850f17924a9430386271809002e5f7800317de000456186250d5600845fe8c050c8614d4822400180fa078c052802117fa003460286f914220f4401d852f17de000459380970016009c014958316ba2fe405983eb08fe238a005c07d03c602945088001164e025c0108bfd07a200ec5f781d5001a301460180410c42002c06687bf0f8e226c47286b3005a19ac35783d317fd002e601802117fa01f41e8803b17de00346028a111336078c05281d500022c9c04b804100be3be4310852f0df2069c0d5800b0f861f043e388890fae239428a86b309c21364141400b942202bc05881a7001a301403e83d10076300c0108bfd17de266c0f180a503aa000459380970082017c77c86e70dc6382c03286210a5e1be411380cb00c201ac47294f10d6600b4346868f0fce19ac3f2882707a6002c19c8bff094e15c443a89ae80d7025c3ee818309c213640b2405f8c4214bc37c88fd11f61f1c0c188c30196033425384a529e21acc02f8061015e1e9c346868f0cde1f82032c0970dd203dc1c48ef911fa1f743e391d08003008403e8bef03ce000401380410062126497c88e0800300845fe807d07a200ec5f7800d180a2d740008c03008201ac1e5400180422ff403e83d100762fbc0068c050052560c0008bf929122e2c1f586e9205500365f7807d0042079c9228349003201940c9800d1afe35aa006c349001a0196318838a801b01f40108607248a00641a481e7032605cc0068d6a804301f4010860700de2fbc010870f00fa28446028fd91d724a0c03281ff2b6a2d7422180b32abe300a037c02100fa01dc9b6406b8dd22e2a032c07d1422019403794dd17dd008600a8021180601f405b802928fa0282010c6ab004201960208bee804301f405d803b113a029409f81d5142200845ae80b317920e7c0488c050f1e2fbc31088a92abe14ec46f88e511ee01ac17d92728043031403a807d016e009c6018a1117de010405c808b180a1e3c310802117f20304032407580fa10cc040807517fd020603e83d1016e009c06789570172029450880ab03aa2fe405a80cd012e2c9c0478bc90076020406440cf817201f405b80c117de022c60280c500cb0f445ff807d03ce1434032803b0a76033c0408b2722d20074468898f1df9033e05281d5179203265ef882f171502ae03e81e300fa02ac44e40c5a9ca01f2055c0bb0076029460187c711ca1efc44d87c311ee216405b8bc900fa02ac045936d180a11e437d80c514662fbc8b1853b0c420fa4393802d10ee10ba062d37900f902ee1e8807c8173078c03e40b781220d2c8b4807c815b00bc08f407d97de000c6008a1117de301429e8791015a2b0c031845700fa2fe434d808c815b05f45088c0117de301429e848928ea22c43e281db02ee1a6c0138b5d0166033400a80a5012e0004593407d942230045f7853d091251d445887c503b6033c0598b5d0f22115c5fc807d180502ae601878f180a02460018bee80d304d40348b9481030e3c99b407d88620fa403e4071806e1714869400380060074038808107a2079c9b6924507a61d6400c809108b20264053cf6f0075026603892450eb2024400c83d1002a465c6b54091ab0e0d441db4081810205f2001c739007e005cb10875d0006161c0be4003802e58843ae80190e6a1bfc3828739007e2fac04c801500e204c44e19197156e37f4215849f093216c423b83d30ae6124c00180a680e3024400e952900e212bc398409180e2005c0484071802e1d7c3a1874500e202ac76f817c8157005c3af91590e921d0cb1095470ce24af400a80ab232e28bc4e2924306825704ace93f11ad60dcc0c7854a81574a5c58c803a80ff004c26a406f892a01fa032c1e300dd014600992888087) (ReplayFast.packedGroup 5 0x14003800d248a000440e936d0b6204c4945812d0232002439780031a5100269b69245001a00042d8875924424a2c42a92d9026212442b180c3172d00069b692450afa16c41e8800b248a00343ac936d0b62015c945812d2442045c08c800f0efe004400080088023119452f4001a48a4db41e88019026200341c985b1251615f419181e3000100260098008801f4db43538010801b4db492285b1001a4a2c96c9221002e1d7c8ac936d248a16c41e8801107c20f8c2e3800f0fd242aa006d36d248a15f42d883d100174b64945863d014d000601d80a515ae00040ea8015001a072441b800b175e235c5d3400d9baa53b40064015943e313c62c84811751004e137814d000a004c00a83d10076001c8444015a78a026a009c017198d000e00195ba8023000c24c400d8006317a005c0031759002606188da800b05f4001c0030146010c15c869b001603fc0024003800a015c02285f501f200142fa9149001e003400180130012015c022803100a6031c28994b92a760042002c00b000a00545138015000a007c005801b007618cc01a877d0d7e5624044401180222cb2002c005002b55e40498479001a2b3402395111c520282002c0030016012c1ba801f000a005400e401f801a000c00480131d1a4eac05e401d80260034001801d001202940ea800b064600041d6883b0f8e1aac00f8b2d150627f405e8d852a563a4c74485e91d09007e009800d0006007400480a503aa002c1918001075a20d4405839b1d4e3934355953b211e3cbc89b824708460f645668a13183a4894420807b0e363c2442681f1009e3d7c02e81a5003d006e009800d0006002494c80bd023a3cba001c049000a0024009829706ea0a4c123800100160c8c0ea83ad1066478400d81770006001c1e8869d00a6383c0468ad680371a6c28980a1011a11e404a807880070004005800d00b605dc001803f011a51f41d180ff0d32024c23c825d0071002e010801d015a00340058177078e05e40178023010a006a011c00d004602b4028942c804702b402c800d005e046a005c00b0261008600e800d015a2ed404e401d8046008400e800d01b200940b1915d285a11e402b89cf008d0096010802312ca047a00dc4790035008e03f801c8043007403f80230042015c00e845f08f2273c03c4023803a1a6c51340218a26007633c801d0012004c1498180803b005433c8005003a5544a9c8e130142004c0048293001a00941db80832c8e0d741d1401d80260f4c0bb401ba25e011a008d47313f90036014823f01261aac01180c3277e0232003c011003600340f180a50016049c00e832301e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32455 : (runProg 6 (evenMask 217) (s32455,get4 s32455 0) p32455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h122 h126 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R (R Z7512 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z922,(R Z4795 u72 72),Z922,Z922⟩,⟨(R Z1814 u100 100),(R (R Z5721 u38 38) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2606 49),Z6619,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,Z7643,(R u65 Z227 65)⟩,⟨(R u18 Z1095 18),(R Z5198 u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2038,(R Z5960 u68 68),Z2038,Z2038⟩,⟨(R u126 Z2790 126),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R Z485 u12 12),Z3866,(R (R Z7826 u108 108) u122 122),(R Z485 u12 12)⟩,⟨Z1361,Z5320,Z1361,Z1361⟩,⟨(R Z2184 u108 108),(R Z6151 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z710,Z4438,Z710,Z710⟩,⟨Z1508,(R Z5525 u90 90),Z1508,Z1508⟩,⟨(R u126 Z2380 126),Z6412,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3256 127),Z7150,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u65 Z29 65)⟩,⟨Z966,(R (R (R Z4872 u38 38) u72 72) u102 102),Z966,Z966⟩,⟨Z1832,(R Z5763 u100 100),Z1832,Z1832⟩,⟨Z2664,Z6663,Z2664,Z2664⟩⟩,⟨⟨(R Z294 u72 72),Z3745,(R Z7692 u108 108),(R Z294 u72 72)⟩,⟨(R Z1153 u24 24),(R (R Z5225 u90 90) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R Z5998 u68 68),Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R (R Z6817 u68 68) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4022 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,(R (R Z5354 u38 38) u102 102),Z1393,Z1393⟩,⟨(R Z2236 u108 108),(R (R Z6295 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,Z6995,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5548 u90 90) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6483,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7309 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u65 Z66 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z5105 u90 90) u100 100),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1897,(R (R Z5792 u38 38) u102 102),Z1897,Z1897⟩,⟨(R Z2697 u100 100),Z6703,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3774,Z7734,(R u79 Z346 79)⟩,⟨Z1254,(R Z5258 u100 100),Z1254,Z1254⟩,⟨Z2121,(R Z6023 u68 68),Z2121,Z2121⟩,⟨Z2897,(R (R Z6843 u68 68) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z630 15),(R Z4198 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u76 Z1430 76),(R (R Z5387 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2264 u12 12),(R (R Z6360 u24 24) u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3140 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4610 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5577 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2515 49),Z6544,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R (R Z7401 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z154,Z3665,(R Z7587 u122 122),Z154⟩,⟨Z1065,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1065,Z1065⟩,⟨Z2006,Z5818,Z2006,Z2006⟩,⟨(R u113 Z2739 113),(R Z6736 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7766,(R u65 Z434 65)⟩,⟨(R u18 Z1299 18),(R (R Z5279 u38 38) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2146,Z6087,Z2146,Z2146⟩,⟨(R Z2961 u122 122),(R Z6878 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z688,(R (R Z4278 u38 38) u102 102),Z688,Z688⟩,⟨Z1482,(R Z5465 u100 100),Z1482,Z1482⟩,⟨Z2340,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2340,Z2340⟩,⟨(R (R u126 (R Z3226 u122 122) 126) u128 128),Z7104,(R (R u126 (R Z3226 u122 122) 126) u128 128),(R (R u126 (R Z3226 u122 122) 126) u128 128)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4770 u72 72) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5656,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),(R Z6583 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7494 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R (R Z7516 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R Z938 u17 17),(R (R Z4819 u72 72) u90 90),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨Z2619,Z6630,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z238 65),Z3719,Z7649,(R u65 Z238 65)⟩,⟨Z1111,Z5202,Z1111,Z1111⟩,⟨Z2048,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2048,Z2048⟩,⟨(R Z2802 u102 102),(R (R (R Z6798 u24 24) u68 68) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u76 Z498 76),Z3881,(R Z7839 u122 122),(R u76 Z498 76)⟩,⟨Z1370,(R (R Z5330 u90 90) u100 100),Z1370,Z1370⟩,⟨(R (R Z2188 u108 108) u122 122),Z6159,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3057 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z714,Z4458,Z714,Z714⟩,⟨Z1517,(R (R Z5532 u90 90) u100 100),Z1517,Z1517⟩,⟨Z2387,(R Z6430 u108 108),Z2387,Z2387⟩,⟨(R u127 Z3260 127),(R Z7157 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7537 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u18 Z972 18),(R Z5059 u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1836,(R Z5770 u100 100),Z1836,Z1836⟩,⟨Z2670,(R Z6672 u122 122),Z2670,Z2670⟩⟩,⟨⟨(R Z298 u102 102),Z3756,(R Z7700 u108 108),(R Z298 u102 102)⟩,⟨Z1171,(R Z5229 u90 90),Z1171,Z1171⟩,⟨Z2095,(R Z6003 u68 68),Z2095,Z2095⟩,⟨Z2855,(R (R Z6824 u68 68) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z603 76),(R Z4038 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1398,Z5366,Z1398,Z1398⟩,⟨Z2241,Z6323,Z2241,Z2241⟩,⟨Z3093,Z7016,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2467,Z6495,Z2467,Z2467⟩,⟨Z3326,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R (R (R Z7560 u24 24) u88 88) u108 108) u122 122),Z88⟩,⟨Z1025,(R Z5112 u90 90),Z1025,Z1025⟩,⟨(R Z1919 u102 102),(R (R Z5798 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6715 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z366,Z3794,(R Z7749 u108 108),Z366⟩,⟨Z1274,Z5265,Z1274,Z1274⟩,⟨Z2134,Z6031,Z2134,Z2134⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6849 u68 68),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4214 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),Z5398,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2295,(R (R Z6366 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7088 u24 24) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5599 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6555,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R (R Z7407 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z164,Z3683,Z7595,Z164⟩,⟨Z1072,(R (R Z5158 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2013,Z5839,Z2013,Z2013⟩,⟨Z2750,(R Z6745 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R Z7788 u108 108),(R u65 Z446 65)⟩,⟨(R u18 Z1303 18),(R (R Z5283 u38 38) u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2150,(R (R Z6114 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2981,(R (R Z6887 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z692,Z4302,Z692,Z692⟩,⟨Z1493,(R (R Z5476 u38 38) u102 102),Z1493,Z1493⟩,⟨Z2347,(R (R Z6387 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7121,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,(R (R Z5673 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6590,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R (R Z7520 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z949,(R (R (R Z4850 u38 38) u72 72) u102 102),Z949,Z949⟩,⟨Z1824,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2624 113),(R Z6636 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z249,Z3726,(R Z7672 u122 122),Z249⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5208 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2052 u38 38),(R Z5984 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3982 u72 72),(R (R Z7847 u108 108) u122 122),(R u15 Z524 15)⟩,⟨Z1377,(R Z5336 u90 90),Z1377,Z1377⟩,⟨Z2197,(R (R Z6240 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3068,(R (R Z6956 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z718,Z4482,Z718,Z718⟩,⟨(R u126 Z1536 126),(R Z5537 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,(R Z6448 u122 122),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7164 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3613,(R (R Z7543 u24 24) u88 88),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z984 18),Z5076,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1843,(R Z5776 u100 100),Z1843,Z1843⟩,⟨Z2682,(R Z6679 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z305 15),Z3761,Z7715,(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),Z5236,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,(R (R Z6010 u68 68) u108 108),Z2104,Z2104⟩,⟨(R Z2881 u24 24),(R Z6830 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4146,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1405,(R Z5376 u100 100),Z1405,Z1405⟩,⟨Z2247,Z6344,Z2247,Z2247⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7028 u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4574 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R Z5559 u90 90),Z1629,Z1629⟩,⟨Z2495,Z6519,Z2495,Z2495⟩,⟨Z3353,Z7340,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R (R Z7564 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1048 u17 17),(R (R Z5129 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1977,(R (R Z5803 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2712 49),(R Z6723 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3811,Z7755,(R Z379 u24 24)⟩,⟨(R Z1286 u90 90),(R Z5270 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2138,Z6062,Z2138,Z2138⟩,⟨(R u49 Z2921 49),(R (R Z6862 u68 68) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4226,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,Z5406,Z1464,Z1464⟩,⟨Z2312,(R (R Z6371 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6562,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7445,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3690,(R Z7617 u122 122),(R u1 Z201 1)⟩,⟨(R u18 Z1081 18),(R (R Z5162 u38 38) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2025,Z5848,Z2025,Z2025⟩,⟨(R (R Z2774 u38 38) u62 62),(R Z6767 u68 68),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z452 65),Z3849,(R Z7795 u122 122),(R u65 Z452 65)⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨Z2154,Z6123,Z2154,Z2154⟩,⟨Z2989,(R Z6900 u122 122),Z2989,Z2989⟩⟩,⟨⟨Z702,(R (R Z4384 u90 90) u100 100),Z702,Z702⟩,⟨Z1497,(R (R Z5511 u90 90) u100 100),Z1497,Z1497⟩,⟨Z2355,(R (R Z6392 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R Z7132 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u18 Z875 18),(R Z4780 u72 72),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1787,(R Z5710 u100 100),Z1787,Z1787⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6598 u122 122),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3493,(R (R Z7504 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u65 Z25 65)⟩,⟨Z960,(R (R Z4866 u72 72) u100 100),Z960,Z960⟩,⟨Z1828,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R Z6655 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3732,(R (R Z7681 u108 108) u122 122),(R Z270 u38 38)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5992 u68 68),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2837 127),(R Z6808 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4002 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1388,Z5345,Z1388,Z1388⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3082,(R Z6981 u122 122),Z3082,Z3082⟩⟩,⟨⟨Z722,(R (R Z4518 u38 38) u102 102),Z722,Z722⟩,⟨(R Z1547 u90 90),(R (R Z5543 u90 90) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6466,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7171 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R Z7549 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1005,Z5082,Z1005,Z1005⟩,⟨(R Z1892 u38 38),(R Z5784 u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2691,Z6691,Z2691,Z2691⟩⟩,⟨⟨(R u79 Z340 79),Z3765,(R Z7724 u108 108),(R u79 Z340 79)⟩,⟨Z1236,Z5247,Z1236,Z1236⟩,⟨Z2109,(R Z6016 u68 68),Z2109,Z2109⟩,⟨(R Z2885 u24 24),(R (R Z6838 u68 68) u122 122),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z619 15),Z4170,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1415 u12 12),(R (R Z5383 u38 38) u102 102),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2254,(R (R Z6354 u24 24) u88 88),Z2254,Z2254⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7036 u122 122),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4596 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),(R Z5567 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6536,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3375,(R Z7397 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,Z7576,(R u65 Z130 65)⟩,⟨Z1057,(R (R Z5139 u38 38) u102 102),Z1057,Z1057⟩,⟨Z1990,(R (R Z5809 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2731 113),(R Z6732 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3817,(R Z7760 u108 108),(R u1 Z421 1)⟩,⟨Z1295,(R Z5274 u100 100),Z1295,Z1295⟩,⟨Z2142,Z6075,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R (R Z6873 u68 68) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,(R Z4258 u90 90),Z669,Z669⟩,⟨Z1478,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1478,Z1478⟩,⟨Z2328,(R (R Z6375 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u126 Z3213 126),Z7098,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4754 u72 72) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1735 u38 38),(R (R Z5621 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2537 113),Z6574,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,(R Z7488 u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z218,Z3697,(R Z7632 u122 122),Z218⟩,⟨Z1085,Z5193,Z1085,Z1085⟩,⟨Z2030,(R Z5950 u122 122),Z2030,Z2030⟩,⟨(R (R Z2779 u38 38) u62 62),(R (R Z6778 u68 68) u122 122),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩⟩,⟨⟨(R Z480 u12 12),Z3861,(R Z7818 u108 108),(R Z480 u12 12)⟩,⟨Z1343,Z5307,Z1343,Z1343⟩,⟨Z2169,Z6139,Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6935,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z706,Z4422,Z706,Z706⟩,⟨Z1502,(R Z5518 u90 90),Z1502,Z1502⟩,⟨(R Z2371 u62 62),(R (R (R Z6398 u24 24) u88 88) u122 122),(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨(R u63 Z3247 63),Z7142,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z4788 u72 72),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1808,(R (R Z5717 u38 38) u102 102),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u122 122),Z6608,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3500,(R (R Z7508 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7513 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z925,(R (R (R Z4816 u72 72) u90 90) u100 100),Z925,Z925⟩,⟨(R Z1815 u100 100),(R (R Z5722 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2608 49),Z6622,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,Z7645,(R u65 Z232 65)⟩,⟨Z1096,(R (R Z5199 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2039,(R Z5968 u68 68),Z2039,Z2039⟩,⟨Z2792,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z486 76),Z3868,(R Z7833 u108 108),(R u76 Z486 76)⟩,⟨Z1364,(R Z5327 u90 90),Z1364,Z1364⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6152 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3050 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z711,Z4442,Z711,Z711⟩,⟨Z1511,(R Z5526 u90 90),Z1511,Z1511⟩,⟨Z2381,Z6416,Z2381,Z2381⟩,⟨(R u127 Z3257 127),(R Z7151 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7532 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z967,(R (R (R Z4873 u38 38) u72 72) u102 102),Z967,Z967⟩,⟨Z1833,(R Z5764 u100 100),Z1833,Z1833⟩,⟨Z2665,Z6667,Z2665,Z2665⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3746,Z7694,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z5226 u38 38) u90 90) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R Z5999 u68 68),Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R Z6819 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4026 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5356,Z1394,Z1394⟩,⟨(R Z2237 u108 108),(R (R Z6296 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3088,(R Z6996 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z730 15),Z4538,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2454,(R Z6490 u122 122),Z2454,Z2454⟩,⟨Z3323,(R (R Z7310 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z5106 u38 38) u90 90) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1911,(R (R Z5793 u38 38) u102 102),Z1911,Z1911⟩,⟨(R Z2698 u100 100),(R Z6706 u122 122),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z349 u72 72),Z3787,(R Z7736 u108 108),(R Z349 u72 72)⟩,⟨(R Z1257 u17 17),(R (R Z5259 u38 38) u102 102),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2130,(R Z6024 u68 68),Z2130,Z2130⟩,⟨(R Z2906 u128 128),(R Z6845 u68 68),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z631 15),Z4202,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u76 Z1437 76),(R (R Z5388 u38 38) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2265 u12 12),(R (R Z6362 u24 24) u88 88),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7084 u24 24) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4614 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6547,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R (R Z7402 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3666,Z7588,Z160⟩,⟨Z1069,(R Z5150 u100 100),Z1069,Z1069⟩,⟨Z2007,Z5819,Z2007,Z2007⟩,⟨(R u113 Z2743 113),(R Z6737 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z7768 u122 122),(R u65 Z437 65)⟩,⟨Z1300,(R (R Z5280 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2147,Z6091,Z2147,Z2147⟩,⟨Z2968,(R Z6881 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z689,Z4282,Z689,Z689⟩,⟨Z1490,(R Z5466 u100 100),Z1490,Z1490⟩,⟨Z2342,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2342,Z2342⟩,⟨(R (R u126 Z3227 126) u128 128),Z7105,(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4772 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5659,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),(R Z6584 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3528,(R (R (R Z7517 u24 24) u88 88) u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z940 u17 17),(R (R Z4822 u72 72) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨(R u113 Z2621 113),Z6631,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3721,(R Z7651 u122 122),(R u65 Z239 65)⟩,⟨Z1112,Z5204,Z1112,Z1112⟩,⟨Z2049,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2049,Z2049⟩,⟨Z2806,(R (R (R Z6799 u24 24) u68 68) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z500 76),Z3885,(R Z7842 u122 122),(R u76 Z500 76)⟩,⟨Z1371,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1371,Z1371⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z715,Z4462,Z715,Z715⟩,⟨Z1528,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1528,Z1528⟩,⟨(R u126 Z2390 126),(R Z6432 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3261 127),(R Z7158 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R (R Z7538 u24 24) u88 88) u122 122),Z35⟩,⟨(R u18 Z973 18),(R Z5063 u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1837,(R Z5771 u100 100),Z1837,Z1837⟩,⟨Z2671,(R Z6675 u108 108),Z2671,Z2671⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3758,Z7702,(R (R Z299 u72 72) u102 102)⟩,⟨Z1174,(R Z5230 u90 90),Z1174,Z1174⟩,⟨Z2096,(R Z6004 u68 68),Z2096,Z2096⟩,⟨Z2859,(R Z6826 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4126,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1399,Z5371,Z1399,Z1399⟩,⟨Z2243,(R Z6330 u108 108),Z2243,Z2243⟩,⟨Z3094,Z7020,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1606,Z1606⟩,⟨Z2477,Z6503,Z2477,Z2477⟩,⟨Z3327,(R (R Z7317 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R Z7561 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z5118 u38 38) u102 102),Z1038,Z1038⟩,⟨(R Z1920 u102 102),(R (R Z5799 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3797,Z7751,(R Z376 u24 24)⟩,⟨(R Z1282 u90 90),Z5266,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z6043,Z2135,Z2135⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z6851 u68 68) u108 108),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4216 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1442 u90 90),Z5399,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2300,(R (R Z6367 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4652,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5601,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z6556,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3405,(R (R Z7408 u24 24) u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3684,(R Z7600 u108 108),(R Z165 u12 12)⟩,⟨Z1074,(R (R Z5159 u38 38) u102 102),Z1074,Z1074⟩,⟨Z2015,Z5841,Z2015,Z2015⟩,⟨Z2753,(R Z6746 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R Z7789 u108 108),(R u65 Z447 65)⟩,⟨Z1304,Z5288,Z1304,Z1304⟩,⟨Z2151,(R (R Z6115 u24 24) u88 88),Z2151,Z2151⟩,⟨(R Z2986 u62 62),Z6894,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z693,(R (R Z4334 u38 38) u102 102),Z693,Z693⟩,⟨Z1494,(R (R Z5477 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2348,(R (R Z6388 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7126,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4776 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1770,(R (R Z5675 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6591,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3488,(R (R Z7501 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R (R (R Z7521 u24 24) u88 88) u122 122),(R u65 Z22 65)⟩,⟨Z950,(R (R (R (R Z4859 u38 38) u72 72) u100 100) u102 102),Z950,Z950⟩,⟨Z1825,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2632 113),Z6639,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z250,Z3727,(R Z7673 u108 108),Z250⟩,⟨(R (R Z1125 u82 82) u88 88),Z5211,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2053 u38 38),(R Z5986 u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z2815 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3986 u72 72),(R (R Z7848 u108 108) u122 122),(R u15 Z531 15)⟩,⟨Z1381,Z5341,Z1381,Z1381⟩,⟨Z2198,Z6256,Z2198,Z2198⟩,⟨Z3071,(R (R Z6957 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z719,Z4498,Z719,Z719⟩,⟨(R u126 Z1541 126),(R Z5538 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7165 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7546 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u18 Z985 18),Z5077,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1871,(R Z5777 u100 100),Z1871,Z1871⟩,⟨Z2684,(R Z6683 u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R Z7717 u122 122),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5237 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,(R (R Z6011 u68 68) u108 108),Z2105,Z2105⟩,⟨(R Z2882 u24 24),(R Z6832 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4154 u38 38) u102 102),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1407,(R Z5378 u100 100),Z1407,Z1407⟩,⟨Z2248,(R (R Z6350 u24 24) u88 88),Z2248,Z2248⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7029 u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4576 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5562 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6523,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3357,Z7368,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u65 Z127 65)⟩,⟨Z1051,Z5134,Z1051,Z1051⟩,⟨Z1981,(R (R Z5805 u38 38) u102 102),Z1981,Z1981⟩,⟨(R u49 Z2717 49),(R Z6728 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z406,Z3813,Z7757,Z406⟩,⟨Z1287,(R Z5271 u100 100),Z1287,Z1287⟩,⟨Z2139,Z6063,Z2139,Z2139⟩,⟨(R u49 Z2927 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z658 79),Z4238,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,Z5413,Z1465,Z1465⟩,⟨Z2318,(R (R Z6372 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4696,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R Z5610 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z6563,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7468,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3691,(R Z7624 u108 108),(R u1 Z207 1)⟩,⟨(R u18 Z1082 18),(R (R Z5163 u38 38) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2027,Z5858,Z2027,Z2027⟩,⟨(R Z2776 u38 38),(R Z6772 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z459,Z3854,(R Z7798 u108 108),Z459⟩,⟨(R u18 Z1308 18),Z5299,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2155,Z6130,Z2155,Z2155⟩,⟨(R Z2990 u62 62),Z6929,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z703,(R (R (R Z4386 u38 38) u90 90) u102 102),Z703,Z703⟩,⟨Z1499,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1499,Z1499⟩,⟨Z2361,(R (R Z6394 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u63 Z3242 63),Z7133,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u18 Z878 18),(R Z4782 u72 72),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1788,(R Z5711 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R Z6600 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,(R (R Z7505 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R Z7527 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z961,(R (R (R Z4868 u38 38) u72 72) u102 102),Z961,Z961⟩,⟨Z1829,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1829,Z1829⟩,⟨(R u113 Z2636 113),(R Z6656 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3733,Z7685,(R Z272 u38 38)⟩,⟨Z1141,(R Z5222 u90 90),Z1141,Z1141⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5994 u68 68),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2840 127),(R Z6809 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4006 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1389,Z5350,Z1389,Z1389⟩,⟨Z2230,Z6288,Z2230,Z2230⟩,⟨Z3083,Z6985,Z3083,Z3083⟩⟩,⟨⟨Z723,(R (R Z4519 u38 38) u102 102),Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5544 u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7172 u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3618,(R (R Z7550 u24 24) u88 88),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5093 u38 38) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1893 u38 38),(R Z5786 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2694 u100 100),Z6695,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R Z7725 u108 108),(R u79 Z341 79)⟩,⟨Z1238,(R Z5248 u100 100),Z1238,Z1238⟩,⟨Z2110,(R Z6018 u68 68),Z2110,Z2110⟩,⟨Z2886,(R Z6839 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z620 15),Z4174,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u76 Z1426 76),(R (R Z5384 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2256,(R (R Z6355 u24 24) u88 88),Z2256,Z2256⟩,⟨Z3124,(R (R Z7068 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4600 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5568 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2510 49),Z6539,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R (R Z7398 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3656,(R Z7577 u122 122),(R Z139 u68 68)⟩,⟨Z1059,Z5142,Z1059,Z1059⟩,⟨Z2001,(R (R Z5811 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2732 113),(R Z6733 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3823,(R Z7761 u108 108),(R u1 Z424 1)⟩,⟨(R u18 Z1296 18),(R Z5275 u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2143,Z6076,Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R (R Z6875 u68 68) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,Z4262,Z671,Z671⟩,⟨Z1479,(R Z5424 u90 90),Z1479,Z1479⟩,⟨Z2329,(R (R Z6378 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u126 Z3223 126),Z7099,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4756 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1736,Z5648,Z1736,Z1736⟩,⟨(R u113 Z2540 113),Z6576,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R (R Z7489 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,Z7636,(R u65 Z221 65)⟩,⟨Z1086,(R Z5194 u90 90),Z1086,Z1086⟩,⟨Z2035,(R Z5955 u68 68),Z2035,Z2035⟩,⟨(R u126 Z2781 126),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R Z482 u12 12),Z3862,Z7821,(R Z482 u12 12)⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨Z2171,Z6143,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z6939,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z707,Z4426,Z707,Z707⟩,⟨Z1503,(R Z5521 u90 90),Z1503,Z1503⟩,⟨(R (R Z2373 u38 38) u62 62),(R (R (R Z6399 u24 24) u88 88) u122 122),(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,⟨(R u127 Z3253 127),Z7143,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4789 u72 72) u100 100),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1809,(R (R Z5718 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2594,(R Z6611 u108 108),Z2594,Z2594⟩,⟨Z3505,(R (R Z7509 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R (R Z7514 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z926,(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),Z926,Z926⟩,⟨Z1817,(R (R Z5723 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2609 49),Z6623,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,Z7646,(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),Z5200,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2040,(R Z5970 u68 68),Z2040,Z2040⟩,⟨(R u126 Z2794 126),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u76 Z489 76),Z3875,(R Z7835 u108 108),(R u76 Z489 76)⟩,⟨Z1366,(R Z5328 u90 90),Z1366,Z1366⟩,⟨(R (R Z2186 u108 108) u122 122),Z6155,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3051 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z712,Z4446,Z712,Z712⟩,⟨Z1512,(R Z5528 u90 90),Z1512,Z1512⟩,⟨(R u126 Z2384 126),Z6423,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3258 127),(R Z7153 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z969,(R (R (R Z4874 u38 38) u72 72) u102 102),Z969,Z969⟩,⟨Z1834,(R Z5766 u100 100),Z1834,Z1834⟩,⟨Z2666,Z6668,Z2666,Z2666⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3747,(R Z7696 u122 122),(R (R Z296 u72 72) u102 102)⟩,⟨Z1167,(R Z5227 u90 90),Z1167,Z1167⟩,⟨Z2086,(R Z6000 u68 68),Z2086,Z2086⟩,⟨(R u127 Z2850 127),(R Z6820 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4030 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1395,(R Z5363 u100 100),Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z6311,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R Z7000 u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z731 15),Z4542,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2465,(R Z6492 u122 122),Z2465,Z2465⟩,⟨Z3324,(R (R Z7311 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z70 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5109 u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1913,(R (R Z5796 u38 38) u102 102),Z1913,Z1913⟩,⟨(R Z2699 u100 100),(R Z6712 u122 122),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z354,Z3791,Z7738,Z354⟩,⟨(R Z1259 u17 17),Z5261,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2131,(R (R Z6026 u68 68) u122 122),Z2131,Z2131⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6846 u68 68),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4206,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1438,Z5390,Z1438,Z1438⟩,⟨(R Z2266 u12 12),(R (R Z6363 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7085 u24 24) u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4630,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5589 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6551 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3395,(R (R Z7404 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3670,(R Z7592 u108 108),(R Z162 u12 12)⟩,⟨Z1070,(R Z5155 u100 100),Z1070,Z1070⟩,⟨Z2009,Z5833,Z2009,Z2009⟩,⟨(R u113 Z2744 113),(R Z6741 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,(R Z7777 u108 108),(R u65 Z440 65)⟩,⟨Z1301,(R (R Z5281 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2148,Z6107,Z2148,Z2148⟩,⟨Z2969,(R (R Z6882 u68 68) u122 122),Z2969,Z2969⟩⟩,⟨⟨Z690,Z4294,Z690,Z690⟩,⟨Z1491,(R Z5469 u100 100),Z1491,Z1491⟩,⟨Z2344,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2344,Z2344⟩,⟨(R (R u126 (R Z3229 u122 122) 126) u128 128),(R Z7106 u122 122),(R (R u126 (R Z3229 u122 122) 126) u128 128),(R (R u126 (R Z3229 u122 122) 126) u128 128)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4773 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5660,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6587,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3464,(R (R Z7497 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R Z7518 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z941 u17 17),(R (R Z4823 u72 72) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1822,Z5747,Z1822,Z1822⟩,⟨(R u113 Z2622 113),(R Z6634 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z244,Z3722,(R Z7655 u108 108),Z244⟩,⟨Z1122,Z5205,Z1122,Z1122⟩,⟨Z2050,(R Z5978 u68 68),Z2050,Z2050⟩,⟨(R u63 Z2808 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z510 u90 90),Z3886,(R (R Z7845 u108 108) u122 122),(R Z510 u90 90)⟩,⟨Z1375,(R Z5333 u90 90),Z1375,Z1375⟩,⟨Z2191,(R Z6168 u122 122),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z716,Z4470,Z716,Z716⟩,⟨(R u126 Z1530 126),(R Z5535 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2393 126),Z6436,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R u127 Z3263 127) u128 128),Z7159,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7539 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u18 Z974 18),(R (R Z5064 u38 38) u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1838,(R Z5772 u100 100),Z1838,Z1838⟩,⟨Z2678,(R Z6676 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3759,(R Z7713 u108 108),Z300⟩,⟨(R Z1176 u88 88),(R Z5231 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2099,(R Z6007 u68 68),Z2099,Z2099⟩,⟨Z2871,(R (R Z6828 u68 68) u122 122),Z2871,Z2871⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4134 u90 90),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1401,(R (R (R Z5373 u38 38) u100 100) u102 102),Z1401,Z1401⟩,⟨Z2244,(R Z6332 u108 108),Z2244,Z2244⟩,⟨Z3096,(R Z7022 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z737 15),(R Z4564 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2478,Z6507,Z2478,Z2478⟩,⟨Z3328,(R (R Z7318 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R Z7562 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z1045 u17 17),Z5127,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z1922 u102 102),(R (R Z5800 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6721 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3799,(R Z7753 u122 122),(R Z377 u24 24)⟩,⟨(R Z1283 u90 90),(R (R (R Z5268 u38 38) u100 100) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R (R Z6046 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2912,(R Z6853 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4218 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2303,(R (R Z6368 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4660,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5604,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6558,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3408,(R (R Z7409 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z194,Z3686,(R Z7604 u122 122),Z194⟩,⟨Z1075,(R (R Z5160 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2016,Z5843,Z2016,Z2016⟩,⟨Z2757,(R (R Z6747 u68 68) u122 122),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R (R Z7790 u108 108) u122 122),(R u65 Z449 65)⟩,⟨(R u18 Z1305 18),Z5292,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2152,Z6119,Z2152,Z2152⟩,⟨(R Z2987 u62 62),(R Z6896 u108 108),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z694,(R Z4374 u90 90),Z694,Z694⟩,⟨Z1495,(R Z5509 u90 90),Z1495,Z1495⟩,⟨Z2349,(R (R Z6390 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R Z7127 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4777 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,(R (R Z5676 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2549 49),Z6595,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R Z7502 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R Z7522 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z951,(R (R Z4861 u72 72) u100 100),Z951,Z951⟩,⟨Z1826,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1826,Z1826⟩,⟨(R u113 Z2633 113),Z6647,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3729,(R Z7677 u122 122),Z258⟩,⟨(R Z1127 u82 82),(R Z5212 u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2064,(R Z5990 u68 68),Z2064,Z2064⟩,⟨(R u63 Z2826 63),(R (R (R (R Z6805 u24 24) u68 68) u88 88) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z3994 u72 72) u90 90),(R Z7852 u122 122),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1382,(R Z5342 u100 100),Z1382,Z1382⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨Z3074,(R (R (R Z6958 u24 24) u88 88) u122 122),Z3074,Z3074⟩⟩,⟨⟨Z720,Z4502,Z720,Z720⟩,⟨(R u126 Z1542 126),(R Z5539 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6456,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7166 u108 108) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R u18 Z986 18),(R Z5078 u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1885,(R Z5779 u100 100),Z1885,Z1885⟩,⟨Z2686,(R (R Z6686 u108 108) u122 122),Z2686,Z2686⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R Z7718 u108 108),(R u15 Z309 15)⟩,⟨Z1181,Z5240,Z1181,Z1181⟩,⟨Z2107,(R (R Z6012 u68 68) u108 108),Z2107,Z2107⟩,⟨(R Z2883 u24 24),(R (R Z6834 u68 68) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4155 u38 38) u102 102),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1409,(R Z5380 u100 100),Z1409,Z1409⟩,⟨Z2250,(R (R Z6351 u24 24) u88 88),Z2250,Z2250⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7030 u108 108) u122 122),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4590 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z5563 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6530 u122 122),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3359,Z7380,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u65 Z128 65)⟩,⟨Z1052,Z5135,Z1052,Z1052⟩,⟨Z1983,(R (R Z5807 u38 38) u102 102),Z1983,Z1983⟩,⟨(R u49 Z2719 49),(R Z6729 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,(R Z7758 u122 122),(R u1 Z414 1)⟩,⟨(R u18 Z1290 18),(R Z5272 u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2140,Z6067,Z2140,Z2140⟩,⟨(R u49 Z2932 49),(R Z6866 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z659 79),Z4242,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,(R Z5418 u90 90),Z1470,Z1470⟩,⟨Z2326,(R (R Z6373 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u126 Z3211 126),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1733 u38 38),(R Z5615 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2533 113),(R Z6566 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7472,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3692,(R (R Z7626 u108 108) u122 122),(R u1 Z211 1)⟩,⟨(R u18 Z1083 18),Z5170,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2028,Z5902,Z2028,Z2028⟩,⟨(R (R Z2777 u38 38) u62 62),(R Z6775 u68 68),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩⟩,⟨⟨Z465,Z3859,(R Z7809 u108 108),Z465⟩,⟨Z1311,Z5301,Z1311,Z1311⟩,⟨Z2156,Z6131,Z2156,Z2156⟩,⟨(R Z2991 u62 62),(R Z6931 u122 122),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z704,(R Z4406 u90 90),Z704,Z704⟩,⟨Z1500,(R Z5514 u90 90),Z1500,Z1500⟩,⟨(R (R Z2369 u38 38) u62 62),(R (R Z6395 u24 24) u88 88),(R (R Z2369 u38 38) u62 62),(R (R Z2369 u38 38) u62 62)⟩,⟨(R u63 Z3244 63),Z7137,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R (R Z4785 u72 72) u90 90),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1789,(R Z5713 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2570 113),Z6603,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R (R Z7506 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7528 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z964,(R (R (R Z4869 u38 38) u72 72) u102 102),Z964,Z964⟩,⟨Z1830,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1830,Z1830⟩,⟨Z2647,Z6659,Z2647,Z2647⟩⟩,⟨⟨Z281,Z3735,(R Z7687 u122 122),Z281⟩,⟨Z1142,(R Z5223 u90 90),Z1142,Z1142⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5995 u68 68),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z2841 127),(R (R Z6813 u68 68) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4014 u38 38) u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z5352,Z1390,Z1390⟩,⟨Z2231,(R Z6292 u122 122),Z2231,Z2231⟩,⟨Z3085,(R Z6987 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z726 15),Z4522,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5545 u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z7307 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R (R Z7551 u24 24) u88 88) u122 122),(R u1 Z44 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5103 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1894 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2695,(R Z6698 u122 122),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R (R Z7726 u108 108) u122 122),(R u79 Z343 79)⟩,⟨Z1239,Z5254,Z1239,Z1239⟩,⟨Z2112,(R Z6019 u68 68),Z2112,Z2112⟩,⟨Z2888,(R Z6841 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1428 76),(R (R Z5385 u38 38) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2259,(R (R Z6358 u24 24) u88 88),Z2259,Z2259⟩,⟨(R u63 Z3136 63),Z7080,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4606 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1655 u128 128),(R Z5569 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2511 49),Z6540,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R (R Z7399 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z147,Z3661,Z7581,Z147⟩,⟨Z1063,Z5144,Z1063,Z1063⟩,⟨Z2002,(R (R Z5812 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2733 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3826,(R (R Z7762 u108 108) u122 122),(R u1 Z426 1)⟩,⟨(R u18 Z1297 18),(R (R Z5277 u38 38) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2144,Z6079,Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z680,Z4266,Z680,Z680⟩,⟨Z1480,(R (R Z5455 u38 38) u102 102),Z1480,Z1480⟩,⟨Z2330,(R (R Z6379 u24 24) u88 88),Z2330,Z2330⟩,⟨(R (R u126 (R Z3224 u122 122) 126) u128 128),Z7100,(R (R u126 (R Z3224 u122 122) 126) u128 128),(R (R u126 (R Z3224 u122 122) 126) u128 128)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1737 u38 38),(R Z5653 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2541,Z6579,Z2541,Z2541⟩,⟨Z3456,(R (R Z7490 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R Z7638 u108 108),(R u65 Z225 65)⟩,⟨(R u18 Z1093 18),Z5195,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2036,(R Z5956 u68 68),Z2036,Z2036⟩,⟨Z2783,(R (R Z6792 u68 68) u122 122),Z2783,Z2783⟩⟩,⟨⟨(R Z483 u12 12),Z3863,(R Z7823 u108 108),(R Z483 u12 12)⟩,⟨Z1355,(R Z5317 u100 100),Z1355,Z1355⟩,⟨Z2180,Z6147,Z2180,Z2180⟩,⟨(R u63 Z3037 63),(R Z6941 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z708,(R Z4430 u100 100),Z708,Z708⟩,⟨Z1505,(R (R Z5522 u90 90) u100 100),Z1505,Z1505⟩,⟨(R u126 Z2377 126),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3254 127),(R Z7144 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1812 u100 100),(R (R Z5719 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6612 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R (R Z7510 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R Z7515 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z935,(R (R Z4818 u72 72) u90 90),Z935,Z935⟩,⟨Z1819,Z5732,Z1819,Z1819⟩,⟨(R u49 Z2610 49),(R Z6628 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R Z7647 u108 108),(R u65 Z237 65)⟩,⟨Z1110,Z5201,Z1110,Z1110⟩,⟨Z2047,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2047,Z2047⟩,⟨(R u126 Z2797 126),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u76 Z496 76),Z3880,(R (R Z7836 u108 108) u122 122),(R u76 Z496 76)⟩,⟨Z1369,(R Z5329 u90 90),Z1369,Z1369⟩,⟨(R Z2187 u122 122),Z6156,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3056 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z713,Z4454,Z713,Z713⟩,⟨Z1514,(R Z5529 u90 90),Z1514,Z1514⟩,⟨(R u126 Z2386 126),Z6428,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u127 Z3259 127),Z7156,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R (R Z7536 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z970,Z5057,Z970,Z970⟩,⟨Z1835,(R Z5768 u100 100),Z1835,Z1835⟩,⟨Z2667,(R Z6670 u122 122),Z2667,Z2667⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3749,Z7698,(R (R Z297 u72 72) u102 102)⟩,⟨Z1168,(R Z5228 u90 90),Z1168,Z1168⟩,⟨Z2087,(R Z6002 u68 68),Z2087,Z2087⟩,⟨(R u127 Z2852 127),(R Z6822 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4034 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1396,(R (R Z5364 u38 38) u102 102),Z1396,Z1396⟩,⟨(R Z2240 u108 108),Z6319,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,Z7006,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z732 15),Z4546,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2466,Z6494,Z2466,Z2466⟩,⟨Z3325,(R (R Z7313 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3637,(R (R (R Z7559 u24 24) u88 88) u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z1023,(R Z5111 u90 90),Z1023,Z1023⟩,⟨(R Z1918 u102 102),(R (R Z5797 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,(R Z6713 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z364,Z3792,Z7739,Z364⟩,⟨(R Z1260 u17 17),Z5263,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2133,(R (R Z6028 u68 68) u122 122),Z2133,Z2133⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6847 u68 68) u122 122),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4210,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u76 Z1439 76),Z5397,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2267 u12 12),(R (R Z6364 u24 24) u88 88),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7086 u24 24) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4634,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5598 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6552 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3680,Z7594,(R Z163 u12 12)⟩,⟨Z1071,(R (R Z5157 u38 38) u102 102),Z1071,Z1071⟩,⟨Z2010,Z5838,Z2010,Z2010⟩,⟨(R u113 Z2745 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,Z7779,(R u65 Z441 65)⟩,⟨(R u18 Z1302 18),(R (R Z5282 u38 38) u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2149,Z6111,Z2149,Z2149⟩,⟨Z2979,(R (R Z6883 u68 68) u122 122),Z2979,Z2979⟩⟩,⟨⟨Z691,Z4298,Z691,Z691⟩,⟨Z1492,(R (R Z5474 u38 38) u102 102),Z1492,Z1492⟩,⟨Z2345,(R (R Z6386 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z7116,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4774 u72 72) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2546 49),Z6588,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R (R Z7498 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R Z7519 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z948,(R (R Z4849 u72 72) u100 100),Z948,Z948⟩,⟨Z1823,Z5748,Z1823,Z1823⟩,⟨(R u113 Z2623 113),(R Z6635 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z247,Z3725,Z7670,Z247⟩,⟨(R (R Z1123 u82 82) u88 88),Z5206,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2051 u38 38),(R Z5980 u68 68),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z2811 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z512,(R Z3978 u72 72),(R Z7846 u108 108),Z512⟩,⟨Z1376,(R Z5334 u90 90),Z1376,Z1376⟩,⟨Z2193,(R (R Z6238 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3063 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z717,(R (R Z4478 u38 38) u102 102),Z717,Z717⟩,⟨(R u126 Z1535 126),(R Z5536 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u102 102),(R Z6446 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7163 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u1 Z37 1)⟩,⟨Z980,(R Z5074 u90 90),Z980,Z980⟩,⟨Z1839,(R Z5775 u100 100),Z1839,Z1839⟩,⟨Z2680,(R Z6678 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z302 15),Z3760,Z7714,(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R Z5232 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2102,(R Z6008 u68 68),Z2102,Z2102⟩,⟨Z2880,(R Z6829 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4142,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1403,(R Z5375 u100 100),Z1403,Z1403⟩,⟨Z2245,Z6339,Z2245,Z2245⟩,⟨Z3106,(R Z7026 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z739 15),(R Z4568 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2479,(R Z6516 u108 108),Z2479,Z2479⟩,⟨Z3352,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R (R Z7563 u24 24) u88 88) u122 122),(R u1 Z104 1)⟩,⟨(R Z1046 u17 17),(R Z5128 u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1923,(R (R Z5802 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6722 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3810,(R Z7754 u108 108),(R Z378 u24 24)⟩,⟨(R Z1285 u90 90),(R Z5269 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2137,(R (R Z6047 u24 24) u88 88),Z2137,Z2137⟩,⟨(R u49 Z2920 49),(R Z6854 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4219 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,Z5404,Z1452,Z1452⟩,⟨Z2304,(R (R Z6370 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3688,(R Z7613 u108 108),(R u1 Z200 1)⟩,⟨Z1076,(R (R Z5161 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2024,Z5845,Z2024,Z2024⟩,⟨Z2766,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z450 65),Z3848,Z7794,(R u65 Z450 65)⟩,⟨(R u18 Z1306 18),Z5294,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2153,Z6120,Z2153,Z2153⟩,⟨(R Z2988 u62 62),Z6898,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z695,(R Z4378 u90 90),Z695,Z695⟩,⟨Z1496,(R Z5510 u90 90),Z1496,Z1496⟩,⟨Z2352,(R (R Z6391 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7131,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4778 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1786,Z1786⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6596,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3491,(R (R Z7503 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7524 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z952,(R (R Z4864 u72 72) u100 100),Z952,Z952⟩,⟨Z1827,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R Z6650 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3730,(R Z7679 u108 108),Z261⟩,⟨(R (R Z1128 u82 82) u88 88),Z5217,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5991 u68 68),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2834 127),(R Z6806 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z3998 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1387,(R (R Z5343 u38 38) u102 102),Z1387,Z1387⟩,⟨Z2214,(R Z6276 u108 108),Z2214,Z2214⟩,⟨Z3079,(R Z6970 u122 122),Z3079,Z3079⟩⟩,⟨⟨Z721,Z4506,Z721,Z721⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6463,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z7170,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3616,(R (R Z7548 u24 24) u88 88),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z995 u24 24),(R (R Z5079 u38 38) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1886,(R Z5781 u100 100),Z1886,Z1886⟩,⟨Z2688,(R (R Z6688 u108 108) u122 122),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R Z7722 u122 122),(R u15 Z320 15)⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨Z2108,(R Z6015 u68 68),Z2108,Z2108⟩,⟨(R Z2884 u24 24),(R Z6836 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,⟨Z1412,(R (R Z5382 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2253,(R (R Z6352 u24 24) u88 88),Z2253,Z2253⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z7035 u122 122),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4595 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R Z5566 u90 90),Z1644,Z1644⟩,⟨(R Z2504 u128 128),Z6535,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3365,Z7392,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7567,(R u65 Z129 65)⟩,⟨Z1053,(R Z5138 u100 100),Z1053,Z1053⟩,⟨Z1989,(R (R Z5808 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u113 Z2727 113),(R (R Z6730 u68 68) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R Z7759 u108 108),(R u1 Z415 1)⟩,⟨(R u18 Z1293 18),(R Z5273 u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2141,Z6071,Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R (R Z6869 u68 68) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4246,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,(R (R Z5421 u90 90) u100 100),Z1471,Z1471⟩,⟨Z2327,(R (R Z6374 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u126 Z3212 126),Z7096,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z762 15),Z4716,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1734 u38 38),(R (R Z5618 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2534 113),(R Z6568 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7481 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3694,(R Z7631 u122 122),(R u1 Z213 1)⟩,⟨Z1084,Z5176,Z1084,Z1084⟩,⟨Z2029,Z5914,Z2029,Z2029⟩,⟨(R (R Z2778 u38 38) u62 62),(R Z6776 u68 68),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩⟩,⟨⟨Z478,Z3860,(R (R Z7811 u108 108) u122 122),Z478⟩,⟨Z1341,Z5304,Z1341,Z1341⟩,⟨Z2167,Z6135,Z2167,Z2167⟩,⟨Z3018,(R (R Z6932 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z705,(R Z4410 u90 90),Z705,Z705⟩,⟨Z1501,(R Z5517 u90 90),Z1501,Z1501⟩,⟨(R Z2370 u38 38),(R (R Z6396 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3245 63),(R Z7140 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4787 u72 72),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1791,(R Z5715 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2573 113),Z6607,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7529 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z965,(R (R (R Z4871 u38 38) u72 72) u102 102),Z965,Z965⟩,⟨Z1831,(R Z5761 u100 100),Z1831,Z1831⟩,⟨Z2653,Z6660,Z2653,Z2653⟩⟩,⟨⟨Z290,Z3742,Z7691,Z290⟩,⟨(R Z1151 u24 24),(R Z5224 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5996 u68 68),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R Z6815 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4018 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,(R Z5353 u100 100),Z1392,Z1392⟩,⟨Z2235,(R (R Z6294 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3086,(R Z6991 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z727 15),Z4526,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5547 u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6482,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R Z7308 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3620,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5104 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1896 u38 38),(R (R Z5791 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6700 u122 122),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R Z7732 u122 122),(R u79 Z344 79)⟩,⟨Z1242,Z5255,Z1242,Z1242⟩,⟨Z2115,(R Z6022 u68 68),Z2115,Z2115⟩,⟨Z2891,(R Z6842 u68 68),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z622 15),Z4190,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1429,(R (R Z5386 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2263,(R (R Z6359 u24 24) u88 88),Z2263,Z2263⟩,⟨(R u63 Z3137 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4608 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5573 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2514 49),Z6543,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R (R Z7400 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z148,Z3663,(R Z7583 u108 108),Z148⟩,⟨Z1064,Z5145,Z1064,Z1064⟩,⟨Z2004,(R (R Z5814 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u113 Z2738 113),(R Z6735 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z429,Z3828,(R Z7765 u122 122),Z429⟩,⟨Z1298,(R (R Z5278 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2145,(R Z6083 u108 108),Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R (R (R Z6877 u68 68) u108 108) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z686,Z4270,Z686,Z686⟩,⟨Z1481,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1481,Z1481⟩,⟨Z2339,(R (R Z6380 u24 24) u88 88),Z2339,Z2339⟩,⟨(R (R u126 (R Z3225 u122 122) 126) u128 128),(R Z7102 u108 108),(R (R u126 (R Z3225 u122 122) 126) u128 128),(R (R u126 (R Z3225 u122 122) 126) u128 128)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4768 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1758,(R (R Z5654 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2542 49),(R Z6582 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R (R Z7491 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3703,(R Z7642 u122 122),(R u65 Z226 65)⟩,⟨(R u18 Z1094 18),Z5197,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2037,(R Z5959 u68 68),Z2037,Z2037⟩,⟨(R u126 Z2788 126),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z484,Z3864,(R Z7824 u108 108),Z484⟩,⟨Z1356,(R (R Z5318 u38 38) u102 102),Z1356,Z1356⟩,⟨(R (R Z2183 u108 108) u122 122),Z6148,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3045 127),(R Z6945 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z709,(R (R Z4434 u38 38) u102 102),Z709,Z709⟩,⟨Z1506,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1506,Z1506⟩,⟨Z2378,Z6410,Z2378,Z2378⟩,⟨(R u127 Z3255 127),(R Z7147 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z917,(R Z4794 u72 72),Z917,Z917⟩,⟨(R Z1813 u100 100),(R (R Z5720 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z6615,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32455 ok32455)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 1080966172666970156) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 14966636582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 8707773006888699510796) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268778631) (lf 12886237248) (lf 10268778631) (lf 10268778631)) (node (lf 90068884478223274941366282) (lf 1135009369000869946) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133604958691475) (lf 105015306682418) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121131113) (lf 11006705700) (lf 8121131113) (lf 8121131113))) (node (node (lf 720655664502898824) (lf 1080947480969183256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 122609103437898) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 13288128572) (lf 17249050865) (lf 17249050865))) (node (node (lf 101715094462601) (lf 116558702215196) (lf 101715094462601) (lf 101715094462601)) (node (lf 11658900734477227884572) (lf 76972794044428) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676933) (lf 801715505831755784) (lf 15906676933) (lf 15906676933)) (node (lf 3473719) (lf 945857082321141816) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 136347495530540) (lf 1351843) (lf 1351843)) (node (lf 51132458688581) (lf 891817740988891178) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722695761) (lf 8117333085738890510356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 7084252365015470014480) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 131954281152576) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 122607895478328) (lf 7852499029) (lf 7852499029)) (node (lf 16980599003) (lf 101166210285606) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 9298023787849274884120) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 738665112055087112) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 1062970465587028060) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 129755660517446) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 981877083783659560) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922744) (lf 122605479100436) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642343) (lf 8707773004689676255240) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 1062957271447371844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 837759150552727568) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 116559910174766) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 13557555274) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 7453286327881157722132) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017453136398098436) (lf 9298023783451228373008) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176664227982) (lf 981902372551442508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 945863680263340100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672121417788) (lf 11408998442) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526441) (lf 945830694914506760) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 8707493781512778776584) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 15838576744) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 7822284270745919422504) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 1062972117538930708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 666609716033650700) (lf 16846266603) (lf 16846266603)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 100066497314860) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 116560447045686) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513254010252525584) (lf 15839256684) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147479) (lf 8707854076080038838292) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 85772107743256) (lf 13892722831) (lf 13892722831)) (node (lf 12416606357) (lf 131955220676686) (lf 12416606357) (lf 12416606357)) (node (lf 189124053745748) (lf 1004423676470984774) (lf 189124053745748) (lf 189124053745748)) (node (lf 2056431) (lf 11946033202) (lf 2056431) (lf 2056431))) (node (node (lf 10268893319) (lf 8855274910680699322396) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109979) (lf 12818939916) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 93467615510536) (lf 1925283) (lf 1925283)) (node (lf 3260715) (lf 97863514849330) (lf 3260715) (lf 3260715))) (node (node (lf 1319067) (lf 119858042454056) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 891802892548751396) (lf 14430036103) (lf 14430036103)) (node (lf 68726792233005) (lf 120955675049996) (lf 68726792233005) (lf 68726792233005)) (lf 3293529)))) (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 927847081589604396) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 1004411579695415334) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 990868890815528972) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268778629) (lf 1080977167783411747) (lf 10268778629) (lf 10268778629)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929188018558074372242) (lf 122607492825138) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181909238) (lf 801730898994544676) (lf 17181909238) (lf 17181909238))) (node (node (lf 87970662154376) (lf 7084369463003828371480) (lf 87970662154376) (lf 87970662154376)) (node (lf 135801968418983) (lf 138554572243056) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 14966227024) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 14764703804) (lf 17248952513) (lf 17248952513))) (node (node (lf 6789122479188201341064) (lf 9150566931048665137180) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 122604942688268) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 801715508247674888) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 101162855039032) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1135023662652096556) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 12819251250) (lf 51132458688525) (lf 51132458688525)) (node (lf 140753663541484) (lf 101165002326036) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624270987) (lf 756683905188560912) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 9298239982621621616704) (lf 1433647) (lf 1433647)) (node (lf 7852433429) (lf 108858027065404) (lf 7852433429) (lf 7852433429)) (node (lf 16846250203) (lf 11140726822) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 12818907144) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135028616763703452) (lf 12818743400) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3260685) (lf 129755928952906) (lf 3260685) (lf 3260685))) (node (node (lf 14698111115) (lf 7084369471799921393704) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 891794096455729172) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 8707809033486695284744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260741) (lf 1062957271447568452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 107212584615960) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 119858445107246) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 1564752) (lf 131405532717255) (lf 131405532717255)) (node (lf 1126035163082014898) (lf 828743699323617300) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 702640716170477700) (lf 9150539902853831098384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 14630469708) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 107764958167108) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946156) (lf 115460130095146) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 117108525703317) (lf 954848888547016732) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 1004423672310235144) (lf 16711622825) (lf 16711622825)) (node (lf 106994141370981130044981282) (lf 666607515668217864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 97861904072754) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 927833887450169384) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543813) (lf 1004396186398179364) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 738667310071709708) (lf 16040943787) (lf 16040943787)) (lf 3293521))) (node (node (node (lf 13355835527) (lf 117658683621420) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 138550679928886) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227757764691) (lf 950367) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 8117315080136474017828) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 6715371531134182948888) (lf 13892706439) (lf 13892706439)) (node (lf 12349489300) (lf 117661971955796) (lf 12349489300) (lf 12349489300)) (node (lf 189124053729304) (lf 1062958370959122502) (lf 189124053729304) (lf 189124053729304)) (node (lf 2023647) (lf 129754318340146) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 7600923335263932383260) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 860288693293219852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8929278100447367282850) (lf 765686711228645384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8707854092572713254962) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 9150666016837537234984) (lf 1826977) (lf 1826977)) (node (lf 1622212) (lf 945860936114782244) (lf 1622212) (lf 1622212)) (node (lf 110016824881924623630434348) (lf 801717706465624076) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 1116998268757737516) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 91266445205542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 91269397528596) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342651529) (lf 16107462768) (lf 11342651529) (lf 11342651529)) (node (lf 33538124898341) (lf 12885524544) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820755) (lf 1004411580903374904) (lf 6241820755) (lf 6241820755)) (node (lf 140754200477880) (lf 990882084149493796) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422740499) (lf 9150404799263056248856) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 122608834625599) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 115455701016658) (lf 51133398229021) (lf 51133398229021)) (node (lf 3219847) (lf 111063828348996) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278472) (lf 9298239962830412316700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564855) (lf 1004393986301149204) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 990866690986704904) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 115454224498748) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 16107044908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 1564732) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181843694) (lf 111060607123476) (lf 17181843694) (lf 17181843694))) (node (node (lf 7453250302387237781643) (lf 837748699420786704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 13825065036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 122609640030268) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084829) (lf 11141021734) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182981046451145187346) (lf 131951596797976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953526455) (lf 1004403881100640264) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 76974940848136) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 852048) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 9150404808059149271080) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 122605479264276) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 1062924286098735112) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211591) (lf 8707854105766852788298) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 7822284278442500816950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998050958) (lf 14093639762) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 8117450179329202356244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771571798148) (lf 136349106503696) (lf 85771571798148) (lf 85771571798148)) (node (lf 16308953267) (lf 16912449612) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 122608700784708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754468831452) (lf 990885382684377130) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 10537312389) (lf 95667980976156) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 1062924286098661384) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1062947375842558002) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 1080956277062467624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854511682) (lf 1004400584444756004) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 765688909446594572) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227987))) (node (node (node (lf 1122313) (lf 136350381572140) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 7822284280641524072506) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 1004410480989077554) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 97867541135396) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 8855193843688383250456) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 122609103142986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 108863999754296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7896026202252887867526) (lf 9150449837458353291292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 1004411577950584844) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 101160438956088) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 100060658843692) (lf 1237135) (lf 1237135)) (node (lf 1622152) (lf 1004423674189283364) (lf 1622152) (lf 1622152)) (node (lf 139104396091621) (lf 8707691942095406694412) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 117653516156972) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 14966669354) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 7231889370199221420052) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 9150269686876188377104) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723179) (lf 113262583201856) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 105015709335608) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 1062939679261524004) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 864774696439644184) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 630578720997998600) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 115461539659858) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 129755526299716) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 837761893560320040) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 14966489108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 8117450172732132589576) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 1062970465587003452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 1026913085091496068) (lf 1135039055815114796) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59929625468997) (lf 13154115652) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 9932963860) (lf 7852679219) (lf 7852679219))) (node (node (lf 42334217707533) (lf 1134986279256424464) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 14227767372) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 891820484734795844) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329235005) (lf 891803991053746214) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657363) (lf 756690502258327580) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 1004411577682149384) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 7453115184498247565320) (lf 1827031) (lf 1827031)) (node (lf 3227925) (lf 14093811794) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280076) (lf 7822257249148155150376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1004423673115541524) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763)) (lf 3195211))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 9298023804341949300790) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523155985) (lf 14967079004) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087124272316500) (lf 891794097059708948) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 7084252369413516525592) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 116562057658446) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120885333) (lf 945864786217418822) (lf 8120885333) (lf 8120885333)) (node (lf 2105583) (lf 101167015591986) (lf 2105583) (lf 2105583))) (node (node (lf 7822122132367603810436) (lf 837755297698627612) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665754) (lf 1004384090159480844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 909824986633027634) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 9150539916047970631720) (lf 221207) (lf 221207)) (node (lf 14430101703) (lf 882810541331480612) (lf 14430101703) (lf 14430101703)) (node (lf 68726792478797) (lf 108861046964236) (lf 68726792478797) (lf 68726792478797)) (lf 3178841))) (node (node (node (lf 9740061028098951421958) (lf 11678277678) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 101166412513416) (lf 9298023806540972556346) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 909824987639660594) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 108862657576996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728584) (lf 837753097467297816) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 131955757547606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1062960575552520266) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 12348883000) (lf 8658034801) (lf 8658034801))) (node (node (lf 3825410069) (lf 1080949679992700956) (lf 3825410069) (lf 3825410069)) (node (lf 35738221912093) (lf 945832893937762316) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (node (lf 3309875) (lf 7453367412465659838520) (lf 3309875) (lf 3309875))) (node (node (lf 1826959) (lf 102259682132012) (lf 1826959) (lf 1826959)) (node (lf 58829174317131) (lf 1062972118612672548) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573168874) (lf 882782499758440460) (lf 138554573168874) (lf 138554573168874)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3260777) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 1116994970222805036) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 1004403883113906214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 76972793921548) (lf 7584211023) (lf 7584211023))) (node (node (lf 11342520455) (lf 981897979403911246) (lf 11342520455) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 116560715481146) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 1062954527366152242) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 129753378816036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 1116976278525018136) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 138553095848026) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 122609640030288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 13556596796) (lf 17249050817) (lf 17249050817))) (node (node (lf 88520954912905) (lf 9298113862040845713436) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 1062926485121916940) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 7748434226463977652232) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 990893079265935416) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 138546787221548) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1062972119015325738) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084153425) (lf 765693307493105684) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 136352327729216) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820693) (lf 107758515421244) (lf 6241820693) (lf 6241820693)) (node (lf 16980598971) (lf 11140562982) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 10201169944) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 1004392885984198664) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 1062972122370768988) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326217) (lf 13556645962) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 11274649640) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 882786897200971796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 909801899304763400) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178821) (lf 8117513256112264724548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 9150539919346505515054) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 13556768842) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 801722102901522452) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 9664299024) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 14362001484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960574849172) (lf 1004418178778546244) (lf 120960574849172) (lf 120960574849172)) (node (lf 139105067180253) (lf 107763548586026) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14295408787) (lf 9297915703657241051164) (lf 14295408787) (lf 14295408787)) (node (lf 12953526425) (lf 1004418174752014344) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 630578722407284744) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 950376) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 105564391079976) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115943859833552900) (lf 122605479559188) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 666609717644263436) (lf 15906726091) (lf 15906726091)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 102265520603180) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 9150539923744552026166) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716465226540220432) (lf 15838576735) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 1062930883168501780) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 9150287705672744402968) (lf 11745222795) (lf 11745222795)) (node (lf 12013838485) (lf 136353267253326) (lf 12013838485) (lf 12013838485)) (node (lf 189121772027928) (lf 108864469794886) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056415) (lf 115460666966066) (lf 2056415) (lf 2056415))) (node (node (lf 12282175639) (lf 9150422815860589019164) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 9396019212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 7231889363602151653384) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 97864320155698) (lf 3326251) (lf 3326251))) (node (node (lf 1319063) (lf 131952670539816) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1004411579561197604) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 9396092940) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342681)))) (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 954868679756480556) (lf 10805813401) (lf 10805813401)) (node (lf 129206509461643) (lf 1004413778718703654) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 1062926485121990668) (lf 16175194343) (lf 16175194343))) (node (node (lf 11342520453) (lf 14228414548) (lf 11342520453) (lf 11342520453)) (node (lf 1053937981793255562) (lf 138550948364346) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206032956583854226) (lf 105015708975160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477880) (lf 8117369123332002562084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 819738700165857304) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 138555109113976) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294605) (lf 990907373118521426) (lf 51133398294605) (lf 51133398294605)) (node (lf 1157563659344281792) (lf 852028) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 720660063086346376) (lf 131951865233436) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516143) (lf 860277698713649172) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 828737102253850632) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 1062950674377801784) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 14362001452) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928551710733) (lf 14966734898) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541484) (lf 9932603412) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 756683907336044560) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 9298276011418640646208) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 122608834625596) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 120957419880486) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279021593) (lf 14966390792) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944732) (lf 129755190820972) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293453) (lf 13556940874) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 819747496258879528) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 1004411578487455764) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 945830696323792904) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293509) (lf 107759925002308) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 136351119769646) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 778320) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 1062930883168141332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79174300680324) (lf 117657408552976) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 1117012562409111628) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 107759119622212) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946140) (lf 11409358890) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10268876933) (lf 10469343260) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 105012488110088) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 7231790284410349322248) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 945853783786094642) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 954855485617045544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 12819136548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 738667311682322444) (lf 16846250187) (lf 16846250187)) (lf 3342673))) (node (node (node (lf 11208417415) (lf 119857706909740) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 9150666024534118629430) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026216531) (lf 1826932) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 93469494558756) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 7084306412609045069848) (lf 13892968591) (lf 13892968591)) (node (lf 101167016476820) (lf 119860995244116) (lf 101167016476820) (lf 101167016476820)) (node (lf 1794139) (lf 1062972120894373958) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 11946328114) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 7822284264148849655836) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 76972189777932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 97865662087176) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 990889782341763122) (lf 3408175) (lf 3408175))) (node (node (lf 1269911) (lf 11677319212) (lf 1269911) (lf 1269911)) (node (lf 13289160840) (lf 945846088077295652) (lf 13289160840) (lf 13289160840)) (node (lf 110016824868412175078228012) (lf 7231952416195958210572) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 12953329817) (lf 1135012667535654956) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576127045770) (lf 1062972118746890278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 747678908983590932) (lf 16040943791) (lf 16040943791))) (node (node (lf 6198790635083801870468) (lf 16644333688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 1080969471202000960) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933445) (lf 105015709139000) (lf 5704933445) (lf 5704933445)) (node (lf 17181909176) (lf 90166933291044) (lf 17181909176) (lf 17181909176))) (node (node (lf 5570453523) (lf 9297978751853001097240) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 108864469721158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1062964973599031378) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 13153992772) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635262088) (lf 9298275991627431346204) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564847) (lf 765693306889125908) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1062924286098374664) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 6979977276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 16643981356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59929625501773) (lf 778300) (lf 59929625501773) (lf 59929625501773)) (node (lf 17181843692) (lf 9932767252) (lf 17181843692) (lf 17181843692))) (node (node (lf 1155085) (lf 79169937834000) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 1080977167783411788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510330785989) (lf 122610311200828) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926889558109) (lf 828753594928267302) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10182981044251920580612) (lf 136349643374616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 105012487749640) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 6567671468958578475016) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 15838576720) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 9297978760649094119464) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 945837291984273428) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 74774576168968) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260743) (lf 7785480272) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 837759151358033948) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 105565330604086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 14966997074) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187077582389332) (lf 882786897804951572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 1117024657037197388) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 909835982755938374) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138689183988937637950) (lf 7453367404769078444074) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 117108525670533) (lf 7084369465202851627036) (lf 117108525670533) (lf 117108525670533)) (node (lf 67624059232307) (lf 105012488208392) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 666607519426314248) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 882803388868755506) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489035404) (lf 1116985074618302504) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664488512300269574) (lf 1004403882979688484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 101164465455116) (lf 1941613) (lf 1941613)) (lf 3277139))) (node (node (node (lf 9739988966106397196292) (lf 136352529055788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716168319113) (lf 105565599039546) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438002440724053245970) (lf 891817741525762098) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 101166076067876) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 9150341748868272947224) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 138552693194836) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004418179181199434) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 111063023042616) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 909804096918732812) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 9127460872) (lf 7047258149) (lf 7047258149)) (node (lf 3195187) (lf 101162049568824) (lf 3195187) (lf 3195187))) (node (node (lf 1564823) (lf 12214255660) (lf 1564823) (lf 1564823)) (node (lf 1605768) (lf 105014367158308) (lf 1605768) (lf 1605768)) (node (lf 1135039063399416036) (lf 76972793757708) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 119852807847980) (lf 319523) (lf 319523)) (node (lf 51132727140427) (lf 860285396771553322) (lf 51132727140427) (lf 51132727140427)) (node (lf 8855513644349823500462) (lf 7453250299084138692628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 6198808649475800924176) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 9150539929242110165056) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 101162049855544) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 666607518017028104) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788973043788) (lf 122609640308818) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3350935) (lf 13154287684) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 864783491727196200) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 860285395295158292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 7785480252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1135043453861691436) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 14966882372) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332403) (lf 129752305074196) (lf 8255332403) (lf 8255332403))) (node (node (lf 42334217805837) (lf 7084387473004291375120) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1080980466318344268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120960574963908) (lf 1004411581708681284) (lf 120960574963908) (lf 120960574963908)) (node (lf 68726792364093) (lf 990883184466690086) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876947) (lf 6862945485923151052828) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 909832137216704520) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 630578719991365640) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 14764802140) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 102265856147496) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565911115702338) (lf 81370840555540) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8255266859) (lf 6567707499954620760076) (lf 8255266859) (lf 8255266859)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 1116982328255512604) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 12214435894) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 1564776) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 8117477200926966628372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 702645109854011416) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 117661569302606) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 945864779774967878) (lf 5839167513) (lf 5839167513)) (node (lf 2105567) (lf 11945869362) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 7600896313666168111132) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 738667311078342668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 6567788562548890320904) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 909824989048946738) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 9298113868637915480104) (lf 221199) (lf 221199)) (node (lf 15503843527) (lf 882795693293994020) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930637) (lf 111060070252556) (lf 68727060930637) (lf 68727060930637)) (lf 3211609))) (node (node (node (lf 9740061028098951421956) (lf 12215148598) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101166412497032) (lf 954865381221695546) (lf 101166412497032) (lf 101166412497032)) (node (lf 118211795902611) (lf 945860937054306354) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 111061680865316) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 864774695634173976) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 136353804124246) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1062960569982378058) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 129754720993336) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825410057) (lf 1116978477548535836) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311917) (lf 1004418175020449804) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 9127755784) (lf 7852564549) (lf 7852564549)) (node (lf 3326259) (lf 882806687403638840) (lf 3326259) (lf 3326259))) (node (node (lf 8191210140627507527822) (lf 927843783054671916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979623499) (lf 105014367256612) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371817700) (lf 8707745985290935238668) (lf 138554371817700) (lf 138554371817700)) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 1135009369000722476) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 882796792805621798) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 1062926485121794060) (lf 7584210991) (lf 7584210991))) (node (node (lf 92918464454789) (lf 13825761358) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082649227) (lf 9298113878533520130106) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 1062972119552196658) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131065) (lf 11006804004) (lf 8121131065) (lf 8121131065))) (node (node (lf 87970662170764) (lf 1134990677302935576) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669463) (lf 9298276025712291807322) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 122610311200848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 655420) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094446217) (lf 117658213859356) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 1062972117002059788) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 801715507442368520) (lf 15369543845) (lf 15369543845)) (node (lf 3326265) (lf 101162049732664) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 13825065004) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 105014769909802) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 8707628896098669903892) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 9150287701274697891856) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 138551351017536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7852433477) (lf 122608700391484) (lf 7852433477) (lf 7852433477)) (node (lf 16846315739) (lf 107763280150566) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 1080947480969445400) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 1004393985495842824) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944788) (lf 122610311397468) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195149) (lf 120959835799626) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1116985074618040360) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 1004410478975811604) (lf 140750441922720) (lf 140750441922720)) (node (lf 66527500754985) (lf 1062924286098538504) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195205) (lf 945863681672626244) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 734172511369134104) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 9298113871936450363438) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 14966931530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 801722104512135188) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 113259361976336) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 1080981565829988428) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 990899676537126980) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 111062083518506) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321931657349) (lf 85767007600668) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711688377) (lf 990896930509520904) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 81372987424776) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 15838642284) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 9150449844055423057960) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369674949) (lf 1004393987374891044) (lf 15369674949) (lf 15369674949)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 105564055535660) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 119858981978166) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271052884082704) (lf 15839518828) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7986667575) (lf 91270471270436) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 9297861658262689251352) (lf 13892706443) (lf 13892706443)) (node (lf 12416491669) (lf 138552290541646) (lf 12416491669) (lf 12416491669)) (node (lf 1549304248285167640) (lf 108858631249990) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056383) (lf 120958225186866) (lf 2056383) (lf 2056383))) (node (node (lf 14429659287) (lf 9297996768450533867548) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078634) (lf 14966423564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 8117333079141820743688) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 8707809056576439468082) (lf 3375405) (lf 3375405))) (node (node (lf 1319055) (lf 136350717116456) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 909817291058266148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 129751768203276) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 12885426220) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 1004418176765280294) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 76973599424524) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268844169) (lf 14362632278) (lf 10268844169) (lf 10268844169)) (node (lf 1053944578863022218) (lf 9298239979323086733370) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 882806688410271800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477880) (lf 828752495416639524) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 122604673818632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 1004423677276291154) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 15838576700) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 136349911810076) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581247) (lf 738671709124853780) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 882780298319200264) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 1062950674914705464) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662114) (lf 1080981565829988396) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51132727140421) (lf 12819300408) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175186156) (lf 107762072190996) (lf 16175186156) (lf 16175186156))) (node (node (lf 13624369291) (lf 7822176171160722800656) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 954876376337989708) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 122609103093820) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 11140923430) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 9150539907251877609496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308769138242404376) (lf 860285394489851912) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 138553297895580) (lf 129757338304620) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326221) (lf 14093533264) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 7822239234749645635624) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 909808494965243924) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 990866691792273416) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342661) (lf 111057654382666) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 756694358065217564) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 138550143057966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998051014) (lf 1826896) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159701) (lf 7453367392674450538516) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 85771571798154) (lf 119856431841296) (lf 85771571798154) (lf 85771571798154)) (node (lf 12550856883) (lf 16107044940) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 1062972120760156228) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606910172) (lf 129753781469226) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 117108257235077) (lf 1080949679992438812) (lf 117108257235077) (lf 117108257235077)) (node (lf 9150449853405433495704) (lf 74773770788872) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925349) (lf 7748299118475156291592) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 990889780730888242) (lf 3522847) (lf 3522847))) (node (node (lf 990879889489084564) (lf 963862685006004264) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 14966620196) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 1335340) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 864793388137316410) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033618214931) (lf 1004403883919212594) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 8117333094534983532580) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 756688305382555672) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11946721428) (lf 9150566961834990714964) (lf 11946721428) (lf 11946721428)) (node (lf 51133398278219) (lf 108864469893190) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 12348522552) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 105563585773596) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 882782499154460684) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 101164197019656) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 1062947375842918450) (lf 3440943) (lf 3440943))) (node (node (lf 1269903) (lf 1116988373152940076) (lf 1269903) (lf 1269903)) (node (lf 13289160840) (lf 1004418176631062564) (lf 13289160840) (lf 13289160840)) (node (lf 110016824881924623227781164) (lf 7453313345080875483148) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 113254932774956) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173196812426) (lf 122606687518758) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 93468420816916) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 1116998268757835840) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852433491) (lf 945860937456959544) (lf 7852433491) (lf 7852433491)) (node (lf 2056315) (lf 990882084955062308) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 7084387477402337886232) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 129755190755423) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 1062964968028889170) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293443) (lf 120959433146436) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 783718697226567720) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 1004396185324437524) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7453367386077380771848) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 7785283644) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 11342749829) (lf 16912449580) (lf 11342749829) (lf 11342749829)) (node (lf 51132727140365) (lf 1826876) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990771) (lf 115458653700116) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 9664036880) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 963886874261880908) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 129757338239036) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366109) (lf 91264834306086) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981046450943836164) (lf 9150666008041444212760) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639129) (lf 1004410478170505224) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 630578718649188360) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 950352) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569869) (lf 7084387486198430908456) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 1004418175557320724) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1062924286635638792) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 990907374527807570) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8855301946572114755638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 14765514844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 8707745989688981749780) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 702645107706527768) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 1135039055815114828) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 1004413780866187334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105595) (lf 8707854088174666743850) (lf 2105595) (lf 2105595))) (node (node (lf 14295474325) (lf 9150404801462079504412) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 122604674252808) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 8707746006181656166450) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 113260972589096) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 90166329311268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 9395732492) (lf 68727060930667) (lf 68727060930667)) (lf 3293523))) (node (node (node (lf 9740061023700435124228) (lf 138549404860460) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101166412513444) (lf 8855301948771138011194) (lf 101166412513444) (lf 101166412513444)) (node (lf 102158438020455122562727954) (lf 891810589130145842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 11006345252) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 9297915701458217795608) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 119861129461846) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1004423676739420234) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 12348686392) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 981870486714155036) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 122604942393356) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 120955406614536) (lf 7852630117) (lf 7852630117)) (node (lf 3227955) (lf 1062950674377441336) (lf 3227955) (lf 3227955))) (node (node (lf 1826967) (lf 1116992771199516716) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 1062954526426628132) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 7453367388276404027404) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 622636) (lf 352291) (lf 352291)) (node (lf 59928820162635) (lf 860288695306485802) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 765693305882492948) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 702640709660016656) (lf 5033517067) (lf 5033517067)) (node (lf 33538124849165) (lf 9298113881832055013440) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158293) (lf 1062954527768805432) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 765703200144965670) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 8855301930079440338968) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1004384089891045384) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 120953259155548) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 13288210502) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 92364077367336) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 1004400583371014164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 882780301540491272) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 909834882237677636) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 11677564974) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 13289119814) (lf 59928551661581) (lf 59928551661581)) (node (lf 7718199347) (lf 9933062164) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017446539126980612) (lf 105562780467216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 1117009263874179148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960574963860) (lf 909834883244310596) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672658419772) (lf 97867943788586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 117108257235091) (lf 7084306414808068325404) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297257) (lf 1004413776705437704) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 8117197971152999383048) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 129757136912476) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230805) (lf 9297996775047603634216) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953868503918561476612) (lf 1062954525352886292) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181262891) (lf 7231790286609372577804) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 92369915838504) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 1116992771199696950) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418129) (lf 852063) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936103172250566740) (lf 909808495569223700) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956871) (lf 7600761203478323494936) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 9150548944137946316878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885273) (lf 1004418178912763974) (lf 8120885273) (lf 8120885273)) (node (lf 2105535) (lf 107764085456946) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 7822257242551085383708) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 1004393985764278284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 8117315064743311228936) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 945853783786258482) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 117659019165736) (lf 188431) (lf 188431)) (node (lf 13893165191) (lf 1004410480049553444) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930605) (lf 9395896332) (lf 68727060930605) (lf 68727060930605)) (lf 3227993))) (node (node (node (lf 92918464454791) (lf 864793393975787578) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 1080966172667117626) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 1004418177570586674) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393833) (lf 11006509092) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417976457) (lf 83567984345112) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 138552827412566) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1062972121162809418) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969217) (lf 12348981304) (lf 8657969217) (lf 8657969217))) (node (node (lf 84626873552489231146975240) (lf 1134992876326453276) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 990868890211549196) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 801715504489578504) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 909828285167910968) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 954865381221548076) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 122606553301028) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168868) (lf 891789699013197836) (lf 138554573168868) (lf 138554573168868)) (lf 3178857))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 4362346521) (lf 105558217064492) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 1004410480183771174) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 945832894541742092) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731907717) (lf 13826023502) (lf 9731907717) (lf 9731907717)) (node (lf 837765199679471754) (lf 117660227125306) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043744303020015894674) (lf 105015306780722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 7453286336677250744356) (lf 8121032761) (lf 8121032761))) (node (node (lf 87970662170760) (lf 95667712540696) (lf 87970662170760) (lf 87970662170760)) (node (lf 100617327796375) (lf 136355548954736) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 129757338239056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 14093533244) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349897) (lf 119857237147676) (lf 101715631349897) (lf 101715631349897)) (node (lf 516155) (lf 105012756643852) (lf 516155) (lf 516155)) (node (lf 129757741613220) (lf 8707664918298619166728) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391803) (lf 1062950674377605176) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3342709) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 14227767340) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 122606955954218) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242064) (lf 97866467393556) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476787339) (lf 9297861653864642740240) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 9150666030031676768320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5704818709) (lf 108864469516348) (lf 5704818709) (lf 5704818709)) (node (lf 16846315707) (lf 111061815083046) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 1116976278525280280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 860280996443275272) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666338460) (lf 129749620686943) (lf 121510666338460) (lf 121510666338460)) (node (lf 3244301) (lf 13556842570) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 1134999473395957800) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 891817739512496148) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 74774575972360) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 990899677946413124) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 89620398571544) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 117659421818926) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 655423) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 8707664924895688933396) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 116557896908816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357227327522) (lf 1117010363385823308) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5839151175) (lf 1004423676336767044) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609606910172) (lf 11409162282) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537345173) (lf 927827290380140572) (lf 10537345173) (lf 10537345173)) (node (lf 12416524441) (lf 990866691188293640) (lf 12416524441) (lf 12416524441)) (node (lf 942187) (lf 6567707497755597504520) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 882803388063383602) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 9298023796645367906344) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 860280998322323492) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819)) (lf 3260753))) (node (node (node (lf 11208351879) (lf 10939367468) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 136351656640566) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1564788) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 747687702123823140) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 756688303235072024) (lf 11745222791) (lf 11745222791)) (node (lf 12349489316) (lf 9298276019115222040654) (lf 12349489316) (lf 12349489316)) (node (lf 189124053745688) (lf 1062958376529264710) (lf 189124053745688) (lf 189124053745688)) (node (lf 2023663) (lf 11946229810) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 864776895462899740) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 801717705861644300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1597603) (lf 8707628889501600137224) (lf 1597603) (lf 1597603)) (node (lf 3457325) (lf 990889781536456754) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 138549740404776) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1004413778584485924) (lf 13356277897) (lf 13356277897)) (node (lf 110016382146554406048989228) (lf 9396191244) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 1080969471201902636) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212802) (lf 1004423674323501094) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 90169885884436) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342585993) (lf 14631067738) (lf 11342585993) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 9298276008120105762874) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 1004410481391730744) (lf 1744981) (lf 1744981)) (node (lf 16712122552) (lf 90165322678308) (lf 16712122552) (lf 16712122552))) (node (node (lf 5570207763) (lf 8855256894083166552088) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 105014367084580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 115461539561554) (lf 68725718605901) (lf 68725718605901)) (node (lf 3187075) (lf 950332) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 138548935098396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564859) (lf 1004392886789505044) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 945830694041911304) (lf 7047274567) (lf 7047274567)) (node (lf 3178813) (lf 108857020432444) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 14630469676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162629) (lf 14966784056) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753663541484) (lf 108861583835156) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624500363) (lf 92368640737296) (lf 13624500363) (lf 13624500363)) (node (lf 11142112669538808283150) (lf 981897974504865868) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045589) (lf 115455096930364) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 129753513033766) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 117657945423896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511308765289750265880) (lf 1004400582565707784) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 14764703824) (lf 3375377) (lf 3375377))) (node (node (lf 33537050976269) (lf 100066832859176) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 8707854069482969071624) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162439) (lf 1062960569982255178) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 89620667007004) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 864791189114060854) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999912930287337614) (lf 14094426194) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867109) (lf 7748515297854340235284) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85771370446980) (lf 131951059927056) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282388627) (lf 16643981388) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 107764958265412) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105000063196) (lf 11409457194) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14295441557) (lf 1116978477548273692) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 1062954524547579912) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 8117233999950018412552) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 97863514685490) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489084556) (lf 11274911784) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834057990151) (lf 860285396368900132) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 93467883945996) (lf 15772246187) (lf 15772246187)) (lf 3195219))) (node (node (node (lf 13356032135) (lf 131952334995500) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 7600923351756606799930) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222141603906) (lf 882803389875388466) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 765702103586127908) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (node (lf 12349374612) (lf 131955623329876) (lf 12349374612) (lf 12349374612)) (node (lf 50033349713947) (lf 122608835002438) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958079) (lf 107764488110136) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 8855301932278463594524) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 891789698409218060) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 9127297032) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 909828284765143096) (lf 3457327) (lf 3457327))) (node (node (lf 1826971) (lf 864791188308672556) (lf 1826971) (lf 1826971)) (node (lf 13289160840) (lf 990882084351082532) (lf 13289160840) (lf 13289160840)) (node (lf 139104396091627) (lf 828739302619283468) (lf 139104396091627) (lf 139104396091627)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 864779649611399312) (lf 116553870311468) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8634058124478159274122) (lf 12819185706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 6567806583544469602324) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 83572547584016) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 1135012667535753280) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704933397) (lf 1004418177973239864) (lf 5704933397) (lf 5704933397)) (node (lf 8389615707) (lf 8707854084876131860516) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 9297996766251510611992) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 860264503768612872) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 1062972121699680338) (lf 51132995575837) (lf 51132995575837)) (node (lf 3318163) (lf 13154189380) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 819747494782402600) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 12819005460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 7748515291257270468616) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 115456506216508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15369314469) (lf 1117024657037197356) (lf 15369314469) (lf 15369314469)) (node (lf 59928820162573) (lf 13154902084) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 120956211920916) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 1116971880478507024) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 981901273039798348) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 14966227004) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329366077) (lf 91266444918822) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182981046451145187332) (lf 9298239960631389061144) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622839) (lf 891817738707189768) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 7231754255613330292744) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 129756465823826) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 837761894768394280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 990873288258060308) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 6272559594774731063308) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 129750157590632) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 9150449851752004452406) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 14764728412) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724936103172250681428) (lf 882786898610257940) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301739535) (lf 6715317487938654404632) (lf 5301739535) (lf 5301739535)) (node (lf 16308920467) (lf 1135043453861691468) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 122608834707526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 1062942977796407338) (lf 2105591) (lf 2105591))) (node (node (lf 14295408773) (lf 7084387479601361141788) (lf 14295408773) (lf 14295408773)) (node (lf 67623924949035) (lf 666609717040283660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 8117306057544056471560) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 891810588123512882) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 116559507521576) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 122606552842276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722712141) (lf 107761535320076) (lf 62129722712141) (lf 62129722712141)) (lf 3342675))) (node (node (node (lf 9740061028098481635332) (lf 138546787147820) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919873962120) (lf 9150449853951027707962) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410953392339) (lf 1004411580500721714) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 107763145932836) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728588) (lf 819738698689380376) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 9150566962934502342742) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 111057654505546) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 115461069619256) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677893641) (lf 10469605404) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860061) (lf 945860934504169484) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 9127657480) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 101162854875192) (lf 3277107) (lf 3277107))) (node (node (lf 1564815) (lf 864793387331960876) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 1062939679261450276) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957302051044) (lf 882782498147827724) (lf 131957302051044) (lf 131957302051044)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 131948912148524) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 122606955495466) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946281) (lf 7748398204264028389396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 6862891436130552741904) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 117660629778496) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820741) (lf 105015709433912) (lf 6241820741) (lf 6241820741)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 9150449835259330035736) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 860277697908342792) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 1062970471157170268) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260681) (lf 13288407110) (lf 3260681) (lf 3260681))) (node (node (lf 12550643867) (lf 927833887449907240) (lf 12550643867) (lf 12550643867)) (node (lf 106115624272032) (lf 1004403881905946644) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 891787500795248648) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 8707773037675025088580) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 89619861700624) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 113261375242286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 14966898758) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 7231925398996240449556) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017453136196747268) (lf 9150449830861283524624) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176664260750) (lf 1135023662652096588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112082825364) (lf 1004413780731969604) (lf 117112082825364) (lf 117112082825364)) (node (lf 114852675792889672658288700) (lf 101166478721066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312403) (lf 756690504405811228) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297241) (lf 945860934235734024) (lf 136901614297241) (lf 136901614297241)) (node (lf 876645) (lf 630578721601978376) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 14764900444) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230797) (lf 864783492532666408) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940561512599404548) (lf 1062930883168428052) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 7453151215494289850380) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 113261912113206) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513271052884099148) (lf 1826920) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2023543) (lf 8707773011286746021908) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 8043483061248158040088) (lf 11745239183) (lf 11745239183)) (node (lf 12416606373) (lf 119860592590926) (lf 12416606373) (lf 12416606373)) (node (lf 8120868889) (lf 990900776048754758) (lf 8120868889) (lf 8120868889)) (node (lf 2056439) (lf 111062620389426) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 102265050841116) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 765688908842614796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 747672312719130632) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 990889780731052082) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 8855401018067335692328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 891817740586237988) (lf 15503909063) (lf 15503909063)) (node (lf 62129722466349) (lf 115458116829196) (lf 62129722466349) (lf 62129722466349)) (lf 3277145))) (node (node (node (lf 9731907719) (lf 12483584058) (lf 9731907719) (lf 9731907719)) (node (lf 32438747504683) (lf 1116994970222952506) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410819158163) (lf 1004423675128807474) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926621122665) (lf 120957285662756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720655664502898824) (lf 10200907800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 131956025983066) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 111063493148746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 13153894460) (lf 17249050873) (lf 17249050873))) (node (node (lf 84122774184073) (lf 113260167282716) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570745373) (lf 105012756545548) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 7231925392399170682888) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8707773031077955321912) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 12482723884) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385855918146) (lf 12819152934) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 909804095912099852) (lf 1957999) (lf 1957999)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p28589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ea873c03d0781439609a90e3a0ce0f02870c165215e062a3bfc82b0efd437e7f582c8a1bb435432c50db8422041a86cc65921af0f0486ac7ab1049434e086891ea1a3083c1d250cf84260e92866c73d1049432e2c083caa19317bc2f88568a18f018c03783eea18b01bc2ce83e4a187089c351869d05b9430607380e300510f061d483c0a17f38dc78481af1bc142f624a84a9094a393a85dc6a10a421b2a244c3b7091142e61c980df0e2d364611080452142152c0684749836e1e843a44d4f8422062269ac6a306c926a626f84d9125d242630586090ad123ae1c88163061923a648489a911d60c7447449a986520c8c4d4490986560c8419389089a5f34d46a781b3036a34ba6a7cd4f035e34f269acd491a6a06c46c850b780c642d60218092a0cb1614832491f875200f4099906707811226323848891e7247c47950b3940625c44b1836d129d42c629c867307be1352857c5390736428433984d4a13b3c6c71e849b1e711226092848894af0ed42e7856894074274508836f140500862ac802104a50d9e1c78366938b07840f581889363011403180928ec71e4c3b1491f923e0c9418d89b0923f271418f8a569223014c1e548f3922223cc18c891ea15b046c24550aba13e4282854c04302b2429e00f8092a14b2fc42488beca1470b740148285034e0da2850c06304a5427e2cd85970de10b2610f82c8a13b0dcc1bc8a76a1370a8c6e35099876e046c2444a7f8d460d9a4bdca9512f60dbc53f502f8e0240ba1d1c7030745425e1db8488a12b160c06850938b1e01642d7807721232014390c7ef0e410da61c78368a11f0e3c3518368a11b173c057828c85830e4c160508b871a083c1cf50899b9e375414c8de4a10f15c42d75085857a420e30b86130ad1139626384e4877b0ea41de5081843a025c141475d85361d7283fc571078141f6110826d0622095283dce2902ee35b283cc6df0daa1a4283bc16509a541d601c906ea0e707840f5818aa0e3087404e8282a0df15dc1e1475d887a15dc2dc83a9043a025c01c82830eba0f0a3d5c7ef0f5541b6087803b093a3fe4835cff302651cf63f7873ca0d30cac32c50678f5a1cfe3c9873ea0cb014c068439b8b3a0e6a831c60507160354159506181be041282fc7030749417637b8398a0b708541d25059875210bc2bb83bea04315d40189020a0af15d435b85eaa0ab3f843a75053876614ec29c83e4a0a305dc254813285030274140504f8c7212a4086865b1fd60b2a3b8c82d0ee1042608485dd0bbe2b42084ca1d0bb628d2081c10903ca040a0c9c0e10201063e0c781e303254136092848ca0971c743d2504980660efa823c3b300d203ac1f2504585f60e6a821c04b01a141060528410a07f06840ce8410a07b14e42fe8029033607ea3b4c8370ed140ee0f381f7020140e634f869d0ad13ebe10a823981be041a068c22104710336066801501a1094611182509f430294209439b84460e6a7cecf3308463c8a702ce051f4240e47ce4e059f5e10942118e049f5f3ebc21e8dfe874f0e341d350398856108c6fb44518a7603ac2285037814a105281ac6a508fa140a819c215020d40c60248679005140be30486f083a7037c10a80fe83a307440f081d2a02b152480a85eaa05b12c40868134846315cc118502b8b2601741eb502984b6409e117902580ea408e3a8871d905e1c72810c219053e08ca80fc2190e9e08c2349c46709751a3e34986d70d1d407610c8230a03709a411750198d6a10fc2f55017805a10dc07980bca02b202441687f2a013086401b9008a027086414882328e7716e414d85e68e271ea4389873b026940461df85eb201f1e9c406c8291019403607e80c6a00b1adc32d475da00a1d72805c7131046196a804c2a10465401e33b816f06211ede3db9005905a1e8a801c7b7105a1d3a800c18302fe07ea7ffc57b007a12c41e14ffd8ac6153c1e54ffb893a043c09a4ff98afa08ca7fbc67702de134a7fac1351fe71d547f8c8150e7518be306862e9fdf17142b4802705191c5e30782c08c671a8428145ed8146031a2f4c3b50e2d14fe2f6853f0bd118b631686d90c651c5e2e780af08251c462b7871d0e421c4438b881f100a19642a285ae9fdb05ec34288989fcb1aac1b24007800e00147f24679822e04540fd44cd899a19e27f5c771105a2072228c61908a13fa61c982be9cdb14ec30c84548da30a6473646cf8d9e1b543684fe780da00a27f2c63905913f8e29d84509fa73f4c3ae47af905a1eda387c70f0f5d3f6600380051fb13f86416875c8f0b1ec43dc471b8e361e12769c5b90b6e3b4a3e9c7130fa53f7e2c783d49fbb16bc3ffc7110ffd3f6e2d785450ca53f661a8863905951dde38987768f631c443d84fd78d02379a7eac6810b5d3f4e416880885770e4c15d4df99bf2372a3adc82d0eb51d7e3ba88290ebd3f462c885ae9bf316146fc473190321cc22fec16902da00a22fcc5fd0a9a17e27e7c16b02ce00a20b0c16102be00a21d2c38d07490e6e0378252810b0e141cd407d80fa02140144fcd9b9e0a847664fcb9b8e3a0c14d8e6a839f078c0f581ce9f9307940f681ce845f08641174fc78d0e05ec4934fc59e1a18847854fc39dd218847734f759ee618847ba4fc18dba1b6c7dfc06700d607ea7dec04d07953eee15182991b9d3ee614c829f1cd5) (ReplayFast.packedGroup 6 0x3e607c8731036d1e2e36b86d922d11d1e3a3878aa2e715c41df517180ae164438a516f809217b28b6c1ed0a0945ae3ff87f4a2d3090416081f10625459e23b8ff6a13b03ac84e51658e5a1eb28b1c7ff0f49458602690caa27f0e3c89f515f80864214014515da10a024a8adc1ed020d45661ee844ea2af0e6c1f84f9d823a00a2222cf9d1e2503de07b844483730f742294085810a06e43a3879ca2ab449c1e051539e660a7c73e424b84960b64014505b8e12416a8a8c0c52079453e0cd819d005145360d181faa297059426a505f842a417a3dfc7e50f7d205e40b8626a293067c84751478e5a204a8a2cde11bae10846ed514384fe3b028a0c66f0de1181e1fb8607088944fe35383670c831904378420f841e1c241d2513d8b5e44ee3ff8750a27300e405f5137a26e10ec2148f10a26f3c542128f248e5f082c0c840f78e5e03da89ac6e106d144ce0ca869906b544c62e28288a25f1c2431846c1810a1b04411c8230f2d44b60a28139005144ae23b9076a2530aec16086130519449e3ac87ac89e71a6c1fb84f2a24b3f3c1895123811e040a890c6ad0a0d447e283850508ee14b288ec21101fd446e0b18310a233012406442db8d4e0b6a88bc0dd020d0b6e0d182db06d544560708106a22707940f8818aa223058c189510f80c60942886c1a10a09442e0f68100a21306ac3568504a20f0f64227510587b2114c37384d4a2071bf404247338e661e72880c0df1fd10a9e04282a70ece1e6a87fc0df217943f60b1818ca1f7029406750f9885e375a40dc6a10a091e4e3c9881a8f7b1294777472f8f7a1cba85ec60f1fd1427630c8fe8888f1ef42234745a17a4272398c7310e8943863e987a8a15f1a5c27850ab83e20642851c2631d011d2e3d5874a8ec71d8c3a6475d9df63afc777875d1ba5426e10783a6a10b017c03081fa8e2b1c543a547f983be1fe283fc60d08a541f600e8092a0eb15ec86c506f902a1522836c3d909a941763068630a0a339dc827c57b1d09412601e90d8a05f183c15e502d844e428a80fc57b203d40a683e8250a0230ea48084fdb8ade3f6a15fc223057d406611190e0a0270e4c8424ff9844642aa7f7c21f209d3f7e018902891e7088c85748e9805e414241ec2251fdd20ee2ba9018907310f483a4837806641fa41ac69f205d0f2e1da83ca90670a7c84d483191d223ca1c2c38520b920be10c906c905b0ea4837482987524122140c5bd050120661d58fde8fe300ec7fc47ef8afa404a118c21904611e8601e902c8f3f1bfc365422b843208aa1cec38507390ace1c582b28507087414143d187560f421ebc3ab07ad0be61c482f8847f086c11f42af87160aba201c3ad08050ac61c582b0845b08641164233843208ca165c21f05950b1e10f82c687330e141cc4397870a0e5a1dfc3a9077d0eee1d483ba87870ea41e14473875e11ca1e9c3ab07a50f561d583d488df0ebc2374471875e11c2279c53109e5111629a84448e331e8438c47938f421e7a3c6c7a10f191e0e3d0878283bf1fc40ef47478fe21d1a399c7f10e6500463c980108eb31e4c3ac472d8f261cb2391c7930e451dee3c9877a8e2b1fbc38a47e18fde1f823e4c7ef0f911cae3f7872a8fab1fbc3ea476f90321dba3b3c8190ecd208e41988308fcb20cc3f2478790661e1a3fbc8370fed1ef641b87bc8efb20dc3be4815902a208a3f6c8150fd91f7e40a87de8f2320543c847eb90521faa3e2c8290f891eee41487ba8e4f20a439347db905e1f6a3e1c82f0f851fce41687f28e1b20b438647cd905a1f32369c83d0da51fee41c86d28ff320ec36947f7906a1b4a2a4c7f70a911fd63fa85488fe71fcc2a4474d8ff615223a5c7f90a91077e3a581de8e331d340ef40118e32004238ac71500211c363868010a1ef014425c90f086b30e1c1ac435b870e0d6a278c53109e1111e29a844688030eb42004405875a10121ffc3ad07fd11d61d78474a1970ec48654d9184de364269ac38f1a6918ce29b8632936309bc4d843a3871a0e8a850c22321413ef61d88fbc92230ec448850778a7241da52bc22514ad29fe1c78a7ea15b0edc85650458b3a4112838c5bd20e143d610a9060a07f0ed481f5041876a4102826c647209940de1da90369fff0ea47ff50098af240227d0c3b51f4140ae1d5902a9ffb01347fe50358a6e40d238bc3930e2d3f961c78fe4857b0e4c15e42c387260b0a22ac53b08a90a1e1128286851708941454289844a0a22879c3b51f7913fe29b84fea1e30ec41e54417876a105a208c3b50821103e1da840e889f14ec227444d8a761132229c53b08a50c3e1c8830e86270e44189431587220c521b5c38f06d50d961c7836486c70e3c1b142538446094a127c223049d09561118254851b0894146448d876e1232243c3b7090d0936111824c89af14e426b44d58a721352269c53909a50c361c8830c86230e4418842dd844e0b72147c225051d0f961d983e488270ed42094415876a1052245c3b70915133e29c84ce89a314e426843a1871a0e821cfc38d073d141e29b85068a0714dc28145018a6e1402282c5370a0943161d990c4a11b160c8214567844a4232010c567004143be107905e9fef14e47fb50078722401a876c60f0c6143ae083806704a120ae40e86588e8320ac3a042bf849a094c2cb82bea1d30e6c1f744f789ee)) (q (ReplayFast.packedGroup 6 0xefc21c843d18aa481c5b04b3ba43a00fc1d4922d043e1fd43a687b10eb2206412b82309033486c1c88393049a093c8e88055003a155459b8b3b0826110440c521d87ea4874909522da4360e441c985890b1e09540318b36a43b1b941c786ef07220e4c67f85550ba2095400e8286a427108c01f823323d31d5c3d583be99ff0e3c1c982950512305a5e7cbcf04d22fea5e7d21b179d338e1eb84dd00ed321e27a80a50916105400f855504a903de01987570f5620a482c843d084603da60dc031183503de2c780590e9e1d5c3a8870f0e421ffc40c807700ea16b410280d70c3e03da641c0310e9e08c263dc38f072630962e780af051d2f3e1c78393199e33b45fd8d2b007e2f3c6128c1b105210f42118b8719fe02948f44c1ba4821eb25e7c58f00b20a54117874f0eae1d4438787210ffe0f5c03b84dd0b5d2d2e5ff921b071e0e441c992130a9615ac2a6854f0b0a1604127825504ae015400e801f00c60a3c16e8b4b078a2f3c6768d29190e2fec6958c250756163c10f80310b720a54117874f0e1e1fcc1eb863d098a425c68c4bcf871e0e4416e8393051e338c6398bcf1902306c64183ab0b1e086401885b9052a08bc3a7870f0fe60f5c31b8c7a99c70e3c1c882dd03e61bac10f863909aa425c671921d245a125466c521d8d020e3c1c9828f0b1e491c2d78bc724921ff2671c63919c62fcc6878031098e1254089901d243a11ca924c58f07564922925c41d0bcd492638787f3103216f42dc8441082633e25a5cb53169e2cdc5a58b1f164e2cb42dc83ab0b1e1a0410c863922d745ac2d752478b1e16bc4038759245d48b66718bdf18e633b401886390d0219648ec8230a4272ffc1c883932492093490980912459484e5ff83910726492412686eb243607cc26a9213248e19ec91f52478dd61b7492382710d222b3a924cbff00c6491e90d83f0a47f48fc56152318ae6099c91852458b7a100a921c927247b48f452e52418eb208c291fcacf09ba248a91ec31b06462a5291dc55705b948b60f981e70316014491690f0a473043490f9237a19a23a290fc56f243d48d61eb84730fa61eca919c573246344f4118522f806208c2916c1f303ce053c0c5522b803a032a914c4dd1195484e5ff92131891408e811822ea44b1b741c886eb071a4892849c56f0d02424a913d21b18794896344834ca44705dc03b522182ee04ca90fc639240548763ea875698f7131484b8c7aa427484c90dc391072648662ce806f04a9484e36e92130dd61a241f891d1011e09c48cd8c9999321a1c3428d28993332643408c9ea42f0e441c9840f082248562aa801d04a9484e37781f707220e4c22983db07ba0952908c5c3206d483e00e80c8a41b05ec03b520ba2aa08ca904c58f07a1481e27a9036a02f026480b520582f204ca901c68109521962900c6810cb127de1bb89f6a3ff137423951fd871e0e448fdc1250c8e0b72393c6850cb108ae1158727017947e6001800505061d7c1654aa78d5e17ca52acaa7064629528fbc6b7147547d61c7839323c947ce508831b13e947c61c78393226141a631c810d23e20b243bc87710e7a20748348132a3e30c7c19091ef8266433432c51ed812e02fa8f5c3510b724202393c7270ea547a62e7828ea3cf16048eb51e581460a1a8f1c03b02663fcc80e51e18b1e421a8efc63d022611ca8eec6dd0dd61a328edc2330cb2476640a8754a3af011c87851d58c7219628e9c6dd0dd61a228e8c39107261fde031824c870f0e1c34c87f68efb1df43ca51cf844a088c15e46418c8a19028e6c1e51fc5472e2e285f2a3931b5c8e3c6e70c5546f6109839ea37700c4132857d236f01dc811901ca1eb015c019807720960ef27f3c1fb023e3f9a7d7c6ff0d193e7606d80dd00511cce399839c86b3065434c83588043085406f802123763fa23c4c77f0f11008610a80df21ea46f48db91c506620e341d28faf0042028c112804100c642847ce80290aaa068c14651c5842a0e7a8e1c2651d0147062bf83c08e0f0d1438383a6a3573a0c1338f409f8335b477c82691ce53e7601086db0daa3f040fd82531f3a46aa8dfcfcf00520b3c18851bd858246ee36c83a4a37317f426a51b7811e3eba818c0a3044a40c28d8c0a3019d04268d88109146146d6191815d0cc60be28d9cde305423a028d8c109161217845664f8b9f1a3e2c3428fb69f1b1a043438f8ca35f02ec6f24f9d844a0a147ce8366a35b137426f8ae889af05bc26b51ab8aaa0a328d4c19b0391047e091811f03f5469e23f852aa34b11dc26751a3828600a28d0cacf1246137c55c519f80260074067519d833e07228cdc8d108b22b8a8ccc38f033e07ea0dcc0e90c1a06e28cbc19f06d1465636a8630829305240c5519395c6115c5675191960e234422d8ae2a31f18640758452a31b0a4c5e5479b9cea37541498ec08ed30f9c13b476787ce09ea3b2c0a305490ace070808f020d0a962e2828a83ab18141b6827f054a1d943b387690f360acc0ea9102a3172344583845d159d418e10490630dfa1da43ca839c902f1fdc40b5189827a053401451878082031a8c2c47709a545e630c9178a3070aec8c0c1f1062907660ec835a8e8f1d1c0db498d931a1464567517f82de13528bec7830da545ee86082c0a2f303ac1605177833e07328bac4510ace4272398c1ed1fc5) (ReplayFast.packedGroup 6 0x8ca687c5c3082533fe3298cf98bb616a2676c28b0aaa0942673c5cf0829338e2b68b13227608ba66cc7592011030621b80f30181333e04c842b01793326134922e994f16dc310924a990702642db8c82993f1fbc0d788250e7a3fea64ec5b90536420264ac2fb04a5322e35186c8990f163c2d74c838856100a640d06b201131ce36f86d70d91135e33b84d698830f9403283f297f7044c1658bfb046530f601180ce984313d48564c1d807e470260dc72705d92ffe1bb865a97f71dc43a74085840602125fac3c30f5a2fce3ac8232977b044c5de4be98afe00fc1194bd98afe00fc9054bbd8c7a11d25d3c4230b6e17aa5c3c00d05952dde2e185fa940b15fc01f829124151dee40a880e8e9b0b2c3bd874c94071dc43c7409b86fa281202dd0d70cb5004610d809b00b60042393c72714062f2a5a9d1ff0265280e6338c3716a6280a5b4c6832165280e8fe82e305be30b4618838f0dba1bac1c68b97189e00f42588637021e1a2c62d868314061964866813496a7319c2bd8c368e4f1c9c2bf857d199d2d3e24b92049697008c00b80ca967f005c01180c88bcf0f0c80785e68e4f30dc3938b9716c2319c01f91fd169608cc59f8c4e969747d460b829118612cfe31b849d021e1d3c3ab87550f9a1cf440a84730266137432c47ef893a18dc8024727986e0b8407b803f0e4e209c3ac901d04b230b2393c2e1177a18d48fe87ef16ee2e1c5b484990e4d1fbe1708bbd0aba47f45a78b4b16a62cfc3f7868518391fbe3f7868519151fbe01f91550fdd2cfe01f80f7167e327a5a9c38f0726321a5a5d1fd169e00fc07b8b4b167f096459f4b4f894a124c68c4b4b85c22ef431a8c9f0cb20b848fe8c9f0932325259bc6830cb12cce8aa8230965b0a84117483b8b7220ea593c4ed08092c5e3ac822c9627163c31085ac906f01d484885ac90330d448fc47bb8f7620023c2c58f0b591e0e3c284028ec7043c09946d3a3d2407233ec0330782412c03a42c7807e2cfa07bcb4b17fe0b1c07b464d8b7a1d8c83842c7858e486c1f7460186460ca44f745bb8aaa17ea234c01301a10e0e1c7839107260a2490a8286858f09bc8e840f7969603dc16385730ae22f62163ccc90afe2fca07bc0f718b50a3e2aa85f282231ffc84340f797fe2d2c5e5821901ee2d3c5f483a9007e0a3c80e874f0eae1d4438787710e421eac3ff8469106e12c424c8819162e421c2d6867d0cfe19343f98601022201646714111862e2ffc90d8383162647c45d38c2105c216ec6398ca70da60d443c182cb058e044417c4b17a436163c61e4819a43620642c78cd923fa0b9a40ccc99210d11a607b8bcb007e0a3c80e87510ffe0e441c9922d08d2018c12a854b0aaa2d4c2d64469a4362cdc3408468851f00fc1d48219071e0e441c9825704d2093412791d1162e48b400e8555165a0a3c31c8b2716661d3c38787f30b7a2062599c38f07260a3c59387ef16652fa65a58c3697bf0bbc5de82e696a718742fb4b4f97fe2d2c5e58b53169e201c3ac901d007e333a5a9c25704d247445a94b4f969e2d2c6674b4f97fe486c676858f0b5a2ffc5a580f71796163c01f901d0eae1eac1e087210e9e1c3c5a7861d07220e4c5a9806304aa2f1e2a585550bed2ef61c783911717046416e4b4f80b20fe426d83d696770c645314b1f8b863e822ecc4b121a511a601f8b1f20390fe602c807681ef30dc07b85d9244e316c2348bf5007e0fe45a791d104e2095c64e901d0d062c7e3a887ff23c10fe601f858f0c72087c1d4805904d2320c60d870f0fe60f041df83d50956126422083f91a3e344c67c84f5242d11a662d8bcb0c720e3c1c8839308d2095c134824d049e474459d801d0aaa16e41478b268bb303dc2ec8bf3190200fc8fe8b171a1e095c5c545d98752486c58f8bdf18e6339c10c803f23fa2c5c66c82570c6e126480e874f0eae1d543d58815106e20b432d922d0bb21fca58fcc2923fa2c5c12b8b1f17ea344c01f8b8b89322cfe8aa901c963f2c5c12b91fd0b1e0ea41c78391072611a45f4863709322c7c12a85550aae0b740118119051e2e2c5e3803d043a16e43a583c0963f0ea41c783910726015400e801f00c60b7458f855d106e0a3c3d18bc7043a492258bc38f07220e4c126824f003e48ea234c03f0432163c1d4901d203e1d5c3a887ab0ffe0f041df91e10b5a19342eb87f281ef486c1c7839107262cfc6948c2908d2007c03182dd0aae093c6678ced16a62fec6958257006603dc80e4469985230dc1c78391072609542ab82dd0232093412b91fd24362ef42348bdf19b22c5c5d34bbd97ea344c5de8b17807e08c424d915488d30e3c1c8839304aa155c16e80230b121554126825717960ea410c803f04621d3c3ab875101ee1c3c3d587ff19fe484c1e083bf0b5a31042eb8413162e1fcc220846907a12cfe59f8c5a990f028c1474bcf812e02f259fcbcf179630dc90d803f167e2d3c67391d104e2095c64e82310ea21ffc34391e0967f48746208c7b167e16e460b4b3fa43a310459d86350c7a2cfa5a2c7ff0b592cfe01f839107262c5c12b824d049e474440c801d0aaa2cfc38784150f4613d41df843916892c5e63d803f07220e4c9208b27167e0a5411787570f560efc1e08439087a123c5a28c87162d490601f83910726018c12a855519fe08bc3ab87ab189e))) (q (q (ReplayFast.packedGroup 6 0x179e14e925689df303c6058cf31a0212641e04447a27a08ba06bc1011732035c22380391875111e25c8bcd0403161448840d782022e646078c5f01ae31ac1008d1717f218dc027849509de333425c844689df1a042b790d8840304045cc8c0f04022f3437181ef0dd2013c2c180d105c60d9c32484ef186a0a5c60c44ef8dda07e42e28289107a091416043c388860172100c101173249346228c3b084a1b6c62f8c6b0dd21a043448a20836f14dc292852b091e06b41e19165017d035e635810101ae06dc1008c44888f161487842018b6e10ac100872d1026415c61a42018856026429b80bf035a149a07cc5370f5a1e9c3968cc681af03e406b81b7854630d207cc5b7188903c689987a481af31140808b990972123c62f856d181e142404c842b1876302c2f380f90f461eb43d386210c3e01c43d7872d101a314c6418405199e02fc82b84ef01ae03c41f781b7079a111c3a140f9885602642b68c0b0bce1e8c3d687a70c421ebc396880d18a6320c2028ccf017e415c27780d7040203e266ac3ad0e9e1d5c3d5924b198633442c986370fe51d4e29b87570ea61cac663c80d017e17ac65dc1ad0d5e14a22d1c5a30fe532262b9901a982733ac8628c1298ff15c42b78cd0982b17141464c0f896a47fa5f1c5910b1e2f165e290c517c5302e21283be980f1cb405f4bab843e1fcc31c8bc297232d245e186370d0245aa565cc5f0db61ba429b8bc30d121a04580410182022ee45658bae969314e429d85910b1e2e448628baa959710a41fecbc318be1b6c37486890d022b3a080c10115960ff421486db0dd21a2456743fd82020ff456584292492317c34085371a3613b45644b278d021a1c6504acb98be3404576868115952bb636d86e90d112b2e6788435159d1a4e29c853b0b22163c60590c519a9164e29c853b0b22163c60390c519750ff60808c5f0db61ba43448593197e33443408acb180e1a4c2c8821b0d0212842b783ad09da330c59383fd0c6a20aa565ccd10d0212842b783ad0a7214dc29d90c51976163c34984ed19860edc8268b2718e20ff431a821f10571fcc41546938a6e2c022c9c6e90db61a240808c5f15961a0434985929597127c6808acb164e155c57683cd07d12bb629c853b188233ba565c5370976346c2768aea8d2715c42a285910b1e1c3456584ab0d252b2e01c91ff091e437491d470d8a7214ec60a90c519dd164e21d80390ae20ea429c85370b26340424f923b0f461ebc3868aed076e4134644821f0fe62b2c1fec53b07fa2b8a576c5370976346c2768aec964f14e429b92048e1b14e429b85470c6a2c9c9028d1a8b2700e42b884ab24761ea440a85930d2712ec5784593895615c429c85370236123431a86588203317c29c853719ea349404c856f0202123c2c9870d198e1a4c68683b7209a31fc31c868121b11a4e67a80990202317c69285930d261c3662f8d250ade1b6c37492491a1a1a243408713075a14e429b853b1a0a131c67090c507ce303c5a4821b00ae098c2d787fd0e1a11b45804d058a7214dc29d8ab795ee2b741fb8ac68b27123c3898001000a00e40168cc7169249241f38d0d19c218dc2639234820334948ff8d0d0b2600e40808cc68b2734948ff8d0d0c6e317c2b78cf501324964682925b198e126421285390a6e14ec55a8ab7155a0f0c23683fd0b261e8a92dc051219549668ff8d0d1a4610ac6928c5f0db61ba434484950d022af2080c4950201341610c821f17e20b8c63f47138a7214ec2c8858f181e431467045938f5e0eb4201870d0fe601541e787128203341405981f90a7207a457484c719c20f9c08085931691495e2b98037046547b61338230a2671ffc2d447138b12414c67043bd8e260ef246ed1ed22ca20b23f3c5370a7641023c6caf10a7246b22c9c0f3118d017602e859307a91c6631b922d1ff518ee0d688dc802318e439f857b07521e84086865b0cb207fc0cb863b05960b2428984f106ee05743f387e90efe1e3438c91b5002244ca92ac5390a6e137457a525380ca414a928c6e30db614dc3648524a017402c3d445bb8a9616ea927c57b123d49362c090f6a49710941e15249896e47fa41dc29b1075491e29c85370a76104420780230aba123246fc4b90a4d105e29b853b015e173c20b48dd8d5e14aa46dc5370a76104420780150a9a43c2411c5370a76236c46f83f711b91af641186bca48314e429b91e8a47710ec1e1522f826648b6866865aa45305540e6522786220c4c16882490ad1487637186db0d95486e8f484c0a42f1f6c3d25215838e0332909c539119614e429d8adb08b22b0a905c1f90a7207a429d8adb15f2116c465808d02011afe41186bea047408c03d4b7b891e124c8ff8b7aa40b046c2465203902a200a8ffc5390a6e121a8fcc4b11711121e08d8486a3d30edc8264b7185e20b225aecb71218a2d728f0c5370a76471e2e1840ea2ab1ab40d58368a28b15ec40e88250ee21eac00383c08d831bdc34b86c08bcf16dc2bb85e6a26f44dc8a2463b8c761a64165513b8e0a1a42885d1630b59420634382610b5d41ae0f0910a91a348a4468504b8ade480a5a9c73d0faa2d4a553c61d154d2c9e04c8429164d344e14e8d12a03f1f543bc50058e0a471c3444ff5853a08ca695c68109c134a60d78ffa9a3f17142fd4d198b8a17da689c1af1fea) (ReplayFast.packedGroup 6 0x140a0a4c20b02912e8637386e10c9224225cec06903f52e561238312972309ac8e14b71841a03740fd4b2981ee096c5944b5d8a7603840fd4afb9266136c57d4b4f8b9e02bc2908414969318442b44b39807e2fd2599c0a305192c9e37f8688964b0c7418d8932960b1074573c44315651c6601d87189597340420b8c2692eb18e416444ed89da10a44ba4a1b8f9a11ca50cc4c723bd28568b1908693130a846714911a2c24942411c1771045237e086863921be487a3f9c45713a91e3625384a919a11d4e13790648a53072436485288e2b14e429d8bc48e2730fc29d8539218a3002349c26f008a0342348c10f169d164e24e865887fb163c2c887530e1a1a442c988df0fe603e41fe46918d26163c2c8870d0d021ba436d86890ea61a4438980f917320ff44998347029e06144ec82690e9d1c4e349858f0b221c3434086e90db61a243488589025224cc0fa81e903160d1c19a83e721423022349c6e90db61a243a986910b1e16442c4878d142a1a4c0948177122212fc3a783e7181209c40318c948d2716442c78a150ef61ba436d86890ea61e3438686810dc614dc06b80f917321c541fe81550fe6164c25c87e70e261b2c34984ed159e262428c8b048fe71a0429e85450fe528562c785910e1a1a043a9853d0a8a14e429b83b7209a244407c8b9907fa49243f985929223163c2c8870d0d021d4c29e85450cb220743b886910b1205dc3a788df0b260f9c6048c770d9a04345b848df8d0214f42a2904891b700ec099483b8f4e20342f14813838e149a3a9c58f0b221c342c78591092a1284254877b0e26303c5cc46918b1e1644409877b0d22125438646918b22163c409877b0e861a4407c83fd04ce2e6406b87150a7a151429b882b0b261f9c349870d0ea6207441387cd0eb24074002847509da1c4c0e388de905700fc59948138d2203e41fe8b990b22163c3a186870a7a151492491ff0e1a164c24787f3807e4362348c1f503d204a40c6858f0b221d0c0bc86e90db61a4434389328ef714e429d8c0d218a33723a9c53d0a8a2cda3a7c5390a762ce48628b248e8714e429d8c91218a300a38ac5390a762d72366c271214116ae12e8269164913be2ae854f0bf50ff629c853b17c50fee051828a8223015c8db40f98d9a13bc02580f918be1b8c0f785370a762f0c2b785ab20822ebc1d68715178242341a082df04e60d245d08b9d06ce2c7410f8111174a432c3a18acb07f60ff2088c257178600cc340874f0ade14dc86c90b3091e044429247158ba61b3429d84ef0a6e2f0c8208baf18be1b6c37486890d021c523a7c5390a6e18dc31c874d976a47a45ce45ab98be1b3427780f90db61ba43458bc3173e1a0c29b853b20822ebc2d587148e8712cc8328bb504ae2e4238acbc117861b8c36d85370a762e8436486b715ce2c141fb8ad68b572f0c5cf86830ade2d240258537211a095c38a82e924822ed431b81110a4a17e4247861d0cb2480c2d541118ade2d2435785230caa458440f811117491c5637186db03d207bc06780a317420e9c1b490b28d9b13bc02580f918be1b6c0f481ef0dd214dc60781c70d9a478492682e305ca149c29580cf18fe1a2c53f83a7091e1abc00e80a3164e42cc65b8cb1183e32b431b865d075e08742de881d0fe616242c7905319551b3607c84ef038e1b8c36d85370d9214aa363c7fd0b5113be06b8b6488db1a0432943cf8e1e40aa07cc6e30db603e436680f9079e11b46968d250d7632da236c46d0d6a1ae465a446d9a461adc65943cf97321b6c62f86e905ca1a2c6358c2f0d062c2a0dbc15501990406089863d0e9903e637186db0d961bb436d86310bf1035e06b91e102020f3c06b8c5f0dc61b6c3748bc30d121a0407c8bb90d8e10fc35a8ad681f32f0c3408417172a16e410e8b490ada0ed407c848f036e12cc5da83af0c6e20aa0dbc48f0a7214dc5d284bf075220e482687a317562e7207cc417172a15b446d8ba5007203e425283c082030f3c08080d7082e317c2368bc9036e2fc42778bdd24922fb48528bfd0ada1a0431b883b0ef6187a277c4ef17f906de20b8bc90b720a6c04b856d0e862f7401c843d036d17562ea85a8836f404435781b681f316e414d8097087a00e407c461f8d6a194a277c3a9095620ec807883888db02cc62f846d0dd21b6c34486ed0c5607e40f4853b020a4644626446d85ca2c9a1e7c10101ae317c5e08bf908da15c41e78ccc88db317c06b8bc102022fe49238d17082e308c30f85370a76103c2da83cf199a00e423687a307821264696446d843a11b21e7c5370a76103c2a6841721ee348c61186e30db607bc69686c705c60da465a8c8506a21ae4545410181ae317c08083cf0c3e13bc9238d168c3f14e429d85910b1e304a277c4ef0ae6086429b853b08da16d420744ef882e13bc3a7925688db0ebc3f986371a590f3e1e78b9888d7015c7ef43cf8c3e16e404b80d7082e0404277803718be15cc10c85370a76491c208840f18a600742aa854d20a630fc2c783cf087e10f462c90f718750f3e1d785390a6e14ec50d8a15143211b41e7846b0e291d0e25c88da8c3f035c20b8c1889df0a841498c228203478406bc1011732035c277803718be15cc10c8c4518ca0a84804842b0b6e02646078753091e12e466a44ef806e317c2b9924d187613bc3d68759186a)) (q (ReplayFast.packedGroup 6 0xc6c47150cfa19e0b72965c2dd05d94b268c2852a94cf2c945334559834a1562963d2c706e20df44b152c793260dbc54752c5884a3df286ec59521b922ee04883f091430bec13d489f82aa07423c0c89f11420ddc45d476f8ede1e0244fc37106fa227a961c48307c94b0622c8ae09f0b3e143408f88a57f04942455291859a4a441b352bd891a12fa95dc4df118d49d6373927516914ae608d84baa56f12dc32448d791b20c7446b52b585a20b9a867c6ef0dda047486743b587660ed2585c96d14e60ddc552498d931a2c2a959c11b02b14ac637086d90a3a1b2a957cb071262137457c52ad8b2a0f92535c4251ca915665358506876b0ed42ac8aa181c2113a37dc6fb1541409e22b897e94d7141423f852c923b00c4813490f921e0c7448e4a5594d62952955c06b252d4aa623d84d2a54f05ac8df40ff83c603fa2b1c54b0ac54a96199929695532aa44b7837714e94a8e8148278a37347cc8dc528583c64a120ffc91b03fe25b2950caa11532115c54845638a9a186a2afc5190a262b22240c6e10dce158c3248481005115662ac855ea52f1bbc37086ed0db24a5a94fc5c708254a7637786ed2537028404f81fa8d37028434d52998b920a2a94bd09f04a94a560dd80cea2b707848ad5293859a29fc948c1eb06214a0e8cf8254a0230edc808518384aa09d2013c60905120a2c0558026a25301240678d0580460562679c1e32505056e0ad8314948f13745234a698b920a22073c01d01ce44a252fc60f24f1296e5348a5f14b6341453245ed809617b230bc2d519e5184e1128223044e460a26bc6e702de184c26b83b32106088c11383148c27184c30b86e7076e49a484182230629310662083e8a4df0244937414d84221efc04690db03e2036c0a4814d031513c619a84f0a51f147481a4a0394060e02946c103251745841f95289a08603440228102913b0d9444e8366a50f069c145528583e2041a941c1f102094a0623c84d2804f1824370836706d2089c16a828b004e242292fca3324be289a937c34724dd157e2af861a8203087c080527f8b7e17d293dc19f059a0d9a3fdc08f04f11f961118227061d1d1e37086d924f50d663f287fa832b0d641bb81950e8d49f60189025107149ee36492798b7e17da93bc3311a1949d61ec9258969318545a4527385aa0d9a00dc01b004e033a938c19f14fd49b6199824124d949be0a7818e829b0534067526d85a20c3a8f9c3b70766133a300c60123e549ae0b783151fee49a611383b70c8e15a2933c341074d49961a083a09093211c424856890e721c44398568a4c70cd488d469b837e033a278c2d12235066634d819909e14986112822319d50b161628648a4bf137c47f525d88f241da92cc479099d495e07681faa4a305940a447bf811a040a0b4c4d502d2133a279c0a70515036627987bf01b1492e009801d041a033a924c37d129548ee04783f2a1d7443c875523586921a2a886c521221928fe51e8459147d483e0b78314a40b348c89451ff830a0fca8f5d05f0bf1470e032844e94d70ca418d8a6aa36f148c365416982d2122a8d9c241066609d28bfc2cd14fd45ae1668a7f22cb07ac18a513d8b020fca3c2c58f246501d602c80750f0944ce33c8170a1bf0f142c350238062408a86ec3d90c3543661998254a19f04840fd482d894a108c41650c7806220e402c9024962f2c5c40350a582de0c4a848c03f20393ae675c8a32a0c3080c1be83848f2f1f943cb5003a0061012829c6e10db21b22826c0b7133941268629047057527a62a6854b20c227a280dc23704f5344e035825293d3344c08249df814a032a478c8f113d213744ef501188f600a27ffcfff160d403e03782508efb01ac3be4d2381c6348a1ccc6fb040e0e627ffc93109be2bba7fcc06300c20c527efc013241d3ec686382529d731374515477d8602094a1ccd1b50efa0e62694c31d11ed1a2e36c86e70d15349638783d69a47028c15d4a2d89ba28b207fc1f101fd344e070861a80eb424403a4d0d842a0e9a682c50f07ee3ec267ac6d90dce1a223a5c74b1ffd33ce0cf836699d7037c15d4ce381be08340834ce18146032a66aca2313f20dc45034ccf86d2465c0d380ce999b01040654cc7841a072265bc03d096232d631c907499671dc41654cb18c7204341654caba2160efa458c54d0a9622c2653c9c706fe24f249cc2df06cd003609a800d017d22e64d3893906fa266a458c2b704a20074145489d81560a2a1d7c89d11620ddc45c4101875e04025fdc63d17f5320601b8c808c9b0eb43264c9f8dc24652125c22704952f163378bc4966f15bc59b4989806e262230fc5750c3d20ae2b8882a992300dc6894c898aea327a060c02d0181320e8d98f4098ff47447fc4c35894a2fd257dc9a915f52ce62bf8b38965b00dc5964c2780764072611c0392495307e2b890e6983300d46944b138ada2c4a5d3c577174d302e2b68ca68c0f0a648f540d981b2181a279c19909e52e562bf8c0a82d705ac5ca4839806232221acc37706b11fc61d4883885030874140421984321fc2609c0e120fd303638190ce981700fc1df4c0983c207b40824c038b1e164475c48298ae220a2600c04d21f51c6624e871897eb15ec1e04bf189ea10525f1d129050d2f162b285630bfa00a41f084d4977319dc8bf4bb58146027c7f44bab8342) (ReplayFast.packedGroup 6 0x3f407d801b1096021c046802707461b8493c854f0b020fa4493848f13d243ec0678c3d253a02840518369164a0b9c86783070892300c8598eff1e1639d44d6882a98071a143438f42964b12ec28284cb0919249e42586e10db21b2c17781c72251237e1928926912712a4640484b808a42521cec8931096137444640278dc21b64364814d010e01fc1ce808d0036183c97c905b0c1a182c30486af0dce17c40138b27069a0bc493592ad07d20ec4878912713d20bf467990fb14ce2e8486484b3096e18d497d8c03247e106c7958e311e4e237c76f4a93885a106c7884a7d9f96440c7e682931bc9277612e8eae937f4b8c25284a71c7926ee71d8f411dd2237c7a2439d873a414a4dbc9b7127d25e65498a7d06de25e24dbc9b706de26fa207c5c7081d186e5038b251289165e74c8ed71c1516562ca841f08623e7a2cacdfb083238022b1c18103f50e7682f839c89ef27944ee84dd11dd0e760a680870036425497e8597029a023418b801b0dce2c9c1a6916b073a29a4224820d24f2158c07092d70209112600d86e7164e0e748b58e95029a02342df89bb07d2165486e861b089248fc3c98f0308323bfa1cece95029a01fc2e9861901be0e7410689e924f2153c27b8ff7260b4ab41f4524584ba20aa1cec14d011a07fc30c86e722d62c9c00d85ff13761fcc9509245135a0e744a649bb8dce45ac7828e69137549163f992a1135a49144a64597829a01fc36c85bf00361b843768c7f0b2e1df497682fb056e4bf474a82ed26024c0c2fb53018c321b9c25a9300a607153c30c814d010e023437392ff2603134c82483e8a5ff42b429092b2a5fb1b8436c86caa5f73cec79f8ee511be38da97cc06325d91b4e2bf803f0da549162d390b2a1af15ec01e84b121ae197275dcde304ba37324d6c9ad1e151fce4f187f3139d12b62568e3d095638b2256c4af095a3c6a734ce7d1e62097475449ad9cea0974751431d863a26b26b6c2df0629355e6ab8e6904d2096c75d46258b2e093a1cec62507392a7e54f8aa2935712cc10046278c4e0e724d2c4db13b922c66b68ef904c63a823b7c9d3137e0c744d543b59336239c19489a4856f089400d859711620adc1da876ea2073f2c14a8fcc94e73d046bc82691d0527fe22b8ae28f2727fc53946258f2618924e1c9c312820de44d14dad8c4e440a4d7c9c3135e0c744f24cb58d0232d2313c7930c4d357604e9244941f253450749fd941625241b789fc9aaf35746ab825d1b5905360a68102874708541d14e958b0249e2734ce9504c639a2978d2f106994bde47689d3065226fa972c327064227ba0a6d05325ca183c305801b01de1b9c846905f22b64a1497c83f325da0ec48b0912719ea053497b834d10623be42b98e72a5f31bbc3768b71233d4bde1a688311ada3a849688e72a24f0c5411382d12191126e087849b123d2fa65f4912717294bd617792d305cd4bce17792f185f60bb2972c6e10db24b9436452ef8afa3d12976c59704a14bae7a284b11c754b969729278a5d31644973c25d2465414601990749aa741442be857f1e3513de37786ed023e122c27b90969a9b18dc31c8d829a974b9c6a58d4d0932354a973d2e70962126c6d552e79b3a12746cb52d184b64b42039c00b00e54af628e92bca5cb44f482952e39e3612a471652df809212d495950a3a14635dc96f8d54a1474b8c8518e64a5c709a412d8eaca5c335dc1338d54987b005c61e52df84d209746ac47b78c6e196a201c7b708054b7679982951d8d4b6e0d58a7ea04b09a481252d99d963c2c1488e80a5af1b8436c86cb0aa615442a786ef0dda452406280c3038e06fc17681fb023a3f3c16e49bb938625041b789baa5ab184481b8aa09daf0a4c76b52d180ae40923b7c5c905121dbc2b450258062409480e52cf807a12c483a52bf8c8e4afa115c097052608aa961c579203929ce539896ca36f39f41508ddc9d9b3b348db528d9d023b2c14a8f409f7310742178f109d9b3ee476682911d0548ee760829b1e193eee14b8fbb1d9907fe96781fea36f3b0478682951ce9006e00d90529eff180447d4a7394e60dcc5064df1844208d40144d298c0234a448148e39be2107c7bf48d791ae238a592c36f06f227e227bc6ef0dda3fdc0b784f694030dcc536494d940225341b6896091af0ca446b4a6780320094067490d964a299c194890ca35b1b843738648a0df08dc2fb439d8dfa0e7254fca9f09ba246a485c31d0652242a00dc01b0b7e183c2fb85812475189e37e86268037006c4f4808f251927a637086d9236d006e4f485f10c1a182c2df86e10db21b9c04791ad250a040c11082350036033c4849227003a4a5c13c82df0d962e8483784b307e541be878852725860fb2601cf35180612847974c039d8e3cd47988f23043a16f42b7865b18060eb48374b699e0a3cd47988b691de927a62df92d10bee08341da86ef0dc21bb436c8553046e158c4f480e10d96030c0df81c7020e07ec03e811d05d94b4e08c8158a5a316fc2fb8237011e46b613b827b02060ccc8cf92968edf0b5494342b185f21dbc15849ff93fe257c1b6894a8c4b1bf43124e4982ee3922500c37906de28024ffc37906de27fa4d4d1ad135224aa913c3330fca489a943cd35250e29fa967c20704062382966d2cd06e20df44af52cd95160dbc4c748e392aa)))) (q (q (q (ReplayFast.packedGroup 6 0x13d42ae9303177e00f427d4ab388de1f3c3ed8b14940b31a41e98a05086210645b18ab3094a15bc57084fb007e00f45f282e317592b862b78c790c721a0458a86590fb6207a559c5c30bee17ec8648fa0940b31a42b78b5e8f9714d4298853315ea0f6456f47c18ade12a401d8b150fb21f8c3ed870f0eb2207c90492cd203a487c65c8c8d04ae097497d47b98c4214d422f87cb0eb233221ffc535083a0ffc22f85518f861ee21e9c3d30b0218b462e83d316a2188429a85330aa22be48818ae08aa33174634868107a62d4431085350a6615445628ab315a633d4893455198d215341e98c5d0f822d4431085530aa210cc20e8c4318ae029402692070a662be41f38a0496a316046314b218fbe200a37dc01f02b1139e3408533162a139c2508495095205cc6908d150df62efa58ac5331a551f062c087c10c42318a3e0cb8d0b0216142b5853519b2117c3e087c90e1e20149048b2117ee33a41f38b5104d22c52590c53508be1f0438792090f961cb40d68b6b19522f841f38b2101820a8c5ea4cd998c610dc5b5cb6b16b52e362c085850a6a33645fb8b5b0c4210dc22f87c10f8e1c3c3ef920917c20f242c28533078a0f9c590868109ce13840b98177092a2e349598bea99b316042b58cd9203d438629987d91a55407e5c1862116d7407c58c803104d22dac961501f87ce2dbc363c58f24121a0438786c699b316046318ca98a6a188421b845f19b21f2a5b5c7510ffe2c5634085b2940b17f426845e78a661a04270848f095212545d18c2119810f4e61c8c690ad631741e985e7140a10b62168b5e961f1f342374a058ad634843e9c42f16bd179e2b5858316d610b45f7803f09f714cc2528681140a0f021e9cc5d18d215ac1e9840188622d7a1e9c40118ba31a42a985510a9a15ac29785e719521264870846f005600cc01e87cf0fa61ec43d49209077610bc20c8b0f0b062efc6748b1516a233ec0e383d309f52c3e2a985510a9a14bc5878b21171a2f845f28065038e13ee0528fa10052045427d4ca998d2317420085e70a9a15ac654858317d6481c5f28caf88322d7a654cc6918ba14242a68b6b085e10648064b6b8ad62d7e29984a50d020eec502d21709c1179e2b5853516b6160c5c1842f0c42117c3e187a52601100662e8c690452161c20085e7083215ac01f90e10a9e310c6548b7916d613d49818ce716ae2d7c2588a04995315ac01f90e10a9a481c62845e7a03e45ac077861d0bf2179c0668b628bcf14c42908ac8880315ac01f90e108620efc3d187ad0e1e1ebc3ac92090bce100462185350a6214cc6578ca909ea2abc1ec8ac0880314d42988400a60f01941f45303896a42b2980c4a50775146e298851a87a714d4299805500ca0f4c67450e189320f04870846ea01b34845c18cfb240e3452237c5310a6618dc23744fb808240dc22580a509f640340fd52fb98de411460252f7814a00a228dc6b50a3511c62998177092e138c23892e38f9a1f6296fc7df0f654b5e04f80a51fc50ffe29a85310b6e0ffa904c5350a664822966c267184d100604c840088e314c4299810f08e12a9e08d80288fd714c456447d18a6a14c43e787d10f861fac22f8aa70a35407e29a8b95203e11828b5c53522d54a7638183a0a5031adc2ba85e494d329a46128fe2a4db0e4433686f099cf02bc6734fbf9f7e095282ad055046549ae33984d4a4b3183c38b92590579476e2be91da9cc3398472a84211cbd499600e80e304a61c5a321cf3d1e4a10ac6f0463f8c8618fc378525d81c63fa292cc0e3051945ae5ca901f08bd1196232901f8f8a1e9a4bac639022625d480f8472a22304fc0a890c08ccf19a43338568867f0cfc88851278cd644361ec906d03e2114a881c3d907e1433e36f8b26a1931834852c7010c6101ee33584d480f301ec000807891bb15ec3d08639245920ae21e88dc8b2b3cfc24f8f1a828b1654415826704c2399209cc14502720e4c86081fb033a44b2807d1cf0052430403182c09fcf088c1614fcd82c60622256c4ad1e2a3cfc2588e36851f152c14745959df216547394fcb8b8217d27cfc5230d9d3b7e37086d50c553b5e36a86df0d1104de7e28f04826304dc00281309d7307ac0f880b092770dc449d41b1836206d471549b5927a271c1bb89b493230dc44c84b0ba59a2c2a74cc4b117b1382e6f18e0585263b2a38cc57d0e311fbe2ba87ee991300d464446fb838e4b7a337c66f25011be637c86fa9c031c0c9324dfb8ce249b26fac66f24b130d60198c34965b15e459644f18ce213c230bc6a70c2d2d4e350910c964b19bc92e4a958cee42924f4c59d201d249e1d98fe691bf043c5a9476f8ede249c46f8a94924f0c641938a5c91bf0c84527482b9d5a0964740459584ba3a82224c437083a37b215bceb911fd006e00d9052829b38142ca842f086e10746fa4027a5ee009c46f8a94804f0c9c19589188037006c0a682b70c1e4be42f8860d0c16009c345884b0b7e01fc04683a3124e20c477e8ef91ce63a84340825d13c90ade013868b0892006c0a6884b0b7e3a542fb82b7029a023401383a300361b9c4158efd1ce63bb46e98eef053a12945ec42b78a96009c17382ef0dc21b64365814d00fe006c3768c7f25da0adc18393012605249e37387e524d60c3c95682d107d20ec42b4482b906233cc1894449829a) (ReplayFast.packedGroup 6 0x11f41e38029169210240728fe2885b0ec4299846f111a2ba423f847d078e12cc5a4851b08a61024216446f890611dc44586a487a310341e981170b8e1cc463483d1076214cc1f88b4d1a2211c41ec83dd07b62eec4468ae908be12e402884fb0a0610240d243d18a6a14cc1f3918f19ca344423787cf0f621f6c1e8902b09c216246088685221e09c464d473198d20f4c08b87c2890b123c02890f0881b14d41e981170b8e14cc56d8885110e1cc43e0840d090a2b6463487c3894212a468e90f71775121623b83c70d8e0f7c22f8b4d1a2213fc23884b9177510363e087310a6a221c442853315b6171c08b83d3081a2b6423b83c70d8e0f841ef845f169a34442388bbb21ee140c05681a5834a00a2206c7c10e6214d444388850a662b6c2e3811707a631a41f8849507c20f7c6888485090613d42b4840d005201442508a048f831cc41f947b98696063a398c5350b8e045c1e987311562332c230842f0862349c58f8b808e6314d444388850a662b6c1f3804721e21b1e23b8df5234a134436f867303d617f42b4840d0a0d1a965a4844d08a6101c0f8926b0ad119460f6844b0a0d171e29a85310a66171c57a8adf0f96191e26884cf03e21b9c22945e7894a332a2e3c531111e14d456f853315ea0edc1e987cb0b8e2bac93a844d08a607c407080a920da233420a86d7159211742e1862915fd171e298853515be1f2c8c78a490a662bd45dc8a6507a631a42478ac90bce2bfc22e88cd1542038422986e70b8e4b5426a841501fe4aac00a808f21e2278411e84a51809179e3e585350a622b7c2998af50c1a41fc226912703e202a420a8b0120da172c2e186510dae1b24581451b889a113c370916c89f713fc28086e10e61139e0d5912088c333dc20c8cca88bf1a943548568880318347f143ff81c2114a1e5c0ad0829064e00a8d04822f31a408b81930c4215bc1e9840107fe118422f84e70d8e32e466984b30796011c1f8445f8c4214d4219845f0f8e1fb4250851a89cf15bc3638cde88c3100463481170326179c27d84e708c113ee2508b1a880331a408b81930c4214d429984010bce13ec23084330d02128422f8af909c1179e2998cc10d02125455a84e089f71004273c3d318d2139c254849521ee2eca273cc690d02045c310856f162a1f7c3ed8803103e16a42a2865888c3342c24a8ab2880331a408b81930c4215bc29a86810802117c3e387c30f921f7c4058805162a16a42d984a10a86095c2f186b719460f9c8328461168e1ee45f7446198d215bc08b86210a6a100422f87c310161a043e488050b52150c2d9825703260ffc3e387df0bc61adc6519065162a123c1e98fbd08c22f946548b7288c314c429984f5155a2b02200c1170c420ffc6348681032615bc2198437080232f46628b6d09ea481c2ae85e726061f7c3ed8ba31006207c25487c10b52487c5ed854518de2cdc16f8c8c8803045c21b84330c4231a42b7840116fa12cc1008b6a8803045c21983d3009a43c42598c56832715bc3e9411798d215bc1e9840118c6064c08b90f10402458492d802b008e2d6c5ab8b1904d21a0425481770e2201dc00591e2822f31a42b783d3091e045c28490f709662c6c3408b150fb21f7c3ed87cd1006207c2378b7917660f9c46587e3211a095c2d785452095045e634848f022e0f4c1f38461008e0ec429a8531162a1f643ed870f161e207c90484b716de2ea490f8c75044e049432384e70f8a11dc9088aaf0836334a273cb49089a114c052842d81d200a208bc48f07620f4c6348b150fb21f3423784e7097a2de458780510f962b8427d83dd07b20f6c21685690d4a40d427f8117015a00a227dc7c51f4213fc28086df03d6134a273cc69091e2c543ec870f24121f6c40f83b107a612dc27d8b7d16ae2dbc90f84e716ce106c113864716e6170c2b483df07b61f1227dc3b1009a0fc427d87cb08fe11f423b87c507ba2d2496b80288f8b14d42998ada89f714d4298842d07b211dc441442d8a6622320c9c40118c631a43e881930402123c58a87eb0fa20fc4100848f18d210b425b84fb18ad10b63ec87cd08de1f743e28535156610b45a047eb8402123c63484b3162a1f643e6846f18a11f461e98c69008e43c41f3848f0fa21fac23084b316374384587c70f0f9a48242378cda88c3118466f47eb8a62142421a84bd159214cc23b8ac28fa30f4c02390f1091e0f9c63490f7096e2acc21a87eb15c21f442378cdb08c3482496f8b148327100463183d318d214d40c990f724b6123c25b8ab3086a1fac57087d108de2d040798b1508c22be63e287dc95c317042e184fe95672acc6854ab5a5c611ba0c9c40107e231a427d8193091e232c58a87e3891e1f643f187cd0eb211bc55a84b319922fba55accc917d5232e2478b47162a12cc3ec8b0f1681064e2008c6307e20f4c63490f1156a064c29988cb07b22ba2465c53515b1064e20f801515c203cc0c98d0f09522eb20c9c0b30a660f644658193041a261405d8a2a95c312a458d4ab58a662b0c556c53507b22ac2502c4a9176d13ee63485350a66142421a84e709422ad48818aac89cf14cc25e8ac30a6a14c41ec8477155d10b621a80f308c11006634856f1872100461c8a0518d22e0c216849908de1f3c3ed84e6885b15bc2168caf19f510b62b7842d07ea34542b78d21201a)) (q (ReplayFast.packedGroup 6 0x3e920d8c1b1217d2efe11382250d5a0daa5ddc7050d111d2e0a3814f0a4d193e33683128c97193c325874a976f1b7c3654bb38036232a5d6c7cd103a1eda5d4cebf1ce60a5477d4ba39d7e39cc1498dd2972b14ac25d4b8d81be221a384c70921352de631e8b78970f082c0e481eb03192e0e971847287670a745ec43b187620ecc1f44b818afe42425bec66d061d2de6089875f86a20b2c3af907096e7067c1b1467d80364402186c2cd061e0c3436f867c96df0c0c1294b6d835a14aa5b5c2cd05cd2d9e0f581e303991b463688f991da20a5474846d196ce1b4474b4b6785220a7c76a4b638c1a11325afc0eb1cd92d6e1058147039911be2bd846e8337066c09f81cc96af0e6c8bc4b518d8a1b0c3784b4da59214b231fc63f09152d1e166831496831c042dd4339867223aa59bc5bf0b821bc2460d29b24ad229e30790a48f030ad48a68c14875f1e041d788c106f2229a58dd0830ad217147f447dd8b861f7258cd14f041a07ec08280c31f9d2aa636284c2951b16fc2e29100932323bc4f284df13ad14be228852e918b117422b88c492c32aa44c8896106fa2a324c8c36f13212c568bc929f0bd20af2587c4a7058d102e072840a95ff04ec0c64139841604e40c64afd83ca063257cd1790bd1048e09181a322ea14ba57ace5709423942575c28b050e17341b34adf8b3219ac1f24ac1886200e41df4ab589d62ef2559c70519ea18c2557d1a70a5928162e28a049533116454c45d98af61762556c45913a92a9e07080db08252a1e31c82ca95031f0491f4a69976a033a532c6d70dce18c246fc49711bd29261a88b870505281660a8289014e0b02205c40b1fc527e65da900e858f15fc16349858c1a4ab2498c6ff219e1b22466cf35094a3c4a465c0df0581224e0708400911f1714599488d8e0a43b211fc639047d20ce8718130905f3eec84447f590663a0c14e8de48f9f19dc90747b389ea4afa3d8c3d907fd194e2c890808bab015c2ea452f8a5e4312097c12f087a10dc7a945d584be483227cc5cb09f210521d5cce7213a1042097c82f025e10dc215843f1ebe390c7ac90f7097215ac2a78f631ec230847ae800f898e163c1d58681092a18dc3e7800f00160f5c3d9870f0f6220543fe87f50baa194a417c437087e10ac0978f610ada3d7c7218f591eae43dc25c83e70a9e16147b18d811d1209a43408b2d0eaa1d4440a87ff0b66176c7ed849518423d72097c4371ec215b421f8437025e2234447848f006a3d5c1f38f63105e3602447cf5d09663d7a446c12f091e10dc46684b3111a3d847ae810f0f9f18dc2c78575098e1a0423987cf0f9a1ffc40e8cfe911b10dc7b1482f8d0205dc3e9412f885610fc100888d105e005c085802321e215340978177111e224c7ad8bf11ed5223e7458bf11d0d04be100888d086e3a247ae8f6102ee125c097482f911e22341008437105e3a247ae8177021e3202417c8cd105e10dc21588ca919b10dc21f8f5e911f20bc21b842b087e125c4478f5f1197222c7ac488f886e3d72417c54f21e200542ae888d040210dc215843f02ee3a241508f5f1eb22fc47ae882f1ec504be2b68035054220e4134875720461cf439080b700ee002c097488d886e22346c08201086e0f9c7448f611eae15e42c78f6320121a043aa8751102a1ffc67c865c911b12a47b1488b89ea122a443c24105810cfe336833e91070a642f58fd320e1202e14380e514d11fb613490c68fd714e48a047e38c820b723eec4c317e212fa3e9c637021e47ba3e8c57d1fe91f2e10681cc8f13295449a478780862a9a3bfc5b7083a17aa3b6c4a3094238f23b5c9311246115c494467d83d60d9a042c6f7032e144c04243a18ce20b4418a435b8e120e8217cc6a724e50abe3848d0c83bb08541a0839e83b7015c2b8867c83b308f41ba869904fe07640ed81dd06b61e2417c41d986ea09fc34c82af0eda1dac3bf878703b20be23e4cf1b1bce10c479a47c78b8610523e2d13303f51f0e2b085530bf51f063ad8deb1bde10646f6475b8eb63dec20f8f788eb710c496247318e62288c1b889f88e630dec1b68a808d4b4afc173447788ee3dfa328d1f309a607ec08d8f9c8bcf15dc2b8857b1f6d171e87883e70a9e05a2299c2251fcd14be7fb839a8a370b3c18644fd8dc20d9a27dd14f039102fe01a81af017d11de1ca8d2888eb081c104889688e308f475042c98b7217aa0d8c1b11b7206cc6ea423f8b220bcc13085af0ffa1d6c3b8823f00160b22201c41908062e52237c499184643543db4461821e1274216c63708e9103633584ce880f242431841a5835206921f5c04125ed0f8e0b2820b03150f6e80392bf1fed0f460d584e709120f421e9c1ab07a31ab41b343b787d2475c1f842c5915e11744f141d78c2a0f8c22941958db21b5c8864117822e31a41e885e707a210342e383d30a660edc1f583b307b20f741ed888d15d2117c25d84bf0ca2142428e851f02522bf44c281950812055c8d141958a6622340eb84e71fc62a1c3738b49058a06521f5c3d107d10ede1e8840d0b8e0f4c2978533076e101c1f5846f111a2ba423f847d16921134229840909fa13d40f281f722be130a203c3b707a210342e3811707a614cc1ec83db111a2ba423e8569080e118456143d1881a171c1e9853307621cc41e8842d07b20f744468ae908fe) (ReplayFast.packedGroup 6 0x8dc15885fd0f85158e00a801d0156024c0c3856290d3116c577486780824572432d0eb24960942431c317055e20c2430c9e91771217e31c85750d6e16e432d881d1fc21dc4524485d81ca03a4309485b82ea1f4a02dc57f007e126402d4859896e496a42bd15505b921561a4868e90a710fc78c485182c2062a427ca27109b23fc26d8a2a909326a457d8af0908f01b45ce48458e061b2a0e5c7950395210e05785cf0515180e30185df1b591fa607480288f2f0cd487e474983d20e920cbc19706fa42bc3cb87e902f21d223cbc197215e1e5c830484188b622ba354cfa10a9a43cc82086a9014a013460080cb207e147c3e584b7175520fe2c085c30bf643242fb48198d421b222d9c0a1252916c625a90988a7b16cc29e85b0876300bc9114139876204e23fcc3b116351f461d88b188f870ec48bd478787621e1a1f5c3b107d5117e1d8845e8d8f0ec436341a58762069227dc3b109f5101e1d884068f3b0ec48074799876245423cac3b1229d199e1d886668e830ec488846f587624492360c3b1244d1afe1d88df08d330ec493a469587624a9a331c3b1169119861d88ba08cbf0ec47ce464d876246fa317c3b12259184e1d891888c0b0ec481845fd8762420a125c3b1049517d61d8915e8bbb0ec44844569876240b22b2c3b12025156e1d8903c8a6b0ec481c453387623f3a0b0c3b102c114c61d885fc80fb0ec403e4029876200a2207c3b10ad10eae2f483ab081e497228dcc090161127e1d8808713f20412240cecb04ba3a6a205c03b073318e48ed43978e0a18ba1c5c22704460cd44754387869a20c45d143578cd644ea1aac43318410cfe250849e86772ca45e543398c1e221a17bc0370fa10ac60b3851a855b18442054117822e312a069c3b10552034c86040118a620042155c565090108ae25a92fe843b00dc115420f872a235a101c26924f9077e10e864c83bb0c6c1cc417da13a41220aed2dd1cf9021625388328033034c1128019010a450c4364085844e08940428d3510fd056e0708fe2804b373c1488dc68033006404290ef0049031e3358b26804b089c11280851a6a21fc440836d10d90066436815b044e08940428d3501a609fc4298221004a00640ae837905220a5c43e905f018e371a0aeca67177d056e0428025003205740ad905f107e031c42782251b9e02dc433415b82ba089c11280851a6a056c432415d844e08940428d3502ba07740be887c83bb089c11280851a6a009400c81dd018e14d46e7415d844a05741b98ec083bb417c042415d83ba021406981df10b21814101836d10aa303417b83a306820cc4422885b062e2134428823d02ba198c1584203844a3b020efc227044a021469a905b02b621520eec0250032031c42b8373177d05f61138225010a34d40adc5331d8102160428221044a1f0c766408583ba089c112815b10ea02140ef837d06c6067c42740858bba21d40ad80850aca154c2b0855b02fa0d1c424417d86660884111827700e20c5c10383850f321d04113822110c205740be812905d9056e0ee8864810b077443280d310ba02140ee8565044e08842a985610446156c112887510c6077c37b8ea3186639d4760823d055a096443083970f9e1e743ca886902b60e1c103866110920cfc43941df97de21920adc0d30716089c11182251d463b0476d823d055a0aac1aa8861070e077c32f815a810b2254113822506c6067c42781dd010a0df443241ab8c7a20645fd408581a606ac042823d10b906ae4208860810b088c1108e67044e089474e8363033e0d9434a81ab069e0774432885d10d6213c18c85130406021435f86c1006e15f482a8c9c83bb089c11281dd1086083c3fc88750dea0cec1b2869506710cee42187f910ea1bd410781dd10c61a6419cc0d310ba08f4302838b04460bdc1ab8871108e169c33191b5182245f2107c5530ac2083c82d85f50c26089c11187cf06721fe4423886906761374438433b844e088c19d47f98aa61584107905b0bea1fe2421c5530ac2083c82d85f504420894766886e9083089c111822506ca0d8c36f916483bb077410747f98442089476646138442089476688608bbb088411382e686770cec5be4339844e088c19c453590a602d4420420f912a083c4368227044a0dfc1ba887f16e6215a107c20f10d90dae12d8d6e841f22541b58891004a006410780c7177d0dae2a985610c3a17742fa8f0c86af089c110834305cd0bde1138221068a0b9a17ac22704461f3c4758b7d073903ae77083511d8d034e43c80eb110a308c42f8c391122180c29a82270446089493091cf0576210c60286e70db21b8406981ed03ca184c1b5887b10fe0bd4933888085eb0e241138223044a1bf41048ee11d8e3aa41aa835705ea0bdc3fc4c39844608948174c2390f2088c112902f10f249841108223112230147344c21884e10fc6ff4c05908621e4075845b11092fde24684bc97df0dc443145338a66213c1b788628a670db41bc885281d703ac30c8532977f0884112879a835706ac5df45c7808e171a5f5c639228a19625f2c03d0af641a241dc36706c617341fd45438a8620ea5f0c5910ae609742d74bdb8afe413a549c76d1c6d1afe37b86bf072d10862108a931e4a106478a44219e463cbc2108f1297ab35346c4863d1b55127e25284951f451246250849f0922))) (q (q (ReplayFast.packedGroup 6 0x62636d86e90d12317c29d92130312126e34081f5a3362b3a089c1f502250fde3cb82dc831310fc62c8c3b00b2011c0f790cb09660f9c0c48cee82271b6c3748c3b087e316402c81ef0d12317c02390cb096614ec29b91c70dda14e431883f70fe621f46298713098e484c046923f255e169c08943f78db61ba402c8689112907d636d86e900b207bc34486ed211a18c444a41ef987601641f386db0a721ba462f868903ea342466b8d0703de340c1d8c6810ade131c0078ac683df30ec21f8c59181e12cc48881ee83eb1b6c374868918be14ec0fa86211a5a1a048c941f59876016436d86e90d121bb43148c5f07ce14e429d92af160e1a046778d2d160a34043f39247241606262638d1a822714e429b853b15ba2bdc22b83f719e1016602c811307622cd2089c05902260c5c0fa81e9032210fc62c86db0a721ba41dc8b550d1a1a144248189181e18ea1d8c05902260c5c0fa81e903221b6c29c86e916aa1a342d58848831301645aa8b430e2218dc386405982260c5c0fa81e90322126c13283b1087e316429c84e3091e05ec163805919a212e40c4892e80b3044c24d80592375138e3748113062e1b6c34686e280b718dc02d449b8762126c5c78b2302260c5c0fa81e9032210fc62c86db0a721ba43468bfd10922bec43f8685097241445ee449b87622c8c09484e3093649043bd8bfc89370ec4591811302f6138c3c68bdd005e04a45f68763021e126c2bb87350a821c5450d44e387622c8c017811302f60c5c0fa81e9032214345f684970d221cdc38e87db0baa138a089c11316551c361d88b23166a00fc484463b87622c8c24785ab166a00fc8e087a9102a1e8c3b887ad161a2c7425f846711d618e42ec8909002249522d5c3b1164615f4247843f18b212e42598b1d168600ec31b810f0c7611cc263874f18be0ff434085ab246518ee247843f18b214dc3eb87cd0e7e20747fd863b0f6d044e0898c6a831310fc62c84b31a362ff45e1810f098e00c40bb81330e1a1cdc38e88908227062421f8c590a6e21ac3a5818910d60b84094874315da0ec421f8c590a722bec42484b902aa1d241fc8bd117ba2f5c0898033186a41d42bd87a30f521dc43e688150596477c5ff84dd11c11d26435853915da212421f8c5909720b843a688750e9214e457d834d0a7214ec37481f5062a43141788c2b187e208c62948758a722bec12b82c7187521ae3a6874315da0ec40fa853903d2062c57d886b006215f443a8257203a1d5440a86590d02317a43ac3b10e861d34576853903ea07a40c58afb10d621e427b486b971e00bc0bb87630e7a20948258c5e9047131c4ba477b97a22e3c5ee81770bb11d36576874d087e3164607853903ea07a40c5884909661dec0bb8b988ef72e642ec8c3a8e9b4904615474395da0ec421f8c5903ea14e40f485370a8218d443f86390c6e1d0c0c5874d15f621240bb81110ef61234259810b123e21aa3bdc7430e9a05dc018877b18be09a4849474d8a7214dc3a64743887e316460782e118f90fe621f8c5917da303c5c7425b806248ca0c4c1e903ea096c094818916620ec45e988750062208c64783f90e3e3fc42868c97021e125c099450d887e316436d85390dd212cc28643f9806222443a183f910f309a462f48238afe126c64b924119421764636425b90462e7a088c03104b60442411c1f50db614e40f486e90322143421f8c59181e325c1d88bd30a6e12e46508c8f0c6e016c35781550a550ec61d88c2f165605ec41183b10dd21b6c3468c6b0d0a24ca419cfdd103d208e1d881f503d20642371c1f50a7207a4371471196aa2d0c24c8b348dc70644424457784be14dc29d817b0baa43d438f87231fe21eb434883c10aee2f045d891c708322eba1d8c82301f2095c1728c6b18be2cac02c81f50db614e40f486e903161a2457d86810e220ec2294c2f9081d07be21f8c590dc61b6c0f481ef0a6e14a2411c0f905ca07d40f481ef0a6e14ec0c59065131a471c8468b65039220cc6528b35197e06bc4114833931a42348328b650a7614dc8e382e5110e03e462f85710f1a21e42128cad167a06bc0bb883290f30b940fa81e903161b6c374868910f1263636d86e90d121b8c36d86c9087e316429b85250a56419417285390a6e26348f484be931b41940fa81e905ca062c36d85390dd214ec1f790c5062a43441a643bd821a0ef2484cb3520ea2d52475c5390a6e2cbc8f48b4291af02444244895811e024429d876b2316137490948918062015c12d807689c7138c38acbed098e1c52415c29b1055221e443803d00662c72443cba5005e2cd23b1cbed0ec62e3a3a4c6db0e9106ae1a881aa910b00f441943bd807a0ef243fc6370c7221fc5f644178b6e16e45f384171791220629c8537190a47a468b487fa4822f4243ec25d179921ee1938b3a90eb05dc0bc8b3090d321a456c45ab847616ac1318b228a2700ec973450d8d1a212221fc43f0a1207a40f7921d2452144a21fc875087e14dc5648ad10a1a2ae243cc539247d21d6284921c8a2710fc29b8ad11592144c4bb48718aba153c2fb443f887e21c4622443fa3c210fa439c5810bed016602b80590e2521c620d8c4c90df004c915486d8d022632435c6370c72330c9208c70887f14dc29d9041087e2e1421a8d06887f10cc21f8b74856346cc1208dfb046a) (ReplayFast.packedGroup 6 0x11e40b84b65934a0fca590c4e1164214f25acc3d91091293e0258ce08f031e045274a6b94d6397a5aacdbd1b8a108c6df4a4f8646293a5a8c4a70952128c7d348d18b063462338c6750ce2103a44bc8d1112d2d262a68b329687281415e4b3d8b8a103a59dc02302e10fee1fd8b378a9a410a48dc32312352cd61bf8920956f05ec55b4b31803649fa53ac1e703ee041a4b7c96f06e629d258ccb190d0e1a147cd4b2f84160722595d22d02692ca60cf8286806700cc2b880748d3b17ec34e840e96470b8c95b4b1d8b0618b258dc13f0cbd2c667bb86811ee52c4632f8106847f1a0c11f4b0d84e60fca582d06b198d2bee4fc86df1f5d0a1e051883b050d02b60568d0e95ef34d47f2874e95db1a0402c4ae794b20c8c4904add94ee0dd45554acb803207b40f2874103912b1e2cd8b6e956f05e46a44aad9c92362a52ec67702de15dc3264a5586524a8250dc23b01ee0624299853a93f31bfc36449098b0624224ebc04b236114a600c82370a512696026860f176a26924d4c1c5037e06224bac97506f60de44c149a58196338c067498d91de2a344394975953a0dfc4b5471f8e3e3fc4098464b8c1e2ed4020879d0726223c32581a3023a46541b3492f994e0de41bd8942924f17dc45385fa922305c40c4490f8b0217ea484ca8d0bed23be02680ca91d709dc4e848e184e2443a460c277112b21f41f848918ae232aa444c187030215da443c18703020622441c5910ae2442c5604881842a041243fc2fb243121f61999218906f015c2c8883685b3010403183fb0146155416c828690f3327c1b448758e0a1a2c318486b8aee032a16cc019005209540d182d91075219e3ca8188908f046401446bb8d6a1aec787483f80be470a41ad1b71e6520ce73e8ddd053a3c12411c65f016200a227fc45f09fd003601a873d0e5600323c4ca55121e1e22409c57d184d1fe62db90028a6f02b405485368fcf377473e82931d8d1f8e2dc88828fa3053c17447c588be1412080c5b702011e860828c09024e197a3c6c1a70c5f068c01440c9809205fc0c185770c5e03240dd83d48f030c6c1948a5c8ef714348cf47639bae3c4c20f8f108e9f08dc2fd4445888a1d367dc8f2908323c623a5d047012227a23a4d155257d1d0e09d814b01a51cbe19a872e8e770a140d391351fd11c562c087f88c5f00642bb80490c5e0322389c06b00ce0622388c269058d1c362b78fd0847f15bc11f46f18afe434a376c4b1058d1ba622b8a248dc715ec87346db89621e848338bf48d2b02ac0c445cb86661a52281c4130822172c281422d8af208b2008c011108d19e6008915c8ca3004443345638022158a325c0110f01190600888c08c7f004459b463b802218fa314c01116a104e600881388c0b00443e845f580221f122eac0110ca116ae00887e28aef004494d453b80223efa29cc01124d914de00890008a1b00445b8443f8022190220bc011124d100e008919887fb0044302411f8022047a1fcc0110be90fd6008913e87ab004484243cd802220d210dc011213d07ee0088c7e83f3004433c41e980221bc20c4c01103f5044e5c892e081f3029441f8d0e81af23bc4d289d680b315bc41986588023004406b80110226016407c8b7b16b103e62478011087e316429b88131731016662f8059022606240f4871280b3044c02c857118bd01660898c5f002203e41e683bb0f5220541fc8bfd0c6e4802008c0110fce47841fa8c4d022600f462f850d22e61e9c406857100b234b45c48acb0c421cea02ccc5f03f21a0400891e1189a044c01e8c5f0a1a45cc3d287ff0ae20ff42d492cf0c4218e44404011988a14e4089803d18be14348b987a7101a1e943ff857107fa00441d4805907aa16a42018713043609745fc84170bc6192c5fe44038a7201641ea86ed0db63134314850d0a762b9a1eacc4d022600f462f850d22e61e943ff87a30e1e0ff400886210b4e2fe45f08713088634b41ea92cf0012151c20140598a72016402286ed0db631343148113007a317c28691730f4e20343d287ff0ae20ff40088257075214ec63286210b6e178c2d480d10a96494c6358c3f0c96110c44445398022095c02c8c45109614e4089803d18be14348b987a9102a2ff443f904a8a733134089803d18be14348b987a30e1e0ff4008825d0e26110c1ea80090806151c089803d18be14348b987a9102a412c635450d8226313420c8c4502263134218842f23c21f9c5c24011822600f4626801118be15c48b98ac1078210648fc84b10fce34021e6cc4d0226106421785370a762fe48e38be682532ab4457401198d60f343d287ff025200440898c4d18be0ff48438b130d062f346328059008a30bc271c273212904a6089857b00b2494c2c48fd518bd00465888113096215ec3d488150f5a1cfc3d18771007a04a466e924118ee18e42ec801124aa4b3a1e6c11317021d5c3d5857f007a313482c8ac10da60f345c284190fce33f21e6c53b0a6e471c0898c4d058e1b4c25884191a0107e608984990ae2307c3d687a90e7e2054094c113096200f409483b9087e316429b84671ff61edc25f8cba83df00e483a41e9879a0ee41f44189a48a044e02c843f18b21b6c29c86e90a6e14ec61d83e7008e07bc8e390cb0966317c34481131a12335c6788d030d02131c55b4113831207e40f481130209)) (q (ReplayFast.packedGroup 6 0xe6c6fa80df24c218b41f485bb0e290776559839500ea28ac0ee44038a9615349328d1308060a321cac257156628ec12b8395069a01d447b90b900ea3a844f9823d13d5291e12b862d070e051251dc20d148e093431685bb041a43fc06f90b924ca344c2018c1491ef0c9418c88f683bb01d447f8a3313e6077411d823d217227aa482c94f06fa28ea04dc36f013523e6482837111f128ae9248a3493eb04fc0a8802891ab24141be88d49337266c7468e6704c23a4a4cdcc1f04ce096475b4997869a240e5dc82b691cf289c51984d9145521b60a5813b00512186026869a8f9f4b94508831913e90cae1958a11064a240a195c327065623ea3cdc99b11ce0c6c4cb464b8476093c10dc0f7043516b643087ce87870adc03ac62d10da01d41c3c58325110b662b78782854319bc9564075949a0b64150862d10da327c8ad80750b8a1d9459990b9134a0d9c1f682cd073501d616c8a75250a456c64f82a120b60064316886d0c3a03bc87f92d906d201d44ab820d0186031428685bb222a00a41f88a6507ca0fcc2c092a921e101d673a8d6f00ea15cc01889e90f063a8a16cc387054203f4316876505b242e21c3c07f054243fc5a083870542327c020905b0786333c4ab43c3870e2f9c03f808d0542299407d80fd0082416c00c886d018629843ca8189156620dc418879a870f4b6487f807f05422d0473a857305423c14532862d0c3a3a8c4d685910b5a1ff4387838718263c0458f83c31e050e1e73a85730c3a16b440287ab186201fc04682a101f603f400c886d07ce3bfc3258b9f007e470424780d68543040c526862d004a17142fd858107d218b42dd80250b8a17ec5328c9f181233cc043807f0f7e0a845c2905b003221b45598387184227a406f860512ae092e1b382850495308631690b9168e44c2150ca4d0c5a00942e285fb0ad6160477f8dd50c3a03bc1508f04983f3acc12e8f72982307ac058853295d31e542fa495986da0de44ac4a61818603145304a83a5ae0f921b0c36102420b72530c3910a6600a40c48121062929661f48adf0d1129060d283ca938f0bb48ce82dc8ccb271c18f8a5883b32ba45798a8314c2290433281d8922307e40ac43d587aa2442607c2cd24c505261f99161009a05224a0c9e10a222502089c1131f812d06316886d25da21945a08630981b00741f24c05803a0a92078c57101e20eea529cdf5081e19ce3398a5297ff274c47684dd1399220e30792f890c7379c74282931d9d1d6e6e98ef51df23bbc0a288831d410e1e316858110da218c1c390a1069a2ffc6e98145015e1d6c4e74bff8c5a21b41c390a121720a924b9cebb1b8d216e2108ab888cb375c73b82931d850c4e6b6831285432b042188464852b0a541508dd08887107422148378a6605841a6478384c620da2a8cbb9247d118e017885a8887110c23185511ab905261088149173116f62de809d08861e0c1e149659af20a7c6b745cd8b9a0a224abca7912ca255c1ba897291c7006401444498892238a14dcdcb053639ba5fecb6118c20a845e54bfb8cee05bc18982df0f9d11a62a58468903320642964bf99d7e3bec14c8eec97a7374c77d82a31dd920be417923b211101d673a8f0b1ade09a403a4a979cea3c2c1348d6e94db3c5c77385d91c711e76055828d0516068c307879c92cb0db41bd896490db448c5e9862d0b06023c53a915b250a012c82d822110da1dec5328a4d0bf616ec54685c510f20fcc8788793018608340aa80290b961f2c29d84b304f20b7c09347318e6229b41ba8a9694f30de41bf837314f12a261248a8896532ca45f148939bc60a8c7a0486d90aa30c45e98019011e18b4785810322b64a142c1804b149a0fc444983f30b7617ec3bd855d07ca101c36b84d3135621647878f090f9621b2449c2b31126083487d40759cea3c2c6b78f010ae600c403a4bef9cea3a8c7858e2b0a271644289464b9e0a39d477f8f03007e106444842d98c960b625f3cc1705222f2a3cdce7305223afa012c79b004a0a7414b8e6a970b47c45f34b019dda374c14e8e72951317bc2f8853517091fd63fa8e751baa0a847864a4b96022b8c54480d914952f4e047912317a643fc13d827722b64a143168a4d047603dc3bd85bb21b12fb638085f1080d2f9e60b918d16c12f763b184310832376a5ebc56d1e312f4e31691230eca023c5b24919a54609ea485c57925dd1e069218781121624623c0c781247901f607e807c97a305e40bd8d4495fb07c457e4bcda3021c5a5e4c5d1081d2f0e27b899108f613425e0d2850315291e03f9116920f241c5238a4a977f197c86d407d81f607e403e45b3809216ca5d8c6eb03e613525d7d28509a52eae0a1802897471b7c5d14ba58cce1a223ccc0c30f312e8e2e88670974314743194b9f808202941f58531023e134a260d1fb098118ae380862a973b0a942e284f30ac52e662bb80ce9677007459d4a4d8e02006c3184a3d8fe605724a8c951147a14645264b91882e0fba5c4c71304990e0e1c181e517112e3e199827a971313cc2aa853a970b19c40f44b8180ce094a5bed06507e5021601e808496f719b419b8fae8a731bfc29c4b7587360fa25b9cdc9058e37da4d9c31b13652dc610d825295cf1704353840e8fd71fac339840e95472b9c5554a5387be167a48dca5312362a8a5b7c649023e) (ReplayFast.packedGroup 6 0x1bdc2fc801b1096273c91f8a1d17720f9c91f8acd0f6220cc567876b0b4e137c78b8e811bc60ecc78546778cee0d3238acd19004919de37b893d0bf2212c1c8923f143a2ee433b816f07ce1c544df8ab9155218fc01292f3168e0a3238ad0b70e290ef60d783bc92133a9473b85131c59119625f82ed024a215c246440b88ca102a46ec2b7112e13dc91f80b912e512062408be88e2b24f402180930dea0b847fc460380321c522ccc0751211096e134825a88c7127423144fb88ae180a158c3330561133600c84fa8707166426642b5856a0e0a415c07516611d2e2ce874a8db700f436d47c389622f9239dd1cf0f851cbe25888dc8d4f00e44154565803215921d0c6a70741096612c8c2c81c7038c39d464582c61cba1b0c64506c1122e27a84b30a9a1054011854f0915220e045808311c51f962f885ef0032103a10dc23b04351f4e24e87d2801f15bc007464d8fca19323eece0f1c2a0a4c6dc46f780ea24f46668a650c5a212c03a893d00321bdc1f38047012646e402f81b900c61c5c68782a5156601d444a875b8eb62872240c46509021b4a37bc075127a1bdc897860d253e109430792990c5a1d8e42589288eb71f9c3b189cf09033aec14984808def2acc3ad862d109601d449e86f70c1e4a643ee46f791061d6c37b834d14ca18b44258075127a26bc15287dc935f2f341668b4291071bdc316884b00ea42dc97847dd884a24a23adc62d00ea24f4687860d037218c40498043032a1f7442446f794ca18b44258075127a00643ad804710ea024c0308063028a1bda3adc62d109601d449e875b225e1834441929f028a10944e7475b8c5a212c03a893d0c3a26bc3068883253e1d6c212868b004d26be316884b00ea24f4318870507d201940498043130210940138b011439260668787dd16b124a60128a1c912b13dc44b8e6910f711648cd889512511d8e73c8e6510f639ea260c4c1130110965ee87631e4610946ee49438fea287249ec01520f924ee4828a108f9f1f3c4d7491b81da06221dac0412456024a195c32b0769246615b8df524bd24365a88af491ff39e473d8e651cfa21ee2de8e6a864321ec52883211535158e05385628e871d0c57e48f9897e130c28f848c88173c6c76e8e77081638b247ac3110fca14ca46ac5070a0a12cc296451b8052197c28d489589ba2b6a432c8651bca43e46ee486590ca3c4c21e8f3290cb10dc2188f18904712cc24446f58fca1bd23f5c90d12350c764ec831d13811bde27b89912372134c1f09010824304840c4425981ee09645e546bd92e20c844a946679d46098478545199dea3bbc2188dd28a2f146428b46658cca248231dc9b311e914664da837d06de26f228bc943127624f2260c5170a322bca1e1d15b06d10e8616a8364870b1bdc35e8384872b130417641978a62134a0a4c1491a72108c6a04149887a10946d040ff823e18ea03ac149149a2acc0cb90b901be498407f80750c5a13bc2dd8715072a09044d14395832e01d41e1925f07e6023c1ca42af91fe28cc1948a0c832f1fac5328667047603dc1118ab307420abc411808f0492091c942827b0206246402582cf0b9619b42bb81fd032d208e31686671046040c2dd8864904718b433385bb221d1fae333862d047603dc3f5808f250a040c8ad85bb0ef609523f5c5bb049d199e1d087fb0ccd1efe380823b01ee088c54441e98fd607a21d0c3a10cce09c40818b650742119e1388894829302349428a750f7e052431643a187420d1c333440391f223ea1d0c823149a100c07f8075250a0e840fe8215041a268c1a4819794ca01d447f80750786497c8c284d308ce283450e8a35129628bc28c81968743100c0818a75250a456c083857701ba0e8413b82df0d7e0b94093810322b6012c06787cb13560fca201c40310470ccc3334105872204143cec6051731199e07f8075134511a63338b268807023c1d0cab320b60d321b5ce7506d63a8a0eeca2b141903fe3ce81dd0422095c1d08823022603fc20191c902c63f3417183108807095c3ce81dd042211a487f860f01be44748218bb50096100a234c24f08d20932411c1dd066a07743ce882301be436a201c403019d208e1d08257047603dc0ee82110f3a456c5c443a18f3a095c1d090a281ff423407f9095009e353a3cec08d03b90c4e38982508497383c12e8e1083bb2934125860f0f3a040c942860b03ba095c43286e70626428a3cec24b0db2077493b824b0c1e095c97c860d0c161824316801913fa17ea336c0c3018a00a21d0c62d211a040a125c257049618b4081908d21460fc41f989a513d1092e31685bb0032327c31681dd04ae021c1d0910f21fe2a343ce824b111e095c88790ff0c5a077464f8087151a1e74125801900fe0e4406f86050cda249c2b3862d0b0233cc411483d91aa23ea411ca6500ea0f0c5a6842114390e8631689f30cda44bc043807f14ca07741c8807513fa28ec6798c0907422d1c18a840f107a0b3c2e1882293fb19b4043807f14ca07741c8807513fa28ee07e80fb14c22e640b782b693fb18b42c0854d04ae291c42590b9010e01fc03a8a6503ba33cc6048b47062a0a2417082cf198e00a432f80b1238e0fa41f289ad137e459c4fe49f38cda01d43d882b68cdb07743368bba83bb416c0ee8075141927ae0b6879883bb29340ee4395a172))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c530832b109600aa192c3250632244a015c02b06572194006402b8dee003404384250bf20cac28c80af00550cae2fc84250a32343c3e38595054a00ae012832b16f600aa2cac79b22ea0b3496d4431962a1db20b4c1691091102e1e98ce6810f021c0068865084a170c2058aa71101102e043800d10ca109449e87c7068a1bdc2fc90ef0e061a842ca86cb0a3a42a2043c00d0c760034432840b0b5a1e8437b85f900361bfc170807f181229fc1f48087164e2d0c8988adf07b20094426800d086224244d147a18b5a102c37b800d0bf2006c37f8871066e109434480870cd6232c421802508ca213a205c00d10ca212c4bd893d0b5a0cdc00686f710ca109468787c70f36102c021809300ca017c22985f90db24ac485d90a88817109443283370cf621c42fc88430d5e215c4df840b0f9210c486b87dc8f372d5c8c74677803618a22d6c5ad001a18ee425886488632f646e384311cf916b600688650c760d3400686f70bf219dc170801b181210948bf85c3154e159c7f480250b5a0ada33bc5f900360e4497988cb0cee1e6c89b46778bf20e4442180250cee1e6e17682ff0c5118ee006863b10c919de4df84c3036207444a4463b869a24f44bd80190c7600a403280631772237231dc00d008624f42cac3e9130210922a8c02524bd0c7e31d866480570c7c3cd400d801a1a3c015800d139e15442ca90650289165602380630cee024a0f7cefb1ba63bd477c8ef1131239ca078c1ef04c203c20f7ce391e8605e453640f19d3e3a9470887c31d6100ae0f7800d00561bdc1f4806501e2165402291c5012516563d085950d0e1a3c8e2918a81e3003401580f083df003434781ee89031dac95083250fe507be006802b0dee2a2448040f195123bec7778ef51df212040f786210a8a03c2480c02715a623ee77d8ef50c423be247bd18f0bd10c7e47b89ef063e23ea47fd30701251d8e4618ab108b62b3231fc48f04010ef67a08e3b1d06144c757400d80561d8c01586f711fe011417282df01a215ac1f4863f0cf60ecc4db834500561bdc0328093137e30241de8cc71dae27e41b38957141e00347e1882523a923fe3fa85950f421d6c3108a3091fb18843dec9dd1d051e8641a8a0c8edb339c1e98c248257137c47e8945136604ac71c463f805618fc3b1d06512851cb637386e10c92198a006c7ab0776375c71681af00190ef66f38e3d1dd60ef478d463f8c7e1cb402282e505be00641f480650126417c6048cf3042a220466387630f411cb601589428c7f0d3431f82e505be28ec01582f113761bdc396463f80561fd437b863e8eb73a0c5f48f188e5b26dc3108acc8c7f137c2ca45f3946e28b44804595990623b223ec47d09fd0dc64dc89c106e2276a0f7cdd31dfa3bbc24081ee85270a4c2ca44818f7a3bf21d9ceff1e1e38ac65b8eda87332c9c2f94293894a128478a421d92ba260c1b8896a83f71db454984a91e7d025e7558f3b04ba39fa043c33700c62b1c0fd90a1164e152c7e5402b87661a3c1d989bd0dfe2dec240802b00fe006c4658087044a1714421815b174a160452c4087876626f45bd84810056021c03f80ef109608741f389cf0b0219ec14985610b86025c4d788ff0a3643c417085731d760974085848f17de324470842938dfe00645d240978b02170c4d788ff21e23aec12e848f006e3ac474f8e9b05260e62015c3b3137a2dec24086ff0d5e212c33d86f7003200ac2e291f1173a45e404b85811749025e04b88411066283204bcd531cd224244d680971b8e3a1456090d70f52383c40a82e112521952015c019076626f45bd84810dfe212c33d802b0c7e16045d285c30eb518fe1d9867b00560fa2240c6ff23a2018c56390a10fee18fc2a58926843b291c52684811bae39dc76189b5043912065ed84811b8e39ac01c8ac10f5a1cb40128bce921326d478b409793fa2fa2015c06507ce024c526802b008600944e4890917b612041df8dc71cd6383c3d68097035e301a3b1c7630cbd26de4db8f04947728ec7854763955e06c44bb43b387661d8c82f89bc9513300c77c86811df9298637b8a608ec71bdc1d9876314c34a742fc4a4d9bc63a0470288ec948f1f9c5064a3b9bc638e40d789d59e2e3b9c7a186db1c7121064f1884113a928be3318452945717f41604a219bae00d47164a0d9cfa2fa478946d39cea1b4c77f49fd853a3aea4f9c7e713a739a44d1476387660cc43b1884b07661bdc49e8c150bf21a8c38181fb143a20cc4e789d3135a378c14e8e80936f377471981af136d274e8c589cf0b4e2b324e6ca8d2202006c2f949cb859a0d9c36f8b46939339d45f48efe937b1bdc2fc49b79e263b8479a86db1c6526d6752825d1ced23ce55e89cb0b4e2aea476cf1717d23a0233bccf311e648fa1d9c84b07650afe8e880630fee037c15f43b391da19dc37b83b3136a05144e749b5a3a2018c3fb90a101be152c68c82be87670ecc476c9b520ca26d4023809300be018c03086770dee05144db883113a2274c47688ab1dea137422d89cd220a27224dbc0470126018c54a8bfe936b19dc0138eef109639cc5808be8935f3c7c75689af1e6126ce78b8b391d0126be76585bd1e4d25ee00b90a692f325ec4bc85a7136d05f64f4859d02f915461f38550925318e47384677869a0ecc33b44df943e26742d38a208767) (ReplayFast.packedGroup 6 0x3407d83e720ca03f40208bb90d4e0c2c014811d11e90c2e03a80a309ee0adc957928d02ba2ea431091aa851b04041c6800d076a03ec07e807f00820c2c010c0210fed040600683b501f6009c1f38345020201d48328145051a20c477c8ef51de23a841ce832b1df50e763108b1311e21ff426283ce865703e422787f2851b2ee4832814509ed040611183450c7600341da80fb01fa01fc03a80270082419419588310fee0afc8508ef91ce61e6c05185550b1215cc014898d051a3e8408f811d1df60d3c7798ef702023b62195c00d076a03ec01383e7044601fc02083450c761814600844f1772419403a80cf01460cac15b815d09022ea2195c0750b020cac2fb4345868a009c1f3834d177200341da80fd00fe01041ce834d17720e440678b990142028c17e836320ca13dc3c989ac873b0d341c8800d01f601041ce8604868b0d341c8800d076a03ec07e807f00820c2e11183010f390c163738ba285eb0d1491f402785ea158403f8027060a4714418830a872703ec07e839307fa10ea185c00d01f603f46168eef07fa0afc00c800d01fa03ec61681f907fa3bd477c8075008219b41f581591de6123c20c85ad09be42345fc42f58ac20c148e2830505ea00342b080fd01f60e44182807f00ea010430284110ac2003402080fd01f6009c1c881f900fe00a42bb83eb060a297484682e706161b1a182c027001a158407d80fd00fe01d402082e505c20064182834d071a008482f83a507fa07e43fb86d70daa1b64336802907d605642bb8b3b16de17e4339858717910c16013801905ca00342b080fb01fa01fc03a804107220ff40fc802907d615dc0b783050d8e11142f946c78d8e108491f4121807a4392013c561004e04848e2412b823a00a2090c561001a01fc013838d0042417c19880fd0d4e0484944854d05be006407d8075008204ac011811f187a156c0d6819b13aa1d6c22284150a3e2122095c38d001a03f403f80410cda00a41f58b991676111437b84bf0e8a2ae2090c0190fee003407d80fd008204840118c3d023a156c5948ecd056d048600c800d00ea0104336802907d6028c222812a823b0474090475b8e8a12fc47946f789960fa2353c0750bf1009e2b0807f001a01d435386f7004d1c0e4a6896f141d009e3818019001a010461e80cf07d6028c22280271df22fe426f4703a11a0bba208c63b001a010461e8b9914ce0fac0b784450822009c47d46f78ac201fc353800d01fa01d437b45f39d9a23b43ad8a0d0c4217ca37bc019069a0e440068041187a033c5cc83eb0142028c17e816f06c61bdc22287030c3625e47a082991d951c0e7828fc5082104ae766812a8def423417646c780ea19dc2fc410584460c0408246a7801a03ec07e804101861a9c31d801900521e540c4811d05d11a9e1a6839100321812321c6730a6918ee1c88831185916b60a282c71ce516567158eff1e1e1b6c76d4561801a010447f43b5876a003221ecb5514d610ac21e8e4c888f15cc223451b97e21574445443b857e33aa208c925158a137456943ff87fe375c4298f1487ff0ffc21c843b1bc90ffe79e843d1bc10ef63538ebe847b288401e80391b71021e7898e7d1e6a3a64719406184ba3ac2015cb270bf1003601590650822018400680870a3608f40578a7d13461a3c19b82bf1cd225cc21b87bd1e8108f6208802b07ce0184679807b010e146c02383bd21e2153411e918f08250ef6030807f082200ac1f3800d010e146c33d80470d1e0cdc67a83ff0bd2104c53e82bf0ac2268c0148e6902860ef421b89728a37021c0f7800c8823146c0068087082207ba28dd06500551046030808700560f9c00686f7082233cc1aa8a7d056e28c426a89f30dce115c3d88a2488230184043802b07ce0d5453e8903057d0d5647b884280c31bdc0158047001a0f9c043809300c6017c030906503de33d422985e9073229f44e9423d8a9a0f141458a7d109d07be0f7823d06aa379211ec437083a376a0f7cddd1e4610ac79940618056011c049805f00c6018449e8019010e0f9c00686f70a3608f483283b7028a07bc27b91050d8e2a542688411106212cc84589410c8508f6006802b07ce1bdc043804701260184031805f0a3625ec49e906504790d5620f8f28847b08f488288dc847b0edc00c8895178a1b1c5dc84d109aa28ac208834d09661b5c36f8643108a43441aa895112823abc11e8a5a8a3716141e28fff13222124734910523361dac22e92ba810f00ac83280868733231496088ce868b225c22e92ae86571554546910e810f00ac1f386f70b020cac679807f010e1a3c0238d190bee27342aa85610b86443c28d814517850cae01580470126017c03183e70b02021c37b814524f23464229884113e5021e01583e70b020edc02386f7010e0cac03f839918120d1433d85810bf234642fb908f0ac2170c28d8143198e1e4c5f74399866e1fdc5638a8d07310cae015800d0dee011c04383e70b0233d4049805f08a6018c68c8025134639a44628a30810f1bdc04391eb00560f9c04386f7001a160459883ff069a2ee468c85f70b86265c27b92af0fce0cac22b85a715c5021e015800d07ce16041db80470dee024c030806300be16542c085f90bee021c34f8845096613422cac581069a2ee4043432b9bc6107c7934087a4f2114c44a402b8656)) (q (ReplayFast.packedGroup 6 0x442476c49709523e5a471d0a3058a048e7198f351cfa3cc40918ea891bb107c2de48d98202312238fc1770e3d21166ba80f31bc1121e7eb8de28343121c0d08844823f3cbc791811f1bb9235678586811e1d13b60da84ec88eb2b3423a8a908e630d24398487b8f92114a11ec48f10f502864df85d9014208f222fc1a508bd234e89b91a0919f064c95981968bb33c5c71c8f430bb23b9a1f5c019167e0faa462c4a5186d023e04788bd811a0032319ca410c65189e25d862709190b6e2b282db0f39016e79a8f1300b63cb2288cad10a222c0a313d2b9098511d623a86269157055442448a3884a283238fc71f00ed226e29d82768f3b034c15d4395872a44243ce489582a22ba2248c49103d1224663385d91851222e82382c091031a0432a43d7898a0f5a43ec451020121ee17686bf0e89215e43e89e890a706bc6e6484d889e113407492ec908b426424385570f892106389830112350cf612a833d04a108f611e8f0f1e163bfc65a8eda906307b40f281c88fef39f479882691ae51fa60698fe888ab27a4126862500ce11523eec8d308ba2c223e4c0e50fd11f0e8ec83b28f7b019c22947b188a603943e347a1823a16aa3ced21b05d9167e36c859e8dab1b5c5db41c38daa134a0dec1c3037a0622298c0b10a61190e34092e889231b84321433f89220cfa3b1c16509a61d2636b87488eb70d34249cff710910cfe19f8fa709263ed2280c1a10a010b0e00c83a106c617f416144c189822ae237dc0130df51d2636f86e703d11cc61a5800c8e0f262c451845b12fd1b5636f86e70dd607a21e5c5c307951b1e19a800c8d7f1d248fd46bd8f8e149c89b4507819a05440e0886a88bf117c28346958a8e178a344c27921190c8631b8058863b0c8418e432792b228044b343198d7a0c9c18c895483bb1a240ee40b7916a02dc4a546898d122a941bf896c8d130dec1bc898e8ccb178432d465d8022062405380288caf375478280f31add18ee05386948b8f18ec2e388d88c770de459a462f8d0615bc231427f948a09fc5424605855a303218dca6306362a6a191c323065229422f9ca07063627c22e8ca35154a0db454545c786f6239205cc0b9127e02d445545ad9e1e3c3435a8f088b4f35cc73e8f310e223c4a218c0af0861083e107895311b20c8c4b8459b8c1a4b5a2cac1f1182115861ee82ad0d7d156e1bf83791545150e05481888a831cc466a43bf877e150c44841298252273a297c2790901106620c892106ea245228bc2e717160bba289c28d152113ee307873a89f3013c84a43f588563df2192ca5707ea159a18fc665064a0c7a240c68f09020e9a27bc165177249ac12942c5858a273a26dc1e52155127e0a7925a89032df4089443b9cfa35cc1328ef4817302ec05c889a88532f4483d41f983f248fa20cc37b06da245a20bcf191dfe0a8c6eb441193d20fc2206ce291dde3bf42ec8ed8858707b416143cf823a0b721dac5df12450ece32e85410cad0e9e54489e4874b055c5d543a389f62b8a1cec66302b50e4e7fb839b099e13442cd8d12868b037c279430b8cc6113215fc36506ce0a1431740a18a2e258418585a7014229dc1bb8aaa843b0afc10e8a9d06ee29c2195d0c30d950c2e28b89610b4e4b1a15fc21d06fa0dbc542428d953222f20fcc87b112d076674785131d69059e58488d308b62b920acc45715b1048e3408512823f10a491f410995722b0c26d892281fb25d45148a0b06fa2522050d2c712e101fe0da81af1ca100ae16882ec804f11446204021834a141a006c00d00420ed407e870700421a3c05083e7001a0ed407d80fd00fe00840208027066e00648e981f90cda056425b840d03b1009e05080210cf6419401380f7172e316c2898bca804f008419b83e7076a003407d80fd00fe01d4013804119ea3b5c0848b991802033c533816703d6028c335802b164e174446a85c7078a294a084c01920ca048a050c0210d1e042408f801900420cdc00683b501fa010405081d9a44a059a050ced701f603f403f80410cd62c9c34486dd03f22e7c0148159014215dc88f86f71729047e0108109076a0034013811f0cf60b7c1d98cf51dae232c1fd83650f25047e00680b31836008419b8109076a03f4020811f02cf033c59d8b98823f03f403a80410cd626fc0598c1b019e2e6401580a3014a1bdc22284bf1d9a285a084c021076a003407d80fd00fe009c02080c302ce0884336868f04421e54846828d035a0c5c19b82df021216540cd81050ab6047c3a28ab9088a2c5427c883b13f20dc40ec884e82cf003402083b500fe030c0b3828d827e238a0b3c00d076a03f407d807f0166306c00c8123851a19b2084d22502aa130c1f484bf037e006420b4105986e2e5c63386db185104061cc8762812714bc4f4402780421a3c006804100c6024c010802707d2419407d80fd23a2088c08287f7057e0e4c051828d0051009e07d80fd00c64744020839b13d2009c18081670d16127a013c9e9044615dc0c48123005100860108027020200341da80fb01fa01fc1f380410032419482f830b00ea0422185c38d0cda04fc146c11d05d904262fc90651802033c22780a3021228f44d141098bf239a408488fd1e824a34793841d143904262fc8a31251a04243de4021804e088c080838d001a0ed407e807f051a0e9c1d186d70042) (ReplayFast.packedGroup 6 0xfcc1f48065034e0e563808343930a18c20d3c3f3034e08760c2800c834f0fcc1c18343069a0224040818710960bb41c1861b0b7613bc1ca821d0046499416e8327034e21e210ec01900520b4c092821c86870fcc1a1800c8c37061c0598c1b124d03664ce89951332267c06c89a082af004c00f8156845f39f46ee8f351dea3c742be80370d0a08bc3a887ff190e3cc22ffd0071091172610484ec8b3f3cc473e82671de9165636b859e8ab7039483f454384ce39d2298c1f91e5d14468ff89128a1705dc6b742098a2225dc4c7850f130d03d6104873301e908763a284bf098208742968f088a0b2c2c32b44f9918e116456c44ed908a3cba268c0a709a1139e390800b00ed02c641880b0893f15cc58b85ae8927142c28a8b0288eb1dec43741ab852206aa1f5cfdf07d50ac600c82b088df0a6442f40e981d2456222fcb8517f90ad60f682b48573172415c438386661b1a1aec227108d08961128b3c864f47c45ce43118446286a16bc57b17d50afe3338eec852f2fb4316426385aa0afa115c30b089e0b5c3e4420f90d2231a0d0c1a10a9e42620dac70706fe2c620d4cae7232d064e23b816f8ab6083a0abc3dd10f5053e7828ddd036a3cba05bc0b71e09050651888b508b6289205bcddd052e3b1a053c1eb03e214c2043c153028200a2013c5f910e2009c05380870b02419468c849f05de0bb419a891b11fe00944818f311e6a3c146ee8e330d0206bc4a74087804e029c1f9884b010e053c8ff8a892316233477a8f311cfa099c4ec4087909617e45e3887105de0bb419a86cd0246021c08091f10f362e72053c34724de02440c7925b07e5009e438801904c6009c27c89130b02014492d85f71a3205540a185c3019a198c01281011145016e02d8e7c804f17e47008263178e0064013858320de08d42e18157019a029c92d86fb03264acc22f86bd2341029e131802702ae03342c182e31a322bdc83785c305ca08d45e388710bf200640a18663020202dc0b781a9014e08ac89b8781064e3dc2053c0cd0d5e029a05bc0190bf221c42e182630286198c08080cd1a3243dc25b86d515c20c443f580b6835305bc23b87c1143905be8038c4082af160c83785c305ca08d42fc86af10e200640aa813f16a6496c33190ad0202124c05381c7067e216a053c7eb08dd009e2a180cd04c617e400c80270daa029c2c0805124b612dc2fb8d190b86009447e82b6816f3dc46f78f7d1f0613b47c040a7804e150c06682630032029c37d819311a617e42e187c707e6010c3c38632814f17e401386d50a86085c066825704c6055c0a184bb016e05bc01291f107d20fcc0328883014e02ac2fa86f7031105be5e388710bf200642e5816f091a1a840d485050812310205bc48f019a02da013c543019a098c00c924d004e1bec0c9852724be0d740128c1509ce1e1c1f9435da49a343c5ac83e8804f098c9268543042e03342fc85d3091e055c0a184b50b2a009c1ae831705c2249401288e30862114439d8425020217fc23a435d8bf21b0c131924d10e200645ef82e70a2e00942e2835d07d20fcc032865d0ad205c41c18628804f2f1c1998ff705ce0b3430d8025004e44c230dc567004916560668257016f240c5b980b71439150e13185f902a2055409f925b0a864bf492f85950c360b844929271140a00944ef84212341186e5e388710bf20b9c86183e907e601942b491828b2b17e436a815502de21222a1c26302aa496c2fc8521038e497c01285432341141e193861a86231654188416f8bf20e441998921252605bc89885070049238e2e292872261150e673842484c7098c2a1906510960fca2b0c00d07e5150e17682630a8600341f8904511c50e568d489c684c7150c1ca892904da0b7c1398201091e158408082628ac3150c4948273072a160493c8d190bee170c16f8af707e215841ec8fe3169620c417a88f292530e542c08d190a860ccc2fc887105da23fc48d80251206228e50e80b71bb90e562a18b0d0a8624941ca91790202048a1cac5f910e2150c19982ed010e0fcc0458ce107d244c442189bf05a6228c212810115720f6495e8394810f246c0128903010d249613883f292372d2c066914905b9228e41988a291ff0bb48a482dd11fe2d2c878852303a1240e4928a1c8a870bbc2a1884b0901150e17785430402123c12b85830bee170c2fc86af10e2006448189b107ce0c2c0808a891e623bd479a8ea91236480c1d9490388522a2449945438bf21abc544918b120511be7c08f891efa3dec2378dee89e72be442142b9857213ca1e5c3cb0a861f1a493c181011221aa492c8b508ba28c2490c241152918a686e862892371a0c38645fd81a617f47f440eb81d63c1248bc089122b0204014491387d20fcc03290b4920738cc79a8ef51e261a1486b4901a19a0eca360cf850d0a1a1c7d9467195ce0da21d7c0f3075d157e0b186710d81038e16e80e304a914462af851091ff005c02892ca91fb065c75c84d28163067405848fb89b22b0a0e1c49103e647f40e147198e323cb247bcf930d023e5247ac023024e11fc20a48f39dc23cc47198f351e0a37747638351035e1a044b142639dc23cc47548f351ae618e42c8826315d911561cd8b5f08a9213622889e91099198e3e486631fc523c679a86b91e5d04467198f351ae639f4754857d02ee))) (q (q (ReplayFast.packedGroup 6 0x15a4392c01b0e4a147404780750e5212e4081908d2422428c0ad81118fe60442394c08f07e51c96047871d94ea038a38bc895122111262e188728257089c63d80af02550fd622483f48daf1e3484743f59f0e0fd46f7424f8dbe1b5c10d824e8b2718dc2c9470b8f62471a371c749099d1b3634e86cb0bf51a762e0869c8d2b12c437144a3894606cc09842658afa00c4132901c8c3f18842b686b508661a5430f42a587061b320dbc743058104b60db916081830da41524073805e03cc06087290e4a3fc438e8073025913d627a8ce6810b05dc04246f7838a26a40c086788d47222449e467d9fe604c22e2c27301c515a604686228a67181c1a887610f220e0228bc099174e451c89c43db87b6212228ac7c9220d126e2998516884f414c31542dd8052091c16e43bd9cc2126c72884271c990d7e72084231c7d0b6e77d8dd3077a3bba0e7c01913d6073a089c257001a044a161c51705ce0b4c1af856884c709ec24041a380ea1452011c5830046297c5a1402380460114297858305be0da416140238b060b6c2e280230c1e17da011c58305b6171484a873b0346008c53f874e8487160c00c908d00961bdc33e888f0b8a028c35182431766032a121c243048a098c20746f78096160c37b8bb50bf201d406546f78c1e49fa33ec04b0b0619f45a58a5f0fd119be0b9800c8c6718e40868b2a8c47003424045e3811a448c2d9c00d0205161e046800d020d0a0e2dc82828a9315d43ba87770ee220342a4881d0bc613062d0865488db023c88a43df84e208721b4c36911a2419403a81a686d3160c68c826d0b8a1c5c92c81ed193e24e2195d2190f7a0952076c32b05d9017e02f80ec824f049c6bb424f8606093a150c0cd02aa07f68b081a6824f05dc71c40e38206038c00c81fd041a049a0fec0e300920ccc0fe80750bf2006c1728075178e09dc534928283fb038c2d982e505c20064024808d250a09dc0938475041a44a40678c3d01460d8c86f846707e244042fe91750541049e0249285020e2c6c5cc40c7a4be031c42740fd8bee170c1ce40e3824e0ccc0fe80fd01c601d41068b0506d20fcc291820d1f7a152c67183de86d3066c8bb86cf10e20b72071c10303fa049c1b4919f187a01d45e38871066609dc0718255131a24921b4c0fd003607f419986cf233e30f486186c90dae0fc41f98c0110c201340ad80cf01460da48fd82dd0aae2ebc1f2437f86f24a8207ec12706660d241a081fd01fa2302192c46d15560dfc4b840fd80ea17e413b810322b6338c385824504860c942c3852d03f6130407e8f088b0f338c0818c3d250a0fc41f983c70d8e0f9433780e2864b114484e86191802161c1924551811a01d43399103056d01b6036817083fb049c17641db896643c2011c02305a63052093c22904da040c059804b024e174c2c1834105be20ac465915b250a20ec0ed850d21f6056c5cc81fd0f2601d40778f051d4635bc7878f0b1c5619cc950802f05b2188c153450d80ea1f2c29185f886df0dbc286895b06da25a2286c37306f229ba0edc1032516049e081826d0442095c1a082df22b64a142a8883b0c66076c09380ef0f261d8a093c7cb0a1a12cc093866c83b7123c8ad828701de076c3b1463384022c322a8c26d01be232c90286e112710fbe26583ee83b718cc37b855103b613ea3b1cf051d4635bc7878f0b1c563f1401782d88d771ae435d8f448e673cf435b8f3e87633c1c7868f011e160ec4787470793ee284a382c5750ada3d0a232c8190a4d0f7e8ad889a84230f7c50e415f82be2bfa046c08d0032040c108804902762efa108c21117810f7e1ef8a268293052423246fb93fe2c1a37bcecb1e863b9c78b8f411c7212c423746e980962e62363c22300de00a2338c0190ce114ee11d80f71f9a271429d436f9412251c1b789fa831b25dc813898a82c305840c644fb89f635e22f3c5e717ae3eac2ba8fa885373f9414d46bd91c6472a350d1ab1df5189e29586268b2f15ec805446d920a0dec1bc8992874315bc23641ab8b7206aa14dc3a1081d0a562cb829b052a165a339ca1d0ccf1ba4518465d9e320b1c74146339e363b0c76e846f1e31154674f8eaf1d6211bc74d4315803214cc42083148a2b069c31644fb9ac235bc6bd846f1ad5126e21c84231cb511966cd8d95085634da0d3c1a70a2a054e1f981a704ae09c413981530c3a0d2424d8a65193e022c04180910032119414989bf05c2233c0e38795027e0d9c27d91310aa11446305867288cb131428884650d022c8224dc61d02a6069c1f9827304e2095c24783e907b218cc24782570692144424d84648caf382c74046339e623aa47898e7d0b222f6c8858c1c8a233a041638f1688cb3c6c1638e8482a7069c1a483f302a6235c0d34153834e0d240a9439591c600920a9c1a707e6020c0a983e9072a009a0a9c1a707e6020c0a983e90bf20d0e382834282a717e40d3833307e6020c1f4898504e609c404882b70b7613bc91f888b02a61194288802482a7054c42184248c5303340e2886a8c3715c41dd4153819a2d2c670815311f115868ba81008a2b0d240134511803203344378a83010d0f7e28a8a34834f069c1a58560857b2f1c64a41c3a17a2e0415e41a7804e0fcc1c18b75109614441f481a70be217bc380801905da186c1ef81c324d21bbc3b1800c8c37) (ReplayFast.packedGroup 6 0x26ac10cce090866380a054c3ef1c0610cc70480a91c0e06ae24584b321e2005400b851a815338340548dc304520fbc2e9846109d6339c14a84fd043102a670184331c120fbc7068051097243dc2458e07015237a42bc8df30d6e06ac6e8876d0bd2463c1f38d3f0922476481041ab8af206aa054c5531c0608a41f781191be60a7c28780a9015e00a41ee83548153174c1f78e03086638242a6855305c2143c08c80a909364b4c2968465011a1c04481449b8aa6153c5bf8147037a126c063852489374554204849a8a1f19cc03a82dc815302a43e4841289fb15e423e44e78076204c8f184e70ead0fbe1f7841d1e6113560868639245d12ee2918521257d12d608686390ebd12ae08792370fdd0fbe1f78fac892312543db44618aea18dc24e84610fae1f343ac881d0cca086223ec755102a1d5c01d863711be164a1f7c41d1e4d01f60c8807c864f0fbc193445788ae43aa1c5c38b0abd11a667083ef80ea0fba1dfc3b9088908ae2b683be844f089c1154459841a1e6220cc0190bf9100e2b7888087fb171c41e428b8c760a2a0a9c60900ea243c0a940b98172252c82688a882b30564577439d80ea21c41ce867287df023c89e8d1887ab2954567439d8b0211241ce43cd9dda150c78543998b022dda1c7c08d0b650dc613485730b5d0c7e8bc859d231d0bae1c182ea861f458407e85f885b3095c832429381e62472056c0ad0d8609fc1f9808300ea069c380829304ea0b9c11d821b01ee1f9421f92b50c1e4a5a149c27f052612fc38080190be20b8c3308630852702b428e827f07e617bc03a85f1034e12d417782e904de49a428891e8815b09fc25d8075034e49bc056427f823e49340fcd2fd2149072e0fa82dd036b195c3408862823f0f1c2f88701023e076c64f86ca823f047c2f780190be211a493785ef0be201d4380801920ba101c31888a7235a1bbc23382df0ed2048c37181f8823f49bc1e385f1036a076c056c5ef0be201d400c8469025a1c0482e8407151202b48e381f508f2047a0dac5ef0be201d400c84690e0212f4291835b05d241742038a8903ea0b548598f04828303cc16c412d88b201d4066812d02aa01d40668523098504b603a804d028221ac0668523025a2d9a0a0c075019a03e45a985ef0be2148c5a5870103c607040a0855721622fda0b3d1cd0395050600c86cc815b155c81a80ad08f9039e07380cc81ff2da40b39191036a0502073c1bb05c6039c41d828705ca071c07f86cf02aa0804845829306762a1454e8a2906da09fa073c19105ca06ec0e08147061e08dc09f815505c6006402487410312039c1b883fd005209bc12087e90bfa2cec37386e10c9208041f7430f8ca2120207fc2430b0604fc0a381c10376071c17182e500320644347838f25fa1b5407f831f061e0fe4013809f079a1c0424883d481ff071c1c786d50092277c0dd881b25fa0b94347908d027e070400c81910e2600a404f802702aa051c38087bf01fe48642678894871f0b9434781bb0092277c2c1812d02aa071c00c84ef0b761f14856833f15122bc21b8c13f038206ec0c880490e82039c1fe879c867716b435d873284ff3b0477f8f0f1e1212ac13f431f85ca1a22179c54b046e094212cc4190805039e38980e709fa1cea0fbc1c70d9d07ce7a886b51e990326064819198ce07cc0c888c483e702cc0c88727186e116407b81f3179647d4633857b185230c460b863908de31842fc82e50d5e30b432d82f3228907ce0c88c3704520b1c12b833b043a09620c8c191011a07cc0a3819183220c7c0fb81e70b0d0c7e0c886e5071e1b741c8838d001a319c0f981c718aa30c436584a10d720c7c61682e5067605541b841f388b21bbc88c92d711b106468e984590dde07dc0c8808f01220f9c5d88453247e0e64624419183220d1c28791d3032203dc11d81f30dd62124172876909a9143e0aa8a75019906468ee819108b202441c8838d011e32648c587eb192506460f981e703220e441c687eb1859116637786dd0c61115e06f8586879f082c00c8b2f2352245c83943a3888a2ae21b7c04d13bd0b7650e88b508b2289215cc9e70a1e273a131c04b05dd095622682b9089d074e07e85e28223038c13d40fd811e074c53a80e3211a4a148ad905f00de1b540468075178e11d407e86c107ca0fcc2698b2710b20d3497990a3022103f6047807510e2006489e80fc83a7023c131868f00de023c8ad82430eca423c2c1928904f208d49428a7520be1b5400c808d00ea2f1c438847501fa0954814864d05c6030c5b484290ed5047608e83cf05ba0c1c2bb40fd80ea03f2037c539011e0fcc1e3858108ae0fc40378523011a1b140e98d0d03fe1a3c00c807510e215442248d19073a1b5c1b78b19074514e60e9868f0d8a3434291851d0a1201d429c88710032023c046807504c62a242c185991a3217dc37485c321660e747858d6f14963f1a29cc1d30d1e1b146868523011e01d477685390b062a2468c86e9216514e60e98303811e098a0e9c457047603dc3618523011e038c0e98cf50a72455a127c1770fa5074e11d80f70cee02341818ac7049e0d348cf81d28dd30e3c84781e103d61ba4835470398ce30c460b8c2918b62e5c2b783511fdd1b0604783f088af1c943fd872886df1c0c1b790b30a0e115c36043a3a5422b3c1d18b068e53)) (q (ReplayFast.packedGroup 6 0x123c32d8821101a17ac2158dc0842715d46dc877f10221cac80b8d4483bf0b94718405f8c7e11ba00fc3e705ca38f4003800302721adc0718e31003e10ac20e8dc0803f16dc1d68639043e15d480a85eb0b12202440782a50e1e205432d86550806136472c902b1c25001e17282df1c4d000e1728e3d02720b7c00f821300960b9471e81390d6e038c2ba82df00060fbc1af821f0c72001c0518a4f23ea094c06780750b8a15340d68b33069e49c41c089a710ee28e43c785d70b45001e31c86b70aea001c7268e191da60d4414a81df101220742609280800f108c718400384461424109804b05ca38f409c86b701c615d416f8007053a000c16482bd101220445cd8e3f1fc21ebc3d588291a8e09cc72082811aba22f40cc82a90882461c02f81bf0ded066645e86a280072e4c70b8e1b00063862003c04b05be094c34d8a230a9a29fc5994003875218e410f86b70aea16dc5d38549202a2024407858b0b1a1ebc40a865b0caa126433f85a50b4208ac0018005000e1014543838906a60d640cc42bd8d6e15d42dc82c910120a567f0877105290a767228e5d1c460d443f142958c722922111c21305ca38f409c80e305be088c00fc5850402123c00f8253949e47d42e290428447174c3678e3d0d6e0ef4511421385ca38f409c85d305be088c100821304a60a7436784ad05290a7614e80a500960af4139871d01950af659b92068577012c87d429d85be084c129822304020b9471e813901c60a743a2846e853b080471e8e191c3a387c2178499142d0a5635b846f157e388421c8e1884a70b9416f822301c638f409c86b704a50a462528e3c84a7084c70b82011c7e38f42ba8e43085e0b2440887ab094a080471f8e43085e38f42ba83ba8447123c09c82e51c7a0b7c109801f803e389a109c5cf08162cca101c41d13a1079e35180ca835309cc006413985ca38aa071c2e51c56038c1728e3d054636e4821801d1c71038e17282a3027209cc5cb8db901c6293a09cc2e51c560a6470a411d9b1a0a646b140ff9aa2361c6da86db1b3502861808b8880df0cdc327402d80de183c30c86e10db21b9c105821303ca0784046817320ca00b45fd82bb004617b407f848105ca0b7c1a589390d92028207fc20b011a17b48328213030e1a34544886523221dbc77a402d80de1b9c8a583e10c1e186437086d90416084c0f3808d16e200b4607833509ae1a342c1905301fd01be0f282c1072641940378013008a13dc8748481208a1324931406fa0ca082c04681e32162084c84a8fb1066a1a3c80382cd0c5a2a248c58b68805b155c2788252803f11bc70a4001800200b4707820120ca095c00f81391c71007e03a806f0bf1000671c8e3d0d0200046a2811d0352123c8b08db9003e38ca0d4ce0f1a8a20e43a887ff06e215143aa88150ae61962000c11d1c1e160402391e707ce076c71c848f1c5e38f471a86810ade131c000825704ba0af470840018b1e321c22387fd0002349208ec9ab040238d42478e3d0c6e04746a283e71c7238bc340858f1096095c02c411d9c6638e40298e3d135638d431b8201091e08842c08b97003e1a046dc8469211a38ac70a825701f20e7402c8e31019a23bc2c4859116f20714291809f0352384471384ef023904e60168e0f1c7a15bc100848f135638d431b86810cb2207c3ff906500b21644708826d0a7a1a3c30e8026805b00b46dc804d08d238ac1488e14805b0a74715401f80e203cc016801f1c1e15cc13488390fda080c23590230eae38bc0048e110e5602f420f8e31003216042ce85c3081e06ac214869d08920e6453288a710fe192200fc2d9016601c408180f3115238f43408855116d007600e8e2d0ad6129400f85831c7604e441287ab077610bc7194139803e160c71d8681003a38b42528294803f1a0400e8e2d094a383c60e87a50ffe2f8470881390e22351200ec54b0b0a383c00e826904ce09746a28e29054a384200ec5811c7638f43408e330c4218b400e8ad310aa274200ec3c91c7a160471d801d1c661a042a9854d0866188421b841d1c6e14f46dc8e310ffa481c05290370f9a38d401484eb092a042c216401d878a38f42c08e3b0a9a007400f8e2f07ba38cc209841d1c61007e00f80550d02153c2b5858f001e321c71a87fd212e1c3c1eb41398272383c01f83b9137e30743d6875923da38a4138846082730ee416b82df0d0238ac34782df04de00348de806304460fa45ba89e9060e0b3409c90b285af0ee43408e27137e0b5c1788d9088c30ee4006808d1c1e00fc60e87ad0eb247b471481a708c238ea15ec2bd20ca383a15ec00d0d0215bc0b982bd1c4e4754232c8250fc213a215ec063001a0f9c717858f1c661a042b7817309d21f7c40185a90b5e187431082671c760af471444619c7200340b98e3d0aea018c2308e2d07ce38bc719858f09ee188434085a9100a200c40087e1102a2034272861f1c6a38dc259848923aa389a230ce0f183a1eb43ac8461201236e2230cc1d001a00fc3d6875923da38a40c38181011a2e5c020886a852b0ecc35b8e2a843302a421b8f30815302a470686b71be502a614a8e0701520ee46fc82191bfa0f9c7018d3f0866382487b8dc31c1a12ac6f94219852a381c0548dcb0402123c1dc8df9043243dc6e18e0d021e15d431b84c7175a11ca14ac0a91b96) (ReplayFast.packedGroup 6 0x1adc6d98dab0ada02dc16587790ee61cf43ea87ff14322ef48ef8d9f09d6369c3108b6d098a08042478585000201540868005026a04c401a84dd1a8616a429e82530b22095c0be8d5e816f1adc100848f0b0a000402a810d000a0d441bb83751ad2094c6a18035026a1cd439c87cd101a2ef42758ce71b4e302c6d14073800a0b7c5ea800100aa043400182e50bce352c03986b71b3a00f41e081210f460ddc6594073800a0b946a582df17aa000402a810d00e636746d5803d078204843d187a70ee21f3440682cb177a0d441b984eb1ad22e9c6738da280e700141728d4b05be2f5402a800108de196c7f78825069e1eac34a8d971ac6322469b8b4904a5015616f8eeb000a000c00080550d9e02dc06086b700e63d9c7b0843315a101ce16f80551dca0b7c77580010006001402a80b701821adc05f80731b0103063678eeb1e9e3d240f98f4d0c4210cc3408ad5200a2b5a05fc0030d9e1884219862d15a902de7b68f511b0e3da4039c6b9095e1a040bb83b3219a128a02ac2df1dd600140018001016201cc7aa8f6d1b0e014c2c281db0ade00bc02a8f6480e70b7c77585750162001400080b71e8e3d3c6be80530b0a076c340802f049e01ca05bc2df1dd600042548005016202dc2ba86b7017e36146bf86210d02014c2c281db07660fc46c18bd5103a207c0878c890f9a1ffc69984730a7a16a412984c504ae16440be8d5a817f0b7c7758001000a12ac1f9805305be16140ed8ee2816f3d4c7a48d8100a616140ed84ab1eb902c61dc800507e502be5018cb081570a8c2db809920ae451c05f409d9b0e364c6b386390c66196c7f58fd8812b0a8c6f3407f85320d4404e828280e73d2c91c8d8e80ab1a0412740218e5e18cc0178d70803f183c19a81c2800f379c6bd8f351e8a06bc0bb8072800b09cc0068187030202340b9800304e641942f3804500020b7c1728221000e00144df886b105e105c2b1891f0102042c0144007830e0604139804520ca000c00082df05ca0d2c0468173034600142ec886b10ca137a002c891186d000e00f800520ca0d240108027000a4194136800704ae000c00082df0c3a35ec6b08d6f1ad635646bb83510b2215bc6588b450ee500160028021034d00162c1807e8007001400181a6800b00140d6800305be0b9402a908d020a171202ac00500e20b9458240058006160c002805500ff4a240d3405f8b2e2fd202ac00300e202540d3402194ea1712002d08d000e0b7c17280cd0b8a033403a85f90d5e1c0a001c003000a01fc066400584420b94000805320ca0d041a4834704da000c8b082df0b06017c13e8005004206b42478257005e05dc38f805500ae1e543e58027015a09647514021835a088416f858320ca017c13e8003000a4584247826d068e0d0412b8001005e148c0bb871f04b2015c7514003a0ca09b41a383490682095c02f827d0006014c000802f00e2160c16f82e50442025401081ad106207440ed90cb0a460fc424783990bf216ec0588a650802065c1f280550e3d008602980710b06088405581db219600141f88027023e327c1cc852b0a0a00841f08896815706c44a58027016e187464f83650156255c38086ca81573c3c6ea81411d45017e8328003000200bc038834904da001c02f8095004e18746e78ecf1d3605047634095a076171202fc00704da000c2c1800105be017c03fc075061d017e07c9161069200bc4778027012a02b42fd85b51d7a3b147678e9b043e043431c83ad0ade45c2001c0031d96001e2c182df01820da405586bd2262327c1b340038006001c31c8f4280073c2c16f80031dcd001e16f8ee680070004017810d06a20b2c3bc873d0c7e4882000c0010692001c846906506920e3c0d3400185ca000c0008e3a800b34d42dd829a8003017c1728001034e2e5c2e2400180be001400080750b8a0c3c81d400180be08d41368341000a0b7c1728027004601fc3b289df22c204b457b8e2b000238cc7188e370836150203fc02700fe00040e8407f8b060884100811f09de16ec112829b1c5635146dc83af1c65017e1c39065034d0016139906504e6000c1728e3d05be007c7238e4b1cc639542f386390d024bac8ea9075103a001401c8771059637147ec834f1c4a2d24821401f808a138a003c00305ca38ea001c2e51c7a04e435b801f000e000c25285750cb643543f8400385ca000c6dc4007800e0b940018dbd1c7a04e416f8dbb00be08ac6db400785ca038c72982e50ba604e471e86b70006038c03f82df1c7e007c0038403103a3f843e686071c32173c0578bf119ce393c3a28ab481c7007c00382e51c7a04e435b80e30aea0b7c100848f0cb6208440681df0502084c237812f05910a062f2853f0b7210dc70e422b83be001a03fc1d10d9e243403f84c31305088e67383d30acd077e2e781de842738743108e2283bf080402982df05ca088405785e919ce1db4218831f0c32055c8c781a504da1b1c3be88f4803f0b9471e82df0c72389a003c00305ca38f409c86b701c615d42e982df000e10f400f85470c7217ac6dd8e411c7e204401c87ab1059007e17285d30006001c21e8e3d02721adc0718575003e196c41288210f5620342f585b71b7e1fc4726401f85ca001c71682e50521001e00182e51c7a04e435b80e3000e18e400f81df0b6e38f42ba82130402)))) (q (q (q (ReplayFast.packedGroup 6 0x176485803b00ba2fcc3da4097804202740308ecb1d5a007412b80bf001a05140c081870032032c78b804707ce160478f8e69012e16f479384490796020487881a507324a3c14b40978042007405f806101963c5c7348257001a051402383e71e3e160404e8ecb1d5a06040c3808d21e221ac4b988dd086a3c9c04b83990a3a0f2a065c01d028a095c05f800d011a0ee40d34061817e095c00e80c1013a003404680610d0239a40128903156628ca060c021017e010412b800d011a00740f38144813b008400e80bf013a010412b800d028a02342b180ca813b007412b80bf001a00b403084a902e625cc04e8e81135a06bc33e82f6813b0184016801d12e6095c05f800d02e61a0425489ad035e04c439b87db09d1018600e8e8500c23d0a016c0bf04ae00740a2821d049638e200ec001003a095c05f800d005a1a2c0db402d84ae419405f8257001a00740409179013a079401693050581027605f804504ae003400e809d02be1e7204ec2bf017e011412b800d003a0204060809d003205846918285099a2a2485940c1804200640bf8183027621b431d879c813b095c05f91bd0019007612b906504ae02fc04e82e3001a00048de82bf008a03442a7868f15120074859820b02be0fda00ec02104ae000406080bf008a4254068809d05c600741fd89bf15121a3c00691bd0a9e023416982cd22aa025426184bf091a0594314401d937e2a243478257017e00348de82bf011a2e1c859834f059a036c13e80e311262f4c00e826110a60c62071c7cf13da284445b9063146d036e41787cf0eb9027612b80bf001a00048de82bf008a03442a69095011a036c073817f0306051c3478a89013a42cc4178d351275036e12b80bf001a05cc078840c8183095c05f8045163a034200ec01d1c7902fe85180c1017e09ac12f8eac8183428c6ac8d7704c202fe00088b0816f48647fb90c481630bb400082e8815f463c42182548157023c1f381a6813b00841454095863a27645318471148501ce0ac8ab880af3cc42c78f1c8067015c03982210096197c06e80fb01c2037c06d80ef015602547868f051ade3b047e2803324323c041f684430d523c0a019cf0b1f8a0004776826b0096088417982cf0c9a401c182867507ca1aa478080331dfd025604a805700960004110865f011a0ba409f81432251025603980570096037c06e81e500020e7c110865f0156027407d80db06ba049416780af012a0a64382867b1ac23b3c76484631c2902be6bc8f411e8a3cdc3178e3a813b027477d40ab83da0a1c16782b4813b0a6475f4095811a01d43c485df0f0101fe03f8323125501fe18d892c80e7015c07d8b7d0042171413c40579d9a0d142aa80df1086037407d80db03ca07b403f80571cfa3a0c73d8e810c421074575807308ae228415a407381f601d44754057921603ec4b28ecd068a155407d81e5012a02ac0398057013a3aba039c073012902ae07d80ef015e02ac9688ea8815f00c407786210f06036c06f80dd00fe210c03a80ab04ee080c75340ab868a15540f2809d88ae2e3c15a40959e820a7c785407f84ae33b4851407381de409202ac08f020d00860108c2d0002319c62d8bcb00aa2e5c2be803b01ee0974118875508fa2054627921f23fa30a202acc671796064462d8b61006e190c07b402198b601546148021172e47f462780f704c2164463386830c6e127402c4021862e03dc11d8391071a0644171827508be008202ac0f7047e319a010d1dd0f9d001e0ba924e800b1f2422740039bca03cc7994001800200840028055247201cc00280030d6e015431c800100be001c78b403589620482003c00100aa001400185750402123c010802f00e61adc01a4003800a000401080552472000c7a040058162027478d8001004205dc0398005000601fc04a800680ff000402a810d004200bc100848f02661ce440687350ee23f842c280730006094c7a1856d1e6a3b3c310829906a216e403f82cb0bca3cac31e833b03563ce204ec0031e8901ce7878f0b0042015491c8000806b05dc26a402180aa00140018001004236d46c98639006a359c1a88cb10ee220748258db0806b000c00280211b26000416f82e500e603fc01a8db080e706b40d789d71a8100d601a8055000600140108db50c72364c00085851356094c6d48d41183243348254035800600140108d931b6a000416f82e50d9e36bc25781b30d7203fc2c2803504a635040e8897d086a369201ac003000a36d400082df013a15bc6d84021800a35bc02a8005000600041728073017e18e42ba86b700be00840578d37035e0a8c01a8533095e358c6cc84f5029202ac6ca40af8d6e15d410089ab091e1b3c69781d1006a25f469e84331a75008600080bf00aa18e435b805f00e6001401081ad0366275c05782011356123c2378d6480bf00f4258805e815f275c6b1811d096a0aec6ca4021817e1adc0398055000a000436d80b7186e00840608d63023a0d4405740c18096001411082530146293c4eb854d0d3607141a28b9080431adc2ba8055000a00046cc84af004102de002800305be16141008253091e13ea039c00500aa000417280730b0a080424784bd016e02fc2ba846f006a03041298d60818300146984035806a06bc31940bf800a35ea05bc0730402123c00282df17aa000402a810d0d5e) (ReplayFast.packedGroup 6 0x4fc02d81c70a4601540158257006a4934100876720a61fd40db822e80bb017402a802b05de08dc3a3805f00b61b1401a852300aa0bbc10080b109761d140158235157211144ef886480bf0154347805f005601541778237006a017402d85230a42009c364869f07160f6a02fc03500ba009c01a802321de016c291805505de080405884bb0e8a06b464586c901c617341b08b4b165e01fc16d405d80b6148c02a802b00321c0434780b105de109c11b86c30bde017c09680cb0fca235c02e405f80560154177823700b6148c10080b109761a3c011801921de1abc30585dd0e8a18d4168805f00fe024410581b280bf3bbc77e805f1c51016e36781f900aa00d436a8faf004d008e02d802b00321b3c97e8069046e090c0118fc9048a3fa429a86cb0e023462034c0550056016c97e86d522d21b3c01a82ef05ce04fc861879f0d961c04013405b80d2148c2908055005600d43578451114e040403590530b7e41bc17786a5249a016a035c06908a200d401588a70202015400c90ef00de0bbc03581c7028e1bfc362878b1066287423b83f480d70bbc173874102a204e406582c11fd201ac12082c280df01a422880350056229c08085230d5e06b4100806f046e01cc5658d191fd101ce0a68f231e0a3c4c7998ddd0546145a037c04b1696090c52780d320a63fa2034c521169e42741d540618d1e009a02ac061000201543fa807303a2148c0348087005501560348035004e17bc030800100e60152030c09500e602c40158333006a0184026809b00de3e7a030c035005601cc034800101b20374291802720a602c425d852106661abc0d68061041e2ae43a692d7169e10542ae891a81bb01a401a80270d9d036603980b100560ccc01a848f013612b40398202813701346708ffd12350256213802b015a00d40fe407380e624c403981f700563e7c17287f5010f0d1c92f4073808200d40d34069869200aa020c15524b500ae020802b0136188c020c041028e01a41708155000200ac04380730e02229c31883950c1a143a043c833018d01ce000804100d200d401582e124e2240c2b0839480d301040a38155000200ac3fa80c6808301042138041005600042f780558e0202c40e884bb006a006435781ad0c620a5c453860d0c2e0a24030802505b90106058802b03a212ec00080350d5e06b40308101058a240c00e802505f62d3c22a402b806a00ac0208017009a012402580b105de430c0d386cf13f212ec8778745069a31cc7cf907711ce3b345a783a2808300d402080690a4601540fe842680ab015405880690a460104000802b006a01bc0588ce11d9a246c7fe823d144d01a602a80b10082000401580350d9e01a4037c46910e2246a034c701169603b2030ce7d1c661c6479a4055808200d404340418082051c3114041805600d487780b105de42343678f9f20a6293c0df81c5097608048a48041026a3fa437f81210e8a2a2404a404185de4234367803503e20522015c035003201540f681e503e20104015806102920732030c09f038e27d436a80670de900ae0208055013e07940f68035003200ac0e3813f05c21d0436a87c9028100ae19b83350002010402a809f03ca07b400c80b10056073417f82cf0a42148c014806902d1010602a81f103ca07b487780410092012c32280b125e6073417784bb00de148c3ad405580e60154024826280ab006402a80730c46058c0304073806a01cc043c2a103ed01ce19b8001016200ac17e81330d9e00d400c8297004d015643780358bc600d407e86cf00aa00d407e803300e603ec6b9819b2292037c08385090a42148c1008e7d1e62044413480d8806b066c8a4805501ba07b40628073020e006432f8f130216030c06281ad006a38cc0e3808706ba046c075850308420cfc53d40359e6a15ec01a419b80aa037c06280190cbe4794169927080ab083402a4107841a11b2039c20d08da08342f180c500ea023c287810722b600cc00c865f027e066c28690cb00e6080e05884bb0e8907ce17d864a82db046c024808d256600640dd81c10cda197c0b680be83d3023406441e78ae20f020efc08f01cd076e341857b17ea41d43d285451fb903f607e9160821304241ab91a0839f003418b84808387095c21d908d1e6506f64768e2a836f0064315810112061f247f18b4f14f906ce29d852e836338f424b8f38833b2cbc0ce83ce83470fc44f4801c833300cc083419784ee215c13d419187fe2d3c0a6402180420662050c0210141062601088868303008438b4111804204420b0c0210a6d057e010863a82b300840e74149804218a20a2c021062505060108314827300840de413580421e82099c021135104be0108458825b00840f4412180422e2208fc0210e250476010847480230084008410f804219e2082c0210ca103fe010856281f3008432040f7804217d2078c0210ba9038e01085aa81b700842bb40d180422d72065c021087d030601083f8817f00840c4409d804206ec4fa81c10021026e0a38b86812f026c383407d80fa22f2030c0210416219a02ec21b04f100b652b831f1085007600e8e6900c2025c7a0802d003a10dc0608972805b02740308097003a3a04946802d00ba24242538b3880bb018405f825707ce3c7c04e801d012e4a347408ead005a0034734862d011a0174459845b143d)) (q (ReplayFast.packedGroup 6 0x1a3c58c81370c5a28da03bc35514f901ce100802905dd01460288f931d1e3e3c039803b0f0900a639880470052024403b8fff219604da014c029043a02c2014c2e1008e023c1c180790122020401481bd11aa2bc2014c0190d7e049407f802880f30e0c00083e7011e21240068079099e299401381371ffd01e6041804700321afc092802924be028c8f387f480ef479c31640739f263a3c1338f7080d707647c9405790ba2bf2028cf710d0e3e4a015cf35005638cc254800700a2169c0358257001a02340b9805700a23c4c0038e7d0afa00ac71984a9110a06b406681a7024101ae0288f13005638cc00386ed1cf9015e015800705dd0146015800705de014402b8d7280a3001c015805104e2048a028c0071cfa15f40158e33007601447708f0500ae35cc1c1800d1e6205cc0c3868102461f4c07e90191e5a208c7974057805638cc0038e7d009e3cc2028c02b1c660434028873d104a487c7984051805638cc0038e7d095223a446d866f1ae5013e0bb84a900e5001e02780071e25013e782802b1c66013c0008ef502f21a1407e8f2f000200ac4d580ec800f00ac719804f1ae600bc0008ef502f21a14254857b186a221486b80070f5a002c39180771e0a1adc0d781c31bb9013e0278ea9005638cc0008ef502f21a14254826f00a23c4c5ba857b110a1a5486b82f10f5a1c6c782837d0659014602787531d51013e0158e3300023bd40bc8685095208ec027803d1e263cc400e85911e0a03f479789ab06423cb2027c23b003a00ac71980011dea05e43428f0501fa3cbc254804f0d223cb44d581131e61013e0008ef50d0a1cdc3ff870d1e6100ae02b8d731e6200ac04c858505ca3bd4035817b1e6a0144799804f05c63c1477086b70c72100c412872100f203bc07390f11e6a01447998f050d6e00ac17180571ae63bd40bd809909721b3c44f87d1029e239204cc0511e663cd42ba80571ae600ac78988cd186a1ea440a82e51dea1a148ea811680b309cc10e40579e623cd434080511e6615b4015804f04420b8c7828ee10d6e18e432a881d104a207c7f087ab0ffe015c0ef8ddd0c0e3b1c02c800d0276060c0bf815f1229016612b8c870269015e79a8f3100a200ac78988cd0c36042c0f4886480a33cd40158f050b063cc434082e300023b8477a8639047e3aa43498d7307e605ec9268f2f11e2128423283a080573cc401586811e6900ae0968133249a3cbc2e9809900a239f47988573188e3cd409c9161096e3cb40158637199201646b983e700ad04e609681331e6a493479785d30132014473e8f310ae6311c0158e7d1bba00dc04c82311e6100ae3aa8751102a1ffc7ed853d0b5e1acc358802a826b0f9c78e41339e623cd43408f330132014473e8f0522a61adc3e1822c825b01447898e7d058e026612b87f7043a167a028c8cd00a23cbc2508f3480a304b479680510b3e123c73e924d035612142a793030b6213ac04c81c702da033204ccf231e6637740f78b2d01321fe2028c0511e5a04b624a8f3480a304b46b9818500a2123c79892b31e6a1cc4011868109423c14797924d1e66454c8fb412d9e6239f479a868109423cbc9268f3304b63c142a2812d0d6e100a096ce7d0afa00c441288270f561d6461a82331e2649348a941219cfa3c4c432883517d100ae2c5858d0055042e006810b04e63aa477a823f022f0b8c77041139e260b1c73e80011dea076c79a411183ce1a0450a410b811e26c2075c65322c6079a05bc1610c25024e00c885d0801010608586a7034e0b942c08399003221642dd84ff008202dc0558093214603ac27688ae816f010410e83f080831a9c00c81a70b020e642dd885909fe17e468f810b00a2010410480b707e22d8c2688091156614c205bc6a70032069c2c0839910b213bc92d8d1f05ca01443b481430cc6106405b40418d4e01040d3410b8d4e0a82084c4bf23d202c2083c2dd0b36240a07ec4a909461ae448040a9886e02a207dc12920ca0064203801d14ca327c08981f30c9103e62248e95089903b67198ef51e6235cc79a862f1e5903ae15c89e081c70dec2e840dd95721f742ed8aee81b30cf401340d3804617e2065c3251275031e5c184e0813724bc45c4095889209fc1cc4087862e1c2404382af1806031c04383170e12008c04d8259012a2b7204dc1cf01360c5c04380c70196034c5dc83d900ea07d478240d384f6022c13a824704920ac400c80d90b96034c18380dd07ca261440592d7004903762ad8075003209ec045879501ba03e40e082ee81bb01d4316913103ea1f9a06cc30901a722ac17540cb8196073c04d82f104ae18747858e2b0a7a201c38d8179065d032e18b80870136055417185fe818f026c0638edf24f5031e0cf809b039e0c5c93d830d16d61704124852881370c5c38480870fd502561bd836d06522a3a043c31710e901fe55c88fb159d01ce2b7826909cd01be340803b102648cc3aa8545102a412a035cf3104d635ca034c79b0499018681b815a80bf458492d81d080bb00642ee405b9c1e38ec14f8e2a80ab3b344734035828e0672015c117102d008e02d805d038e148c01181470056017c01a87f5105e0b8c0c892710b9a27e48d0403580aa00d4030805b0d8a00ac02e8147038e148c290805520ba471c212810880bf01740a3805b0a46031a015c05d02a2) (ReplayFast.packedGroup 6 0xf1c02f4063808e008c03c8069008e01542c08001003201041cc8d1f02a6018c55981ca811306d40fa406981a6011a031c0e902cd011e02a8079019a007c2c080010032024c03480890156011c19383b700c60266012850e80d31834305850f00d23014012408980aa01e40008581019a024c044912f0c62007438080b901363752049c71512050226208801f803e022403c88a7134a0e64228806780f216042878d1f00cd007e04488a7001a01e42c085bb1a3e007a044c05500f2112443e406780020092014c79b049a019c014407d8a9a15742e1830a80f7143c015407980aa069a036cf8b0d1e2792030cab715590156047807501320fca028c50f06fe0632022c061020500462aa8604800b055400280550092051c00c81c70376070476b879f0022152c2aa8ba5008a014406d809d038206ec00c80930b2901460f88115066e0604036811f0b29011633481c7037607040248079008a07c40eb828f00a1011600c81c100f50046002801100aa00640e381bb03820124022866b00f201f403dc08900f501f63be801d016d01e600c80a701e101160e081bb028e00440228145003a035a022c00519ea07040dd801100321d0405f877d058100461a4800580aa012400c81c70382004408d80450186029406d81a10996001403c40458022046c00c81bb0382027a008c011003206ec024813f008a030c03e871d0cda20dc08e4045827e00640dd81c1008a027e04e80c107e1011600081fd03ee051c0e3809f014a028c28080c9220e2122008c0d5038206ec0a38341015e0cc40008055009200640e381fd07e207dc04e80110736027c05280a30302441c080815d008903560e081bb028e0d040578019018602741f8405580aa18b2064d1a124be0574368849309f1022606d809c80ab01d40fe40458422355c4d14017803a0e9a00ac08920e62d6c044820b20e60724044818f07c6082c0c58017008a1ee488980150f2e023402681a721d20324011852501aa2f8c02a40d5a2aa13cc1e840c981120f8c026851f021102de162802a816b0004347409794f2025a050c1eb0141029e0f180a6815f22f4082404580020112017c02f049d029e0f881588127047c4fa40878332040a039c07305e901fe544868f159d015e02b80b5151202bc04380ef0056024c0fa4057816a0c5c04380ef003200ac2c0809300ae02cc06688ef10de008c04f84ef0b76054c3018407225e28fc379851301aa03d403883f100d201de000819680d309440344057810e03bc05a802b01260b7405781f50b02015c1f883b7000206d468f88a7015a0c9a02bc0b501262994057808701de006401583e700ee496c03f8057234207ec0b2907707c6149c5a68483052d01de04380b507ce024c07780af00560f1c05b80c9014e0e6403b40a7803216043808297114e02b423c80fa80ef021c06480af01de00ac491820505ba07d45328317003216042e984ef00ee054c56880a7225e134c8c2851310b22b241bd81270d2e1a041c240c994ca0064895907724a22c9425982970b9102de862923f003a0d1c4e74093815e00642c0860d0c621c040ca85fb07320ab45b1840107ce079403f923f078e024c42840b5815e021c2fc802312ee03bc2fc8023019a00ac8c58903016a121a057c02b010e03bc3478ab30cf600642c085f9178e49e468c8449004625dc0668101120611040ab909d016a0cf46ed8dcf1bc637346f3801d1aba1eec3864087810e230c04cc5810bf2023c08181d31f79021e03a88c28103008c04385f880ef16ec112406b8ae203aa022c235008a1202020d24d0081005e00b8013068e0ccc0b84069803a04a202bc4f9157100a64f4862508a5001e0148007011e014631680788053001c014804700320f9c1e2807300a2000402b80910c5a04dc0348e2b00d602bc7768b1902f224d2035c05100021a3c02380190f9200a400383e7078a01cc028800100d201ac09282e880d700a400383e70032011c1e28073076101a625b868f0761015e02880010032011c01483e7078a01cc04780070d1e015c2298a2f00d21b9c3708b2280af07b40f28057021d01a622986110c2a02c493483b080a30f9c8c7808f008e00640358e2b00ee0244040806920fe113c229861125f229040c4805113360b12034c019005201dc02b80470f9207c40f68081012201ac1f3918f01320074470884d00d2155417d88f48133001c09b862d00ee02444f14077808e00641f38077015e1f24003839700d6023c09b8099169620c2057ccf508a5026606687f5146101de003862d0032011c01483e7078a01cc04782f5005501ce323869908f621ea035c02907ce0064023809910f633d41e284b70f9228bc039806b011e001c0aa83eb00ee246204cc143005101ce226800502321cb2035c081027a02dc00240078032011c01483e7011e0264031800700d623540fa406b95660262031c60d00e5001e04c861d07ce00a42478f931f1e23dc7ca858f0ade16a4402880710061f843ac8815015e38ac90f8f49000e3a3c1778813076601ac12b86af00c616ec64a40af891e12dc7c884c709c1026604783e701f201e6080802a80e706e45b1887b0732170c3858a4108fe2e82014c07324b601cc014808f0d1e01e406481370c5a3ffa03cc02923ae1a3c58c858507ce023c03c8a7d106a02bc0fa40798052))) (q (q (ReplayFast.packedGroup 6 0x172034cf451e32012c7418c350f5a1d641328efb000a2192025cf1910ca0efc0258068800b001402e40638d1e018a045c02100c501ee010807a81131a3c593800718e500560a5801480f301e45684027804e0172043c4890b6202c2018c0310055009e011801680230044003868f004d01165778ab908ba0112009c01319990216009836e8107004c06e40278026009a040c01301cd006600c851480fb004c90a407b8026240a03cc0130fb901d6009916e80e7004c080406f80260b12034c01313bd019e0098ce080cb006442840638026462a030c0131fd9017600980cc80ab004c45b4053802622b2028c0131191011600988c6806b004c44c403380262292016c8bf0027004c106802c8027004c047871d0066023c0d18013011a00d4022834d00a60bec02e808f22b60d8c000803300aa00d4015807504461144028405d802600d400080330f2601560478a9680a7037c047915b250a004c0468035008a0d342f189cb240901160098007126200d401981dd00260cdc000808f22ae0daa016c013000e00ac047802c806b023c10a8013000e021c033807a806700ac03a87f3088200d410a8032806b268c03a89e30026001c4e785df13863c32019c013000e023c942915b010e03444cf401b8c4202a2009c01b0bc60c0c025804513ae004c06792d70dc2333c84e808d238a07fc01a83d9045200cc0598075056e2a7c95789070bbe1bf40ea806312bd004e022807500364714019802b00821be4046876b2542081c009850f0bc60c0c0258229019e063402880a500c610747b740358bc60c0c025803300aa47140158035041a275c06780a51542143c0098bf8808b083401ac055003615a4015808f00ea021c1598666806715a404780b504f500b6942915b010e0344287401b8066023c04691c500360834011802d1246005c04385f2805b023400d80230ad2471400c808f124600b458280c50186172c36f927b0a820182016c20d011e054409f8b10803700b401a8045252615a40b5805515f6006c8e280190066023c04680131246141c6b781750bc638ac96b8052808b00b402a8c72806b015401691c50066023457d8780805b00b40478d6f006602340bd8922805b4714015807500a215a48e28b0b006602340168045006a1b9c0ad819300ba0b344218364808b4714585808f0dc21aac3568044805b41e42b4808f20364714585806900ca056c047802d078501a6047855d05f20b540f082391139019691a85688067023c081808d06061a3c91f80550442023c1f8806507c20f64019812f238a00ac03a80511eea2b32033c0e1011e40ca020c6fb159d00c602a8040801300c4079800905250196015808f0aa1004e015808d00ea004c3b5406386f202ec153405393ea0e94894404180220102021c57f010900d658583fd252205bc3004021802218b200bc5f9002300440158075000e2acc0104011802218345b186310e020e641f440118022008c008806f00d201d400380170372010c1f38053006a0d0c0408519247d014e96b8ccc8087014c00bc5bb000e01a400b401180d2001c03985bb0022005e862806507c9004603984ef0b7601a403a8019000e06e41ad8343193e299402983e70022160c00b82ef0086018c048821725ea189c03384010ab21f22033c019034a112c20480f706720c42031c043001a05f442690a10306446c3a5812a802301a4039805307ce29940dc8343000e0d6c2dd8075019a347c2fd85c3002210040f686711616018c4258425079a1b4a031c0070122022c326806680a729940348019000e120489e827b07e609e42fd805300c6486400885ca80e74294037c069000e18344c290c500cb01942974069800e0d5c1ec807500d207d40154069800e2a22033c7eb1501005e13a80168083160400384490082040493c80f91fc60f9c26d868f05e9017e1a5868e80bb18645c6405780023bea023ce831e8a3d040378e3a803f0004047801f00561a3c010ca8903e9007e2c280530442007c41f820107ce1134227830b044e0394155401f8402419404a862d011e161401590650002014c110868f07ce22ec039401387aa295437d4009801202f2003c0130046001c0108d1e800f011c009802309de01e42c0805d0b7601d42fd8001003e0d24199800700ae019c03d405780be006400f832b0ed201f2003c04700f201d44778007020e00aa003c047003e000403c805f00ea119c13b8013004616042fd88ef055a16ec00c869d232e0d0402b802b051a038c003405f80f2017c00f80470026008c0318075005600042c084ef1a3e159413889a50395019e04487e680c7160468f909c80bf22340234013803e0d0403c80130002011c03a80cd0b02007c02f82770106022c68f8001004a252c00c8007012e1e3443c405f803e0ccc023801f04e201e40098399000201d406685811a3e00ac1f8921908a20262009c0790002011c2c0801f015a1c048788013011609dc31890ed2549011e015807900aa0004224801f02022f1c07c80e908a202ac06c8276808304041ec80f88043160403c401f8056007c034804700f2160402a8129004601041cc85fb08020ab40f681e511de072200fc079003e011c010805f0046007403383991099017e03c8055009a07140a480a10039008600f805500f2017c47780210345017e023807900c6) (ReplayFast.packedGroup 5 0x140158001253a2a44011805d01122f4c194808a800b0014432400d80460034015400b876a002a006c02100f1002e0108936800f000400f4005800a00c400140058042174c0038005043215b40058de7090e00ac0f7801b0356377c24a800f15de376425c83e71b7200bc6984007800e00ac219841d010a3c92003c00b00190016010802b00e600b4014802d0056007c0268007000600140588019078a02140108451044e0f9c42b8077003a01ba00cc02101621abc015804d1ffa020c01987b3010e049400c4033837a1adc0d8402d804200ac02e802300f100a600f80070675007e010802b1512018a006cde1086600aa005c437005500262858e2a8007000c6bc801f1e3200241f38f208013007c78c8f411e8a1a04006858f0012123c25b8f370c6e131c06384e1001634943ec400980423d1401580091e7a128402240099e82163c7a2868100123a0c00680291df648c401b807d1bc900a60018d791e82163c7a2868100123a0c006821d000a095c3fa849e803f3d140048e83007e000c6bc800d094a007c75780291df6087412b8f410b220442014c01f1d5e12940048e83007e01a200fc4a500123a0c00680031af20f7c35082c6801300340018d7900b2020477d8de5003e3c6401c8f45005215ec34280088053000c6bc801f00523c62004cbf50f52205401a4003801200340018f4105ca3e32001c00900ae002418b800d01023c347a2868f00060c5c0308055028e46f401983790059002601e8de500763a0c485807114e63d0402088390eae1cac004802a80831fd401ec00d0076001403f403b80e229cc006803b000a09ec036403b9bca00ec79e8435005500ee021807114e600347a28f410d0212e40f7800303563cdc24a805310aa014201ad1d505c63ba2014c4a51e89003601480011e8a3a0c0068d791c76013c7a04029804200ac77d8f410d0e00340c78e3b1af205d403f868f006a117449a400d9c763d0401e83e71e42163c0068efb0076007c741400d8052003412b81a9008d00f671d80291e32129c02540299c7600a478c84a7007a197401e8091000201b201ec091005205cc71d803d003a01040008e8280833c6425386f11dd241141f4403d9df638ec0148f19094e00f40b98f4103ce1a1c3d687a91e8a1a3c39f881502620ecc0d686af1e1a46f4065402980423d0471d809107ce00ac00f8f211d06163c01d8efb00be3d140238681003a0e0c0148040807700ec3439230809738ec01e800d04ae012c77d8b0f1d0609bc757806980d63d02025c00d04ae0ee40d4865c80873c640258e8300d238ec0478043011a46ba047ce831d323d12046c043035a)) (q (ReplayFast.packedGroup 2 0x1c02d80151aaa05dc005401580060044000829f0012002a008c00700221fd402e8019000e00443fa8ecd0146006c105801500c9006e00380111d9a1fd405180128033001c0a3800f0032009c0124019828e01d4002400f800e1fd403a8ecc800b001c00887f480030044011805d000a248c3fa802300ba) (q (ReplayFast.packedGroup 1 0x1c76680a30026001c0028ecd00ce012402d80110006002c2f08923001205dc14f8d548017001c0028ecd0146004c005800d001d002e00180110002) (ReplayFast.packedGroup 0 0x2b00f600440008017000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28589 : (runProg 6 (evenMask 217) (s28589,get4 s28589 0) p28589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z5360 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,(R (R Z6240 u24 24) u88 88),Z1893,Z1893⟩,⟨(R u63 Z2808 63),Z7014,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4538 u48 48) u112 112),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1046,(R Z5679 u102 102),Z1046,Z1046⟩,⟨Z2119,(R Z6438 u116 116),Z2119,Z2119⟩,⟨(R u44 Z3085 44),(R (R (R Z7212 u24 24) u88 88) u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4949 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,(R (R Z5864 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2343,(R Z6628 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z599,(R (R Z5174 u48 48) u112 112),Z599,Z599⟩,⟨(R Z1525 u26 26),(R Z6091 u116 116),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2573 113),(R Z6811 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3577,(R Z7667 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5388 u86 86) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1929,Z6314,Z1929,Z1929⟩,⟨Z2871,Z7078,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z4757,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R (R Z5747 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u44 Z2148 44),(R Z6492 u122 122),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3153 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5011,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z5963,Z1403,Z1403⟩,⟨Z2384,Z6695,Z2384,Z2384⟩,⟨Z3357,(R (R Z7537 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z648 79),(R Z5203 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6128 u94 94),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2652,Z6861,Z2652,Z2652⟩,⟨Z3620,(R Z7752 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z948,(R (R Z5490 u48 48) u112 112),Z948,Z948⟩,⟨Z1977,(R (R Z6370 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z7099,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z273,Z4858,Z273,Z273⟩,⟨(R Z1180 u88 88),(R Z5802 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2187 u122 122),Z6547,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3201,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z492,(R (R Z5069 u48 48) u112 112),Z492,Z492⟩,⟨(R u90 Z1431 90),Z6007,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2511 49),Z6729,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R (R (R Z7564 u24 24) u88 88) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z708,Z5261,Z708,Z708⟩,⟨(R Z1736 u36 36),Z6164,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6894 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4262 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,(R (R Z5634 u48 48) u112 112),Z979,Z979⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z6394 u24 24) u88 88),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u63 Z3024 63),Z7168,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4917 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1317 90),(R (R Z5832 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6588,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3254 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z543 79),Z5135,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1492,(R (R Z6046 u24 24) u88 88),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3522,(R (R Z7615 u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5303 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),Z6199,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2773,(R (R Z6955 u24 24) u88 88),Z2773,Z2773⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R Z5365 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,Z6260,Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z7031 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z182 100),Z4637,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1071 u86 86),(R (R Z5703 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2133,(R Z6448 u122 122),Z2133,Z2133⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7220 u104 104),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4980,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1382,(R (R Z5870 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2348,(R (R Z6652 u104 104) u122 122),Z2348,Z2348⟩,⟨(R u127 Z3299 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z612,Z5185,Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6100 u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6817 u122 122),Z2594,Z2594⟩,⟨Z3593,(R (R Z7672 u104 104) u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z5402 u86 86),Z864,Z864⟩,⟨Z1933,(R (R Z6350 u24 24) u88 88),Z1933,Z1933⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7083 u24 24) u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4768 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5751,Z1129,Z1129⟩,⟨(R u44 Z2152 44),(R Z6499 u94 94),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3164 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R (R Z5032 u48 48) u112 112),Z459,Z459⟩,⟨Z1413,(R (R Z5974 u24 24) u88 88),Z1413,Z1413⟩,⟨(R Z2397 u112 112),(R (R Z6706 u116 116) u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3376,(R (R Z7544 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z659 79),Z5236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6135,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6872,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3637,(R Z7766 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,(R (R Z5499 u48 48) u112 112),Z952,Z952⟩,⟨Z2015,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2015,Z2015⟩,⟨(R Z2961 u122 122),(R Z7107 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z4887,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R (R (R Z5807 u48 48) u102 102) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,(R Z6558 u116 116),Z2229,Z2229⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7405 u24 24) u88 88),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z498,(R Z5081 u86 86),Z498,Z498⟩,⟨(R u90 Z1435 90),Z6016,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2524 49),(R Z6737 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z7581 u94 94) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z718 u94 94),(R Z5277 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1754 100),Z6176,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2739 113),(R Z6910 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4290 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,(R (R Z5649 u48 48) u112 112),Z986,Z986⟩,⟨Z2086,(R (R (R Z6399 u24 24) u88 88) u122 122),Z2086,Z2086⟩,⟨(R u127 Z3049 127),Z7184,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4924,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5839 u48 48) u112 112),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6595,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3258 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5140,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),Z6054,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2540 113),(R Z6792 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7628,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),Z5310,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6210,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2777,(R Z6968 u116 116),Z2777,Z2777⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R Z5371 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),(R Z6283 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4710 u48 48) u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1081,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1081,Z1081⟩,⟨(R u44 Z2137 44),Z6460,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7244 u94 94),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z420 1),Z4989,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,Z5918,Z1390,Z1390⟩,⟨Z2357,(R Z6663 u116 116),Z2357,Z2357⟩,⟨Z3320,(R (R Z7523 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z616 u108 108),Z5191,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6108,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6835 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,(R (R Z7712 u94 94) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1937,Z1937⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7087 u24 24) u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z244,(R Z4787 u86 86),Z244,Z244⟩,⟨(R Z1151 u24 24),(R (R (R Z5792 u48 48) u102 102) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,(R Z6512 u94 94),Z2156,Z2156⟩,⟨Z3183,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3183,Z3183⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z5051 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1421 90),Z5984,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6717 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z689,Z5245,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6144 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6881 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3644,Z7813,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z5601,Z966,Z966⟩,⟨(R Z2027 u104 104),(R (R Z6379 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,Z7133,Z2977,Z2977⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4899 u48 48) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),(R (R (R Z5813 u48 48) u102 102) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),(R Z6568 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7440 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5098 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1452,Z6023,Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R Z7586 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z722 u94 94),(R Z5282 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1786 u36 36),Z6184,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,(R Z6943 u116 116),Z2750,Z2750⟩,Z3701⟩⟩,⟨⟨⟨Z141,(R Z4306 u86 86),Z141,Z141⟩,⟨Z1004,Z5656,Z1004,Z1004⟩,⟨Z2105,Z6412,Z2105,Z2105⟩,⟨(R u127 Z3057 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,Z4934,Z364,Z364⟩,⟨Z1341,(R (R Z5848 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2318,(R Z6604 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3263 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z562,Z5146,Z562,Z562⟩,⟨Z1504,Z6068,Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,(R (R Z7636 u94 94) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5343 u86 86) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6220,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2790,Z6980,Z2790,Z2790⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5384 u86 86) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1925,(R (R Z6296 u24 24) u88 88),Z1925,Z1925⟩,⟨(R u127 Z2852 127),Z7072,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4749,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1085,(R (R Z5728 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2144,(R Z6482 u116 116),Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z7290 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5003 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z5955,Z1399,Z1399⟩,⟨Z2368,(R Z6670 u122 122),Z2368,Z2368⟩,⟨Z3327,(R (R Z7529 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R Z5196 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R (R Z6116 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6844,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7728 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u86 86),(R Z5416 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1941,(R (R Z6363 u24 24) u88 88),Z1941,Z1941⟩,⟨(R u49 Z2921 49),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z263,(R Z4798 u86 86),Z263,Z263⟩,⟨Z1171,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1171,Z1171⟩,⟨Z2180,Z6535,Z2180,Z2180⟩,⟨Z3196,(R Z7363 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z486,(R Z5057 u86 86),Z486,Z486⟩,⟨Z1426,Z5996,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6723,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3415,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3415,Z3415⟩⟩,⟨⟨Z695,Z5251,Z695,Z695⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,Z5607,Z972,Z972⟩,⟨Z2034,(R (R Z6388 u24 24) u88 88),Z2034,Z2034⟩,⟨(R Z2989 u26 26),(R Z7142 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4910,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5819 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u44 Z2245 44),Z6578,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3250 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z507,(R Z5129 u102 102),Z507,Z507⟩,⟨Z1470,Z6032,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7605 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z5296,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),Z6194,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2761,(R (R Z6950 u24 24) u88 88),Z2761,Z2761⟩,Z3725⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4354 u48 48) u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5662,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2112,Z6419,Z2112,Z2112⟩,⟨Z3068,(R (R Z7206 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z378 u24 24),(R Z4940 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R (R Z5857 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2329,Z6622,Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z5162 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1514,Z6079,Z1514,Z1514⟩,⟨(R u49 Z2548 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3560,Z7644,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5354 u86 86) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1874,Z6228,Z1874,Z1874⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6998 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z5361 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,Z6248,Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R (R Z7019 u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z177 100),Z4630,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1048,(R (R Z5689 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2121,Z6442,Z2121,Z2121⟩,⟨Z3086,(R (R Z7213 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4950 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1376,(R (R Z5865 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2344,(R Z6632 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3294 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z602,Z5177,Z602,Z602⟩,⟨Z1553,Z6095,Z1553,Z1553⟩,⟨(R u113 Z2574 113),Z6812,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3579,(R Z7669 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5389 u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z6344,Z1930,Z1930⟩,⟨Z2876,(R Z7079 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4764 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R (R Z5748 u48 48) u112 112),Z1096,Z1096⟩,⟨(R u44 Z2149 44),(R Z6495 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3154 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,Z5964,Z1404,Z1404⟩,⟨Z2393,Z6696,Z2393,Z2393⟩,⟨Z3359,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5204 u48 48) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u94 94),Z6131,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2654,(R Z6862 u122 122),Z2654,Z2654⟩,⟨Z3632,Z7755,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4034 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z949,Z5492,Z949,Z949⟩,⟨Z1978,(R (R Z6371 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R Z7100 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,(R (R (R Z4872 u48 48) u102 102) u112 112),Z275,Z275⟩,⟨Z1181,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1181,Z1181⟩,⟨(R (R Z2188 u108 108) u122 122),Z6548,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3211,(R (R Z7401 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z495 90),Z5072,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1432 90),Z6008,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2514 49),(R Z6730 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z5264 u48 48) u112 112),Z710,Z710⟩,⟨Z1737,(R Z6168 u122 122),Z1737,Z1737⟩,⟨(R u113 Z2732 113),(R Z6898 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4266 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,Z5636,Z980,Z980⟩,⟨(R Z2053 u36 36),(R (R Z6395 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3025 63),(R Z7170 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4919,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1322 90),(R (R Z5833 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6590 u116 116),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3255 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5136,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1494 u94 94),(R (R Z6047 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2537 113),Z6783,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,(R (R Z7617 u104 104) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5307 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z6200,Z1808,Z1808⟩,⟨Z2774,(R (R (R Z6956 u24 24) u88 88) u116 116),Z2774,Z2774⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),(R Z5366 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1913,Z6264,Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R Z7034 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4658 u48 48) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1072 u86 86),(R (R Z5704 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2134,(R Z6450 u94 94),Z2134,Z2134⟩,⟨(R (R Z3119 u116 116) u122 122),Z7223,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z406,(R Z4982 u102 102),Z406,Z406⟩,⟨Z1383,(R (R Z5871 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2353,Z6659,Z2353,Z2353⟩,⟨(R Z3316 u112 112),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5187 u48 48) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6102,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6818 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3595,(R Z7685 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R Z885 u26 26),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1934,(R (R Z6352 u24 24) u88 88),Z1934,Z1934⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z7084 u24 24) u88 88) u94 94),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4775 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5752,Z1141,Z1141⟩,⟨Z2153,(R Z6500 u94 94),Z2153,Z2153⟩,⟨(R u127 Z3165 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,(R (R Z5038 u48 48) u112 112),Z472,Z472⟩,⟨Z1414,(R (R Z5976 u24 24) u88 88),Z1414,Z1414⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6710 u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3378,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),(R Z5238 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,(R Z6873 u122 122),Z2669,Z2669⟩,⟨Z3639,(R (R Z7767 u116 116) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4106 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R (R Z5504 u48 48) u112 112),Z960,Z960⟩,⟨Z2016,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2016,Z2016⟩,⟨Z2966,(R Z7126 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4890 u48 48) u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R Z5809 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,(R Z6559 u116 116),Z2230,Z2230⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R (R Z7408 u24 24) u88 88) u116 116),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1436 90),(R Z6018 u116 116),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2525 113),Z6738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7582 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z719,(R Z5278 u102 102),Z719,Z719⟩,⟨(R Z1763 u102 102),(R (R Z6178 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6914 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4294 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,Z5650,Z990,Z990⟩,⟨Z2095,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4926,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5843 u48 48) u112 112),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2295,Z6596,Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5141,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z6059 u94 94),Z1499,Z1499⟩,⟨Z2541,(R (R Z6793 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3538,(R Z7629 u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6211,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2778,Z6972,Z2778,Z2778⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),(R Z5372 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u102 102),Z6288,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7065 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z188,(R (R Z4714 u48 48) u112 112),Z188,Z188⟩,⟨Z1082,(R Z5722 u102 102),Z1082,Z1082⟩,⟨(R u44 Z2138 44),(R Z6466 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7245 u94 94) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4990,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z5919,Z1392,Z1392⟩,⟨Z2358,Z6666,Z2358,Z2358⟩,⟨Z3324,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z617 u108 108),Z5192,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6111,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6837 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R (R Z7715 u94 94) u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z889 u26 26),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1938,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1938,Z1938⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z247,(R (R Z4790 u86 86) u102 102),Z247,Z247⟩,⟨(R Z1153 u24 24),(R Z5793 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2167,(R Z6520 u94 94),Z2167,Z2167⟩,⟨Z3189,(R Z7332 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5052 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1422 90),(R Z5986 u94 94),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6718,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z690,Z5246,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),(R (R Z6882 u116 116) u122 122),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3647,(R (R (R Z7831 u104 104) u116 116) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,(R (R Z5604 u48 48) u112 112),Z967,Z967⟩,⟨(R Z2028 u104 104),(R (R Z6380 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2986,(R Z7134 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z300,(R (R Z4900 u48 48) u112 112),Z300,Z300⟩,⟨(R u90 Z1267 90),(R Z5814 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),Z6571,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3247 63),Z7445,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z503,Z5116,Z503,Z503⟩,⟨Z1454,(R Z6026 u122 122),Z1454,Z1454⟩,⟨(R u113 Z2529 113),(R Z6747 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R Z7590 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z723 u94 94),(R Z5283 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1787 u36 36),Z6188,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,(R (R Z6947 u24 24) u88 88),Z2753,Z2753⟩,Z3703⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4308 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1010,(R (R Z5659 u48 48) u112 112),Z1010,Z1010⟩,⟨Z2107,Z6414,Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R (R Z7203 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,Z4935,Z366,Z366⟩,⟨Z1343,(R (R Z5849 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2319,Z6608,Z2319,Z2319⟩,⟨Z3264,(R (R Z7504 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z565,Z5147,Z565,Z565⟩,⟨Z1508,Z6071,Z1508,Z1508⟩,⟨(R u49 Z2545 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3555,(R (R Z7640 u94 94) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6222 u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R Z2800 u102 102),(R (R Z6989 u94 94) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5385 u86 86) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1926,Z6298,Z1926,Z1926⟩,⟨Z2855,Z7074,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),Z4751,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1086,Z5736,Z1086,Z1086⟩,⟨Z2145,(R Z6483 u116 116),Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5008 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5959,Z1400,Z1400⟩,⟨(R Z2369 u48 48),(R Z6672 u122 122),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3328,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),(R Z5197 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),Z6118,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6846,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R (R (R Z7731 u94 94) u116 116) u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5417 u86 86),Z917,Z917⟩,⟨Z1942,(R (R Z6364 u24 24) u88 88),Z1942,Z1942⟩,⟨(R u49 Z2930 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z267,Z4838,Z267,Z267⟩,⟨(R Z1176 u88 88),(R Z5799 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6536,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3197,(R Z7392 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z488 90),Z5061,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1427,Z5998,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6724 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R (R (R Z7561 u24 24) u88 88) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z702,(R (R Z5254 u48 48) u112 112),Z702,Z702⟩,⟨(R Z1733 u36 36),(R Z6159 u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2718 49),Z6888,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4182,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z973,(R (R (R Z5621 u48 48) u102 102) u112 112),Z973,Z973⟩,⟨Z2040,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2040,Z2040⟩,⟨(R Z2990 u26 26),Z7148,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4912 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R (R Z5824 u48 48) u112 112),Z1280,Z1280⟩,⟨(R u44 Z2246 44),Z6579,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3251 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,Z5130,Z512,Z512⟩,⟨Z1471,Z6035,Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6766,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7611 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),Z5297,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),Z6195,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2767,(R (R Z6951 u24 24) u88 88),Z2767,Z2767⟩,Z3726⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4454 u48 48) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5673 u102 102),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2113,Z6426,Z2113,Z2113⟩,⟨Z3071,(R (R Z7207 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z380,(R Z4941 u86 86),Z380,Z380⟩,⟨Z1369,(R (R Z5858 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2330,Z6623,Z2330,Z2330⟩,⟨(R u63 Z3271 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z5163 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1515,Z6080,Z1515,Z1515⟩,⟨(R u49 Z2549 49),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3561,(R Z7645 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z757 79),(R Z5355 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1879,(R Z6230 u122 122),Z1879,Z1879⟩,⟨(R (R Z2804 u86 86) u102 102),Z6999,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z5362 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1896,Z6255,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z7020 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z179,(R (R Z4634 u48 48) u112 112),Z179,Z179⟩,⟨Z1063,Z5692,Z1063,Z1063⟩,⟨Z2122,Z6444,Z2122,Z2122⟩,⟨(R u44 Z3087 44),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4951 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1377,Z5868,Z1377,Z1377⟩,⟨Z2345,(R Z6640 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3295 127),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z605,(R (R Z5179 u48 48) u112 112),Z605,Z605⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6096,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6815 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3587,(R (R Z7670 u104 104) u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,(R Z6346 u122 122),Z1931,Z1931⟩,⟨(R Z2881 u24 24),Z7080,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),Z4766,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),(R (R Z5749 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2150 44),(R Z6496 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3162 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5026 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z5968,Z1411,Z1411⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6700 u122 122),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3373,(R (R Z7542 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z657 79),(R Z5206 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6132,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2656,(R Z6867 u104 104),Z2656,Z2656⟩,⟨Z3633,(R Z7758 u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,Z5493,Z950,Z950⟩,⟨Z2001,(R (R Z6372 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z7104 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,(R (R Z4879 u48 48) u112 112),Z284,Z284⟩,⟨Z1235,(R Z5804 u102 102),Z1235,Z1235⟩,⟨Z2189,Z6555,Z2189,Z2189⟩,⟨Z3217,(R (R Z7403 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z496,(R (R Z5079 u86 86) u102 102),Z496,Z496⟩,⟨(R u90 Z1433 90),Z6014,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3455,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z712,Z5266,Z712,Z712⟩,⟨(R u100 Z1752 100),Z6172,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2733 113),Z6899,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4270 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,(R (R Z5643 u48 48) u112 112),Z984,Z984⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z6396 u24 24) u88 88),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4920,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1328 90),(R (R Z5834 u48 48) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6591 u116 116),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3256 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z545 79),Z5137,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1495 u94 94),(R (R Z6048 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2538 113),Z6789,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3527,Z7621,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5308 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z6203,Z1817,Z1817⟩,⟨Z2775,(R (R Z6957 u24 24) u88 88),Z2775,Z2775⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,Z6272,Z1917,Z1917⟩,⟨(R u127 Z2840 127),(R (R Z7035 u116 116) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4678 u48 48) u112 112),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1074 u86 86),Z5706,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,Z6455,Z2135,Z2135⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7227 u94 94),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4987 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5874,Z1388,Z1388⟩,⟨Z2354,Z6660,Z2354,Z2354⟩,⟨Z3317,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5188 u48 48) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6103,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6829 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3596,(R Z7687 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z886 u26 26),(R Z5405 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1935,(R (R Z6354 u24 24) u88 88),Z1935,Z1935⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7085 u24 24) u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4777,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R Z5789 u102 102),Z1142,Z1142⟩,⟨Z2154,(R Z6504 u94 94),Z2154,Z2154⟩,⟨(R u127 Z3166 127),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z480 u26 26),Z5040,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1417 u26 26),Z5978,(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6712 u122 122),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3380,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z671,Z5240,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6139,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6878 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3641,(R (R Z7800 u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,(R (R Z5505 u48 48) u112 112),Z964,Z964⟩,⟨(R Z2024 u104 104),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2968,Z7129,Z2968,Z2968⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4894 u48 48) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2235,Z6564,Z2235,Z2235⟩,⟨(R Z3227 u94 94),(R (R Z7409 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z500,(R Z5085 u86 86),Z500,Z500⟩,⟨Z1445,(R Z6019 u116 116),Z1445,Z1445⟩,⟨(R u113 Z2526 113),Z6742,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R Z7584 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z720 u94 94),(R Z5279 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,(R (R Z6180 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,(R Z5654 u102 102),Z998,Z998⟩,⟨Z2096,Z6404,Z2096,Z2096⟩,⟨(R u127 Z3051 127),Z7198,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R Z4928 u102 102),Z349,Z349⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5845,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2300,(R Z6598 u122 122),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5144 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,Z6063,Z1502,Z1502⟩,⟨(R u49 Z2542 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3539,(R Z7630 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z748 79),(R Z5325 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6212,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2779,Z6974,Z2779,Z2779⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R Z5382 u86 86) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1922 u102 102),(R Z6292 u122 122),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,(R (R Z4718 u48 48) u112 112),Z194,Z194⟩,⟨Z1083,(R Z5723 u102 102),Z1083,Z1083⟩,⟨(R u44 Z2139 44),Z6470,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3124,(R Z7287 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),Z4991,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5947,Z1393,Z1393⟩,⟨Z2365,Z6667,Z2365,Z2365⟩,⟨Z3325,(R (R Z7527 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),(R Z5193 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6840,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R (R (R Z7717 u94 94) u104 104) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z904 90),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1939,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1939,Z1939⟩,⟨Z2912,(R (R Z7089 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z261,(R (R (R Z4795 u48 48) u86 86) u112 112),Z261,Z261⟩,⟨Z1167,(R Z5796 u102 102),Z1167,Z1167⟩,⟨Z2169,(R Z6528 u94 94),Z2169,Z2169⟩,⟨Z3194,(R (R Z7346 u94 94) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z484 u26 26),Z5054,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1423 90),Z5992,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6720 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z3412,Z3412⟩⟩,⟨⟨Z691,Z5247,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6883 u122 122),Z2700,Z2700⟩,⟨Z3651,(R Z7839 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,⟨Z969,Z5605,Z969,Z969⟩,⟨Z2029,(R (R Z6386 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2987 u26 26),Z7135,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4905 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R Z5815 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),Z6572,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3248 127),Z7484,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z504 90),Z5125,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1464,(R Z6028 u122 122),Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z7595,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5288 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z6191 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2755,Z2755⟩,Z3704⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4310 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5660,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2108,Z6415,Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4936,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,(R (R Z5853 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2326,Z6616,Z2326,Z2326⟩,⟨(R u63 Z3266 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,(R Z5160 u102 102),Z579,Z579⟩,⟨Z1509,(R Z6076 u104 104),Z1509,Z1509⟩,⟨(R u49 Z2546 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3557,(R Z7641 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z753 79),(R Z5350 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z6226,Z1871,Z1871⟩,⟨(R Z2801 u86 86),Z6993,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1927,Z6302,Z1927,Z1927⟩,⟨Z2859,(R Z7075 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),(R Z4752 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,Z5737,Z1093,Z1093⟩,⟨Z2146,Z6486,Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R Z7296 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5009,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5960,Z1401,Z1401⟩,⟨Z2380,(R Z6691 u116 116),Z2380,Z2380⟩,⟨Z3352,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5199 u86 86) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),Z6120,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6847 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z7741 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R (R (R Z5477 u48 48) u102 102) u112 112),Z922,Z922⟩,⟨Z1943,(R (R Z6366 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u49 Z2932 49),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z270,(R (R Z4855 u48 48) u112 112),Z270,Z270⟩,⟨(R Z1177 u88 88),(R Z5800 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6539,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3199,(R (R Z7398 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z489,Z5062,Z489,Z489⟩,⟨Z1429,Z6000,Z1429,Z1429⟩,⟨(R u49 Z2509 49),Z6727,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z7562 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z704,Z5257,Z704,Z704⟩,⟨(R Z1734 u36 36),Z6162,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2719 49),Z6891,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4190 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z974,(R Z5623 u102 102),Z974,Z974⟩,⟨Z2046,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2046,Z2046⟩,⟨(R Z2991 u26 26),(R Z7149 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4913,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,Z5826,Z1287,Z1287⟩,⟨(R u44 Z2252 44),Z6580,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3252 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5131,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,Z6040,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z7612 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5299 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1798 100),Z6196,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2768,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2768,Z2768⟩,Z3727⟩⟩,⟨⟨⟨Z173,Z4470,Z173,Z173⟩,⟨Z1023,(R Z5677 u102 102),Z1023,Z1023⟩,⟨Z2115,Z6428,Z2115,Z2115⟩,⟨Z3073,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z390,(R (R Z4943 u86 86) u102 102),Z390,Z390⟩,⟨Z1370,(R (R Z5859 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2339,Z6624,Z2339,Z2339⟩,⟨(R u63 Z3273 63),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z586,(R Z5164 u102 102),Z586,Z586⟩,⟨Z1516,Z6087,Z1516,Z1516⟩,⟨(R u49 Z2550 49),(R Z6807 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R Z7660 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z5356 u86 86),Z758,Z758⟩,⟨Z1885,(R Z6232 u122 122),Z1885,Z1885⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7006 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R (R Z5364 u86 86) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z6256,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z7024 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4636 u48 48) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1070 u86 86),(R (R Z5694 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2131,(R Z6446 u122 122),Z2131,Z2131⟩,⟨(R u44 Z3091 44),Z7219,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4962 u48 48) u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1381,(R (R Z5869 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2347,(R Z6648 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3297 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z608,(R (R Z5183 u48 48) u112 112),Z608,Z608⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6098 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6816,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3591,(R Z7671 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5399 u48 48) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,(R Z6348 u122 122),Z1932,Z1932⟩,⟨(R Z2883 u24 24),(R (R Z7082 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1102 u24 24),Z5750,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u44 Z2151 44),(R Z6498 u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3163 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,(R Z5027 u102 102),Z455,Z455⟩,⟨Z1412,Z5970,Z1412,Z1412⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6703 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3375,(R (R (R Z7543 u24 24) u88 88) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z658 79),(R Z5207 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z6134,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2665,(R (R Z6868 u104 104) u122 122),Z2665,Z2665⟩,⟨Z3635,(R Z7765 u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4058 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z951,(R (R Z5495 u48 48) u112 112),Z951,Z951⟩,⟨Z2002,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2002,Z2002⟩,⟨(R u113 Z2958 113),Z7105,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4885 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1257 u26 26),(R Z5805 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2191 44),Z6556,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3224 u122 122),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u90 Z497 90),(R Z5080 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1434 90),Z6015,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2518 49),Z6735,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7578 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z715,Z5267,Z715,Z715⟩,⟨(R u100 Z1753 100),Z6174,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2738 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4278 u86 86) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,(R (R Z5648 u48 48) u112 112),Z985,Z985⟩,⟨Z2083,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z7177 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4921 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5837,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6594,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3257 127),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5139 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),Z6051,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2539 113),Z6791,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3531,(R Z7627 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5309 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),Z6204,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2776,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2776,Z2776⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),(R Z5370 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),Z6280,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7039 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4694 u48 48) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1075,Z5707,Z1075,Z1075⟩,⟨Z2136,Z6456,Z2136,Z2136⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7241 u94 94) u104 104),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4988,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5887,Z1389,Z1389⟩,⟨Z2356,(R Z6662 u116 116),Z2356,Z2356⟩,⟨Z3318,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5189 u48 48) u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6104,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6833 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3598,(R (R Z7698 u94 94) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,(R (R (R Z5408 u48 48) u86 86) u112 112),Z887,Z887⟩,⟨Z1936,(R (R Z6356 u24 24) u88 88),Z1936,Z1936⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7086 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4780 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1150 u24 24),(R Z5791 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2155,(R Z6511 u94 94),Z2155,Z2155⟩,⟨Z3177,(R (R Z7318 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z481,(R (R Z5043 u48 48) u112 112),Z481,Z481⟩,⟨(R Z1418 u26 26),Z5980,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3392,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z688,(R (R Z5243 u48 48) u112 112),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6879,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3642,(R Z7801 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z965,(R Z5599 u102 102),Z965,Z965⟩,⟨(R Z2025 u104 104),(R (R Z6378 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2976,Z7131,Z2976,Z2976⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4898 u48 48) u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),(R Z6566 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R (R Z7410 u24 24) u88 88) u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z501 90),(R Z5086 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6744,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7585 u94 94) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5281 u48 48) u102 102) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1783,Z6182,Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4302 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z5655,Z999,Z999⟩,⟨Z2104,Z6411,Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R Z7199 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R (R Z4933 u48 48) u112 112),Z353,Z353⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5847 u48 48) u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2313,(R Z6600 u122 122),Z2313,Z2313⟩,⟨(R u127 Z3261 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5145,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z6067,Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3540,(R Z7635 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z750 79),(R Z5341 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6219,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2781,(R Z6975 u104 104),Z2781,Z2781⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u112 112),(R (R Z5383 u86 86) u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1923,(R (R Z6294 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z7069,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4747 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1084,(R Z5724 u102 102),Z1084,Z1084⟩,⟨(R u44 Z2140 44),Z6472,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3127 63),Z7288,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5001,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨Z2366,Z6668,Z2366,Z2366⟩,⟨Z3326,(R (R (R Z7528 u24 24) u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),(R Z5195 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6842,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R Z7722 u94 94) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z905 90),(R Z5415 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1940,(R (R Z6362 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u49 Z2920 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,(R Z4797 u86 86),Z262,Z262⟩,⟨Z1168,(R Z5797 u102 102),Z1168,Z1168⟩,⟨Z2171,(R (R Z6532 u94 94) u122 122),Z2171,Z2171⟩,⟨Z3195,(R (R Z7350 u94 94) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z485 u26 26),Z5055,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1424 90),Z5994,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6721,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3413,(R (R Z7555 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z694,(R Z5249 u102 102),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6155,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6886,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R (R Z7852 u116 116) u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4174 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z5606,Z970,Z970⟩,⟨Z2033,(R (R Z6387 u24 24) u88 88),Z2033,Z2033⟩,⟨(R Z2988 u26 26),(R Z7136 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4908,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1271 90),(R Z5816 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,(R Z6576 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3249 127),(R Z7486 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z505 90),Z5127,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1465,Z6031,Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6760,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R Z7598 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5294 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z6192 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2756,(R (R Z6949 u24 24) u88 88),Z2756,Z2756⟩,Z3706⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4311 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5661,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2110,Z6416,Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4939 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,Z5855,Z1356,Z1356⟩,⟨Z2328,(R Z6619 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3268 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1510,Z6078,Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3559,(R (R Z7642 u94 94) u122 122),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z754 79),(R Z5352 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,Z6227,Z1873,Z1873⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6994 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5387 u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,(R Z6308 u94 94),Z1928,Z1928⟩,⟨Z2860,Z7076,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z221 65),Z4756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1094,(R (R Z5739 u48 48) u112 112),Z1094,Z1094⟩,⟨(R u44 Z2147 44),(R Z6490 u122 122),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3152 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5010,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5962,Z1402,Z1402⟩,⟨Z2381,Z6694,Z2381,Z2381⟩,⟨Z3355,(R (R (R Z7536 u24 24) u88 88) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z647 79),(R Z5200 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6124,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2645 u116 116),(R Z6855 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,Z7746,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R (R Z5484 u48 48) u112 112),Z941,Z941⟩,⟨Z1944,(R (R Z6368 u24 24) u88 88),Z1944,Z1944⟩,⟨(R u113 Z2952 113),Z7097,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z272,Z4857,Z272,Z272⟩,⟨(R Z1179 u88 88),(R Z5801 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6540,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3200,(R (R Z7399 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u90 Z491 90),(R Z5064 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1430,Z6006,Z1430,Z1430⟩,⟨(R u49 Z2510 49),(R Z6728 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3420,Z3420⟩⟩,⟨⟨Z706,(R Z5259 u102 102),Z706,Z706⟩,⟨(R Z1735 u36 36),Z6163,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2727 113),Z6893,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4238 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z978,(R (R Z5628 u48 48) u112 112),Z978,Z978⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R (R Z6392 u24 24) u88 88) u116 116),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3018,Z7150,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),Z4916,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1316 90),(R (R Z5828 u48 48) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2258 44),Z6587,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3253 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5134 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1491,Z6043,Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R Z6778 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,(R Z7614 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),Z5300,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),Z6198,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2769,(R (R Z6953 u24 24) u88 88),Z2769,Z2769⟩,Z3729⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4498 u48 48) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1025,(R Z5678 u102 102),Z1025,Z1025⟩,⟨Z2116,Z6436,Z2116,Z2116⟩,⟨Z3082,(R (R Z7211 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4948 u48 48) u86 86) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,(R (R Z5863 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2342,(R Z6626 u122 122),Z2342,Z2342⟩,⟨(R u127 Z3291 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z593,(R (R Z5168 u48 48) u112 112),Z593,Z593⟩,⟨Z1520,(R Z6090 u116 116),Z1520,Z1520⟩,⟨(R u49 Z2551 49),Z6808,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7665,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1892,(R (R Z6238 u24 24) u88 88),Z1892,Z1892⟩,⟨Z2806,(R Z7009 u104 104),Z2806,Z2806⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28589 ok28589)

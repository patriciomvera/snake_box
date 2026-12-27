import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657838145) (lf 7453250299084138692628) (lf 57349)) (node (lf 33537050976269) (lf 981897981551394894) (lf 8560235113882099269700) (lf 33537050976269)) (node (lf 136901614297269) (lf 819754092523339828) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 1044957720505810986) (lf 1990885) (lf 1990885))) (node (node (lf 13745036271623) (lf 3244337) (lf 765702103854563364) (lf 13745036271623)) (node (lf 88255274414894044227608610) (lf 9150512881256066826256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 13825114190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1099000917779185732) (lf 1925227) (lf 1925227))) (node (node (lf 1171591) (lf 3490135) (lf 801734196187250730) (lf 1171591)) (node (lf 7315234829) (lf 9150566928849641881624) (lf 7315234829) (lf 7315234829)) (node (lf 12396716473473078771728) (lf 122609103093823) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 7231790284410349322248) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 13087408144) (lf 1098976173398786098) (lf 810733704834072708)) (node (lf 64325255864357) (lf 98960341893160) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 1004400583371014164) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 666609714691473420) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1138823) (lf 3318163) (lf 7748461254658811691028) (lf 1138823)) (node (lf 8117288054694580748428) (lf 684626312492679184) (lf 9003002010946742485066) (lf 8117288054694580748428)) (node (lf 102816351084699) (lf 138550545711156) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 97863783145522) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3506491) (lf 990882084149493796) (lf 1138699)) (node (lf 12282290311) (lf 837753097467265048) (lf 12282290311) (lf 12282290311)) (node (lf 1630405) (lf 136353804124246) (lf 1630405) (lf 1630405)) (node (lf 110016824881924623630630956) (lf 1004418179181199434) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79724123619464) (lf 3162467) (lf 882798990822244394) (lf 79724123619464)) (node (lf 15973302414) (lf 6862999529118679597084) (lf 15973302414) (lf 15973302414)) (node (lf 981902380672499858) (lf 1004410478170505224) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 7231871349203642138632) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 94560953106467) (lf 891813886658396216) (lf 14429905047)) (node (lf 134702322458773) (lf 119852807749672) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718605853) (lf 1004423673115541524) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 765688909715030028) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 8117450179329202356244) (lf 2483200005)) (node (lf 1826977) (lf 79169132494864) (lf 1826977) (lf 1826977)) (node (lf 35738221977645) (lf 1008908577555349562) (lf 35738221977645) (lf 35738221977645)) (node (lf 7986815079) (lf 1099000916973879352) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3293509) (lf 7231889380094826070054) (lf 13624500363)) (node (lf 57728185999397) (lf 819738700702728216) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328519692063694914) (lf 8265105228598277226574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3342701) (lf 990889780730888242) (lf 12013756563)) (node (lf 1466419) (lf 113260167282716) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 1099000913752653832) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 801715507710803976) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 981883680853491747) (lf 990899676335603772) (lf 12416393367)) (node (lf 101717107859607) (lf 981902372551442472) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295900) (lf 1004413778584485924) (lf 138553499295900) (lf 138553499295900)) (node (lf 1153060609606975708) (lf 1098955282677465100) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 1098959680724140052) (lf 2617319431)) (node (lf 6510092321) (lf 9150422809263519252496) (lf 6510092321) (lf 6510092321)) (node (lf 516151) (lf 15033172032) (lf 516151) (lf 516151)) (node (lf 62129454243881) (lf 1004411581708681284) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 95118293049477) (lf 3178833) (lf 882796791798988838) (lf 95118293049477)) (node (lf 12550758539) (lf 123155503644696) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1135030259721961556) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175186152) (lf 134148204101727) (lf 16175186152) (lf 16175186152))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 9002902918560800620594) (lf 83418980732527781374738436)) (node (lf 8929061901273685835922) (lf 8855446047466539712540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040033) (lf 1004413776973873164) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515496) (lf 8560172030501967134728) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107389979) (lf 13826023502) (lf 1099005860212703292) (lf 6107389979)) (node (lf 66524816023607) (lf 1008900880973955116) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450596896) (lf 1004411579695415334) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 738671706776043540) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548869) (lf 17249018097) (lf 765693307761541140) (lf 548869)) (node (lf 85837127537679366701088780) (lf 123151745450019) (lf 990899677409542212) (lf 85837127537679366701088780)) (node (lf 1116994424628740248) (lf 8855274923874838855732) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990887) (lf 1004403883919212594) (lf 1990887) (lf 1990887))) (node (node (lf 9739988966106397196292) (lf 3277107) (lf 9002812838871671652388) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 8855401004873196158992) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 131955220676686) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3440987) (lf 828755793951522858) (lf 9346855575561)) (node (lf 59927477723149) (lf 774704900767809564) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757764691) (lf 1004379691844468744) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 666607518889443336) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 10939990040) (lf 101160438956088) (lf 3691192343)) (node (lf 64325524299797) (lf 100059853537320) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 122605479100436) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 7748299120674179547148) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1597579) (lf 3227913) (lf 891794094777925652) (lf 1597579)) (node (lf 990879889489035404) (lf 702640709391581200) (lf 1099005860212703312) (lf 990879889489035404)) (node (lf 137451504287898) (lf 8855401024664405458996) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3277117) (lf 7748515306650433257508) (lf 2885804043)) (node (lf 22542605918217) (lf 1080947480969150488) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630345) (lf 138553095848026) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314358828) (lf 1044957722653294666) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1812111379) (lf 3309923) (lf 882798992701292586) (lf 1812111379)) (node (lf 7583670313) (lf 9297969746852769595420) (lf 7583670313) (lf 7583670313)) (node (lf 51132995625029) (lf 1004413776705437704) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576181) (lf 8560036922513145774088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143619751945) (lf 107214866432040) (lf 8560235107285029503032) (lf 18143619751945)) (node (lf 1098977826827436180) (lf 138546787123240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718556701) (lf 122605479493652) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558109) (lf 801717704855011340) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 891794095449096212) (lf 10000343173)) (node (lf 1237135) (lf 1080943082922639376) (lf 1237135) (lf 1237135)) (node (lf 68723839311917) (lf 117660227125306) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986798663) (lf 122608834625596) (lf 7986798663) (lf 7986798663))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 8560090982201348735014) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 8043618169236979400728) (lf 7046766601) (lf 7046766601)) (node (lf 129207314800843) (lf 9150593980134220103758) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958095) (lf 1098993765584617535) (lf 1958095) (lf 1958095))) (node (node (lf 1220629) (lf 3195253) (lf 7305793456577180106802) (lf 1220629)) (node (lf 92487031319405306755432466) (lf 123155772080156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672326) (lf 1004392886252634124) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 8117396129536604045320) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094446217) (lf 13087752250) (lf 108858899480636) (lf 101715094446217)) (node (lf 828762948696850582) (lf 1135039055815114792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778327) (lf 990882084351082532) (lf 778327) (lf 778327)) (node (lf 140754468896988) (lf 7748515293456293724172) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 9003001981259928535060) (lf 4764917767)) (node (lf 10805780625) (lf 1080943082922835984) (lf 10805780625) (lf 10805780625)) (node (lf 565315) (lf 963883575726948416) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 107758515519556) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 774704907479523466) (lf 3293521) (lf 9002893904764476096550) (lf 774704907479523466)) (node (lf 4094009387) (lf 7896134288639582126104) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644899552838074382) (lf 9150566962934502342742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 6124949611188743929864) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 945853783786258482) (lf 83418980840616371656237060)) (node (lf 31339638579221) (lf 837764092583575592) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1004423672578670604) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199416) (lf 1098953083654373384) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698127515) (lf 14631329882) (lf 7748524331441874059332) (lf 14698127515)) (node (lf 35737953542185) (lf 113261241024556) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564941984) (lf 1004423674323501094) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 738671709997269012) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 7453286327881157722132) (lf 155659)) (node (lf 86322065875085) (lf 138551552344148) (lf 1098986069003436100) (lf 86322065875085)) (node (lf 33539064487979) (lf 1080962874132135988) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 882803389875388466) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098951421956) (lf 3359031) (lf 8560118002699601379364) (lf 9740061028098951421956)) (node (lf 1026919682631049378) (lf 9150666003643397701648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664488512300269574) (lf 14630469716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 1044943972181205062) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 3277149) (lf 882798990016872490) (lf 44531361882121)) (node (lf 11611226252) (lf 10469310492) (lf 11611226252) (lf 11611226252)) (node (lf 102158438020456222141603906) (lf 1004392885984198664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 738665109706276872) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 101162318004280) (lf 5838921751)) (node (lf 101716973740181) (lf 1116992771199516712) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 891794096455729172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 738667311950757900) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 3178765) (lf 990873288056471572) (lf 1089541)) (node (lf 221207) (lf 85771570872336) (lf 1098993765584830546) (lf 221207)) (node (lf 35738222026797) (lf 12214337590) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 1004411580903374904) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033517067) (lf 3440961) (lf 909817291930681380) (lf 5033517067)) (node (lf 7046766631) (lf 774702703086764056) (lf 7046766631) (lf 7046766631)) (node (lf 15637979273) (lf 136355548954736) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 1099000918181838922) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 3228009) (lf 1098971775352274986) (lf 3422773267)) (node (lf 4362412049) (lf 102265050841116) (lf 4362412049) (lf 4362412049)) (node (lf 46734814781461) (lf 990866691188293640) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 8560054936911655288840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428900450345598996) (lf 5637472291) (lf 9003002001051137835064) (lf 10330428900450345598996)) (node (lf 30239992635415) (lf 16107044904) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 1004396186398179364) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 828739302619283468) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 909808493958610964) (lf 11074117765)) (node (lf 2214830105) (lf 774698305040252944) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810909) (lf 138550948364346) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 122609640030268) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 828753596270444582) (lf 9887652997285959254020)) (node (lf 10994736881380184383522) (lf 981868287690801176) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1053955576127045770) (lf 1008923970718318676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 1044957723861254236) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46732801122323) (lf 3252619) (lf 8117450195821876772914) (lf 46732801122323)) (node (lf 102816485367955) (lf 7896134290838605381660) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577650899) (lf 1004403881369075724) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 74772159889416) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780617) (lf 524323) (lf 127550328799292) (lf 10805780617)) (node (lf 1107986125593821334) (lf 837764092986343468) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 122606553235492) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 9002893890470824935436) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 319523) (lf 123154966773776) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 981902372551442496) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 990899676537126980) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723147) (lf 3227987) (lf 91266713518118) (lf 5301723147)) (node (lf 33538124898317) (lf 1008889885857841176) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 7231754255613330292744) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 3408255) (lf 1098976173398556722) (lf 86321931657349)) (node (lf 64325524299827) (lf 94563637493800) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398212635) (lf 122604942622732) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130745) (lf 8560280116893024223240) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698373275) (lf 16107462768) (lf 8117477227315245695044) (lf 14698373275)) (node (lf 66524279119913) (lf 136350985551916) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 1004400584847409194) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 747678907372978196) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 801722104780570644) (lf 1106053)) (node (lf 121506840682645) (lf 1080983770423492698) (lf 1098987168515063878) (lf 121506840682645)) (node (lf 94902964506261946789871642) (lf 119858847760436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 122607492530226) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3277113) (lf 891802890870947876) (lf 84122371432581)) (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 14430101703) (lf 16912449620) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 1098987168514957382) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3440993) (lf 93465736609834) (lf 79724190736521)) (node (lf 16040419495) (lf 774704902110019612) (lf 16040419495) (lf 16040419495)) (node (lf 133605361377491) (lf 1004403881100640264) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 9002749773083725561864) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 107212853379100) (lf 8117450199120411656248) (lf 12282159251)) (node (lf 134702322573461) (lf 524328) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 122605479264276) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 8560036924712169029644) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 927841584434233398) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369543845) (lf 1004423675531460664) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3178821) (lf 990882085223497764) (lf 13624254603)) (node (lf 3825541157) (lf 98966247473176) (lf 3825541157) (lf 3825541157)) (node (lf 58829979639883) (lf 1008919572671791182) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 14966161488) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3195245) (lf 891810587452342322) (lf 12013707411)) (node (lf 1369155862324903952) (lf 10469507100) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 64327672045589) (lf 74774039224328) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498612) (lf 7231925392399170682888) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84122774184073) (lf 107213926957100) (lf 891820483057057852) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 1080977167783411752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 882795693293994020) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658288700) (lf 76971183144972) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 945837291111841812) (lf 13221798021)) (node (lf 2214797329) (lf 8855247882485865283600) (lf 2214797329) (lf 2214797329)) (node (lf 95509714816837451367415836) (lf 13825065024) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781927) (lf 7248535612) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3342667) (lf 882796790993616934) (lf 95118293049483)) (node (lf 11611234443) (lf 113259898847256) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 1008926169741606996) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 127550597431391) (lf 7584194641) (lf 7584194641))) (node (node (lf 46730922074117) (lf 3449251) (lf 7453376416366379712562) (lf 46730922074117)) (node (lf 6863008549520194945170) (lf 1008892084881096732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711950551) (lf 1004410478438940684) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 1098953083654209544) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 117660831105088) (lf 115455969345596) (lf 3959660571)) (node (lf 31339772813337) (lf 11543248940) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555735073) (lf 1004400584578973734) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105591) (lf 9002956940865608237068) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 8560036937906308562980) (lf 11208417415)) (node (lf 1368227) (lf 927820693713305616) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1135030259721961536) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 107759387836479) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187983) (lf 3490133) (lf 8560280133385698639910) (lf 1187983)) (node (lf 3020201997) (lf 8265105198911463276568) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 122605479125012) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 6051198663690790535176) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 1597475) (lf 990889781804892210) (lf 6641530511650192507012)) (node (lf 33538930286629) (lf 1080958476085461032) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 1004392886789505044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114361) (lf 1098953083654602760) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237069845) (lf 16912449571) (lf 1044942872669454404) (lf 51129237069845)) (node (lf 66524816023577) (lf 8855419034664868462636) (lf 66524816023577) (lf 66524816023577)) (node (lf 876579) (lf 1004410480452206634) (lf 876579) (lf 876579)) (node (lf 8658034785) (lf 9002758786880050085908) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 765693305882492948) (lf 90117)) (node (lf 51129237020685) (lf 1008919579315667022) (lf 945863681135755332) (lf 51129237020685)) (node (lf 101717040857240) (lf 819754093865517108) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876163) (lf 122606955888682) (lf 1876163) (lf 1876163))) (node (node (lf 22541666164743) (lf 3326257) (lf 6789203550022498926628) (lf 22541666164743)) (node (lf 88255274378863047984037892) (lf 981863889644453904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910645915652) (lf 117661569302606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 909835982755938374) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3539287) (lf 7231925411090868355114) (lf 13892706439)) (node (lf 33538124849165) (lf 9298140881439586730008) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756624) (lf 122609640030271) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315731) (lf 7748299118475156291592) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733705035423876) (lf 1080953530431176720) (lf 882806686598266936) (lf 810733705035423876)) (node (lf 64325255864341) (lf 12080021544) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 1004403881905946644) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204359) (lf 3326211) (lf 8560117993903508357140) (lf 1204359)) (node (lf 990879889489084564) (lf 7600743184681767469072) (lf 1098989367538319434) (lf 990879889489084564)) (node (lf 138001260044443) (lf 927840484922605620) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 97863783407666) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3522875) (lf 1044925280483246116) (lf 1006739467)) (node (lf 15503646887) (lf 83567179005976) (lf 15503646887) (lf 15503646887)) (node (lf 15637995717) (lf 138552827412566) (lf 15637995717) (lf 15637995717)) (node (lf 13429734148749317144620) (lf 990902975072010314) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87970662170764) (lf 3195235) (lf 7748515309948968140842) (lf 87970662170764)) (node (lf 15973269646) (lf 810733699129049116) (lf 15973269646) (lf 15973269646)) (node (lf 1089988771729391762) (lf 891787499385962504) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187076642734132) (lf 7453232278088559411208) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1253401) (lf 94568939094056) (lf 8560199078488010473528) (lf 1253401)) (node (lf 828761849185206420) (lf 123151745286184) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057749) (lf 1044916484390510612) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084845) (lf 801717703512834060) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 8560172037099036901396) (lf 4630683653)) (node (lf 1269911) (lf 9664004112) (lf 1269911) (lf 1269911)) (node (lf 35738221977629) (lf 1080966172667019322) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 107756703440956) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3342661) (lf 8560054953404329705510) (lf 1155085)) (node (lf 57727112224777) (lf 9150404799263056248856) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 9150548944137946316878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958123) (lf 1044957723190165586) (lf 1958123) (lf 1958123))) (node (node (lf 14161240211) (lf 3211631) (lf 1044932977064640562) (lf 14161240211)) (node (lf 32439284441139) (lf 10469670940) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 666609717040283660) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 9002812823478508863496) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 13087719478) (lf 1044942872669356092) (lf 88520954912905)) (node (lf 135802102669479) (lf 1080981565829988392) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 122606553006116) (lf 1826911) (lf 1826911)) (node (lf 140754468946164) (lf 7305793435686459179020) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 8117513229723985657876) (lf 4764803079)) (node (lf 10805813401) (lf 9297996761853464100880) (lf 10805813401) (lf 10805813401)) (node (lf 4362575929) (lf 16107044928) (lf 4362575929) (lf 4362575929)) (node (lf 66527500754985) (lf 909834881834975295) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 7748515307749944885286) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 131951596797976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 1135039055815114836) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181843694) (lf 134155384815724) (lf 17181843694) (lf 17181843694))) (node (node (lf 83418980840616371656237074) (lf 3375485) (lf 909824986633027634) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 9298167905236374257692) (lf 1482805) (lf 1482805)) (node (lf 1843353) (lf 945832893937762316) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515448) (lf 882780301003620360) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361555) (lf 688163) (lf 134148204101692) (lf 10537361555)) (node (lf 31339772715033) (lf 1080958476085624876) (lf 31339772715033) (lf 31339772715033)) (node (lf 17248821469) (lf 1004413778718703654) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 90119) (lf 17249018081) (lf 9002776801278559600660) (lf 90119)) (node (lf 85837127663781805736280084) (lf 123156241842260) (lf 9003002007648207601732) (lf 85837127663781805736280084)) (node (lf 136351858475160) (lf 9297996781644673400884) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892547) (lf 97860763222066) (lf 1892547) (lf 1892547))) (node (node (lf 9740061023700435124228) (lf 3309875) (lf 828752495416639524) (lf 9740061023700435124228)) (node (lf 125906229502117) (lf 8265123208911926280208) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990151) (lf 136353267253326) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 1004418178912763974) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898505) (lf 3490139) (lf 828755795293700138) (lf 44531361898505)) (node (lf 95119232770189) (lf 810733698323644444) (lf 95119232770189) (lf 95119232770189)) (node (lf 63228026200147) (lf 666607518017028104) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867123) (lf 9002677715489687502856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 13087473688) (lf 945857082320977976) (lf 5838675991)) (node (lf 64324987297813) (lf 12214255656) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 882786895388991508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 666609717912698892) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335443) (lf 3260681) (lf 909808493555843092) (lf 1335443)) (node (lf 270359) (lf 6346382602065745772560) (lf 134148204101712) (lf 270359)) (node (lf 137451504222362) (lf 8855419039062914973748) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852564517) (lf 101161445589048) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3326269) (lf 8117450188125295378468) (lf 5033287691)) (node (lf 57727112241189) (lf 1116976278524985368) (lf 57727112241189) (lf 57727112241189)) (node (lf 15637995657) (lf 131956428636256) (lf 15637995657) (lf 15637995657)) (node (lf 1957999) (lf 111057922941002) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3342691) (lf 93465736773674) (lf 3422724115)) (node (lf 4362444817) (lf 100066027552796) (lf 4362444817) (lf 4362444817)) (node (lf 64327672045651) (lf 122604673957896) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 747672312182259720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338296188949) (lf 10939269160) (lf 9002956965054864048184) (lf 31338296188949)) (node (lf 1098979476296204436) (lf 13825065000) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12839492374438441861204) (lf 1098959680724262932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889558077) (lf 801717706734059532) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 7748524305053594992660) (lf 11074084997)) (node (lf 1826967) (lf 1116971880478474256) (lf 1826967) (lf 1826967)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 122609103093820) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3293511) (lf 801732000385220646) (lf 9887580933094851559428)) (node (lf 57728185999369) (lf 9297996766251510611992) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 9298167932724164952142) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 1098993765584724050) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 3228021) (lf 7453367409167124955186) (lf 15944596496403)) (node (lf 102816619602099) (lf 131951865233436) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248672278) (lf 1004393985764278284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 8560117987306438590472) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876937) (lf 927848738104918074) (lf 1098987168514752572) (lf 10268876937)) (node (lf 1107986675685277862) (lf 810742495222071340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778319) (lf 1004423674189283364) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 8117450174931155845132) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 1044916484659019796) (lf 4765048839)) (node (lf 15100813465) (lf 1134986279256588304) (lf 15100813465) (lf 15100813465)) (node (lf 581699) (lf 1008919572671742016) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 122608700489796) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 774704907278172292) (lf 3342673) (lf 891803991053746214) (lf 774704907278172292)) (node (lf 3020251149) (lf 8043708241229526974488) (lf 3020251149) (lf 3020251149)) (node (lf 1071978770998051014) (lf 9298140915524447191126) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 6567671468958578475016) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 3539325) (lf 990889780731052082) (lf 86321931657363)) (node (lf 64325255864371) (lf 94562295316520) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 1044912086343999500) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 8117513223126915891208) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627475) (lf 15033720928) (lf 8117459212916736180292) (lf 12550627475)) (node (lf 35737953542169) (lf 11543412780) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1044957720237375526) (lf 843877) (lf 843877)) (node (lf 1153058960071049438) (lf 9002749779680795328532) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 7748434233061047418900) (lf 548875)) (node (lf 121506572230805) (lf 1080981571400237142) (lf 8117513257211776352326) (lf 121506572230805)) (node (lf 33539064487963) (lf 1135006070465888308) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990819) (lf 1004410480989077554) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 3424567) (lf 828752498637864996) (lf 84122371432583)) (node (lf 1026915284114751620) (lf 9298239956233342550032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106338197510) (lf 15033172052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 1044957722384859206) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 3318163) (lf 93463857561642) (lf 5435957261)) (node (lf 95119165653132) (lf 85767544438812) (lf 95119165653132) (lf 95119165653132)) (node (lf 102158438002440724053245970) (lf 1004393985495842824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 8117306057544056471560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893331) (lf 85764591607836) (lf 1098979471933276216) (lf 10268893331)) (node (lf 134702591025331) (lf 102258876825640) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956382669815962) (lf 1004411578487455764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 6789149493632830849036) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3195149) (lf 1044916484390223892) (lf 872488965)) (node (lf 778267) (lf 702640712344371216) (lf 9003056064037875679324) (lf 778267)) (node (lf 35738222026781) (lf 1116992771199598646) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241445) (lf 1004413779926663224) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3506497) (lf 1044925280483409956) (lf 9597722763)) (node (lf 31338833174537) (lf 8855211858086892765208) (lf 31338833174537) (lf 31338833174537)) (node (lf 1908873) (lf 138554572243056) (lf 1908873) (lf 1908873)) (node (lf 7449960527) (lf 122609640030288) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570453523) (lf 3309929) (lf 828760191998033970) (lf 5570453523)) (node (lf 7583834153) (lf 8264979100320919928860) (lf 7583834153) (lf 7583834153)) (node (lf 64327135158293) (lf 1004423672310235144) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 765686710691774472) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428896601853558792) (lf 131952334995496) (lf 1044936275868319800) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 16643981352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 1004400584444756004) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 8560117989505461846028) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 7748542319452104507412) (lf 13221601413)) (node (lf 2214830097) (lf 94567664025616) (lf 2214830097) (lf 2214830097)) (node (lf 68723570745373) (lf 8043744288718243676218) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 122610311200828) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997286160605188) (lf 3244363) (lf 8560118003799113007142) (lf 9887652997286160605188)) (node (lf 10994736873683535806474) (lf 1080947480969347096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1053962173196812426) (lf 1080981565829988436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 120953527591004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944596496389) (lf 3375481) (lf 8560172053591711318066) (lf 15944596496389)) (node (lf 133603213615283) (lf 8265069172313467502620) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134423) (lf 122604942229516) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 990866690986704904) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 548928) (lf 7248412732) (lf 12416458905)) (node (lf 1515577) (lf 102266124582956) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 1098968476817285156) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 76973062357004) (lf 974943) (lf 974943)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 747687702123823140) (lf 13355786375)) (node (lf 352291) (lf 131951059927056) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 1080981565829988416) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 1004423676336767044) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301723143) (lf 3277139) (lf 1098969576328790054) (lf 5301723143)) (node (lf 59927477723179) (lf 1080947480969510936) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 9298240000213807661152) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332435) (lf 8559919828922833928200) (lf 8255332435) (lf 8255332435))) (node (node (lf 99516339658901) (lf 3441023) (lf 8560235103986494619698) (lf 99516339658901)) (node (lf 29140480991253) (lf 963864884028997672) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 1098955282677751820) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 9003001974662858768392) (lf 17249018101) (lf 17249018101))) (node (node (lf 1286173) (lf 16107044931) (lf 8560199085085080240196) (lf 1286173)) (node (lf 66524279119897) (lf 138550008840236) (lf 66524279119897) (lf 66524279119897)) (node (lf 843843) (lf 1004403883382341674) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 7748380189865518874644) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 9002812830075578630164) (lf 1138821)) (node (lf 121506840682637) (lf 1135026965952036954) (lf 1098989367538090058) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 123157382692916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1004418177570586674) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 3359035) (lf 909817289648865316) (lf 9731907717)) (node (lf 10847144904496058220550) (lf 774702701744554008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 119861129461846) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1099000917913403462) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 3490145) (lf 1098971775351881770) (lf 88520417976457)) (node (lf 16040386703) (lf 94568469331996) (lf 16040386703) (lf 16040386703)) (node (lf 120410953375891) (lf 74773166522376) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 6272640657369000624136) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 8560172056890246201400) (lf 14429642899)) (node (lf 101716973625493) (lf 113254932676648) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555816989) (lf 945837291984273428) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 747674511205515276) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 7453367392674450538516) (lf 1409392645)) (node (lf 1319067) (lf 774698303698042896) (lf 1319067) (lf 1319067)) (node (lf 33539064438813) (lf 8043744286519220420662) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099005867796758692) (lf 1044957721445335096) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11476787339) (lf 3195205) (lf 1044925280752042020) (lf 11476787339)) (node (lf 2751766537) (lf 810731501447970840) (lf 2751766537) (lf 2751766537)) (node (lf 50033081278475) (lf 1080977167783460942) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 134155384815696) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3244397) (lf 909824986230259762) (lf 14161191059)) (node (lf 1369155863667114000) (lf 1008892084880932892) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 64327135043605) (lf 122604674187272) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 801715505831755784) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462613) (lf 878301994975412276) (lf 909834881834975292) (lf 101715094462613)) (node (lf 101717107957927) (lf 117653516222504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 1004410480049553444) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 990868890009960460) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1105927) (lf 3408159) (lf 990873288056635412) (lf 1105927)) (node (lf 4362346521) (lf 100065222246416) (lf 4362346521) (lf 4362346521)) (node (lf 95509714830349899516968988) (lf 688192) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15503777959) (lf 14966161468) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3359055) (lf 91264834306086) (lf 86321394720901)) (node (lf 15772000427) (lf 10201235480) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806795) (lf 1117012562409111636) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584161873) (lf 127558314983528) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801155093) (lf 3506553) (lf 7748524321546269409330) (lf 46732801155093)) (node (lf 8929061901273753084066) (lf 1134992876326518812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101255833) (lf 891789698409218060) (lf 15101255833) (lf 15101255833)) (node (lf 66528440393833) (lf 7453367386077380771848) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 131952334995520) (lf 1098993765584617532) (lf 6107144219)) (node (lf 66524279136309) (lf 927836086473326636) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695248) (lf 1004403883113906214) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 1044912086612508684) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 747687705345048612) (lf 13356032135)) (node (lf 1400995) (lf 7896134284241535614992) (lf 1400995) (lf 1400995)) (node (lf 1459221260487139394) (lf 1117024657037197376) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016101) (lf 107759388057668) (lf 16712016101) (lf 16712016101))) (node (node (lf 13892722831) (lf 3359063) (lf 1044926380263669798) (lf 13892722831)) (node (lf 7315234853) (lf 8855401009271242670104) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756686) (lf 122606552866852) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 6124985639985762959368) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 774708755769425936) (lf 9003001997752602951730) (lf 702645114753925252)) (node (lf 33538930286613) (lf 1116987273641295912) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 1004393986301149204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 6051198665889813790732) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 16913031292) (lf 107759387934788) (lf 18143888187405)) (node (lf 66524279021593) (lf 9150666019036560490540) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 1004411579963850794) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 6567806583544469602324) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 7748398204264028389396) (lf 155653)) (node (lf 51131384569877) (lf 1080977167783411747) (lf 9002956971651933814852) (lf 51131384569877)) (node (lf 136351858475188) (lf 837768491032854580) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 1098971775352168490) (lf 1876131) (lf 1876131))) (node (node (lf 22541666164741) (lf 3162419) (lf 801730897652367396) (lf 22541666164741)) (node (lf 88255274414891845003001860) (lf 1008885487811330064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357547602052) (lf 119860592590926) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255283307) (lf 1004413780866187334) (lf 8255283307) (lf 8255283307))) (node (node (lf 1695887) (lf 3359067) (lf 801734199408476202) (lf 1695887)) (node (lf 59927477723173) (lf 8855446045267516456984) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 127558314950719) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8117233999950018412552) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910035) (lf 107212584583192) (lf 891813885987225656) (lf 1677910035)) (node (lf 33538661720085) (lf 98961684070440) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 81368088805396) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 7453151215494289850380) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597575) (lf 3178761) (lf 9002839851673342902292) (lf 1597575)) (node (lf 990879889489084556) (lf 684626313834856464) (lf 1098993765584617552) (lf 990879889489084556)) (node (lf 102816283967642) (lf 8855364995867386429492) (lf 102816283967642) (lf 102816283967642)) (node (lf 7315693637) (lf 122607492759602) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3178813) (lf 90167201726500) (lf 2885787659)) (node (lf 1035927981061849222) (lf 10200875032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13356277897) (lf 123159932829786) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314407980) (lf 1004423676739420234) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 87970662170760) (lf 3228003) (lf 8117450191423830261802) (lf 87970662170760)) (node (lf 4362444841) (lf 98966515908636) (lf 4362444841) (lf 4362444841)) (node (lf 1089990970752647314) (lf 1004411577682149384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028083) (lf 7748380183268449107976) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13745439023113) (lf 94562496643112) (lf 1044936275599687736) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 131948912050216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555767837) (lf 1044957719029415956) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084797) (lf 7231925394598193938444) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 882786898073387028) (lf 4630814725)) (node (lf 1269903) (lf 79170474672144) (lf 1269903) (lf 1269903)) (node (lf 68723839311925) (lf 1135009369000771642) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 107758515421244) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3162439) (lf 765703203366191142) (lf 15944059559947)) (node (lf 3825541129) (lf 837753097870065688) (lf 3825541129) (lf 3825541129)) (node (lf 12175328513094792527882) (lf 9298122896727891165262) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 115455969452114) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3285391) (lf 97863783120946) (lf 14161436819)) (node (lf 92487031319406406334308386) (lf 117658213859356) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 65426781003847) (lf 1004384090159480844) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798647) (lf 828737102253850632) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349909) (lf 927848737836482614) (lf 107759387836476) (lf 101715631349909)) (node (lf 100617327796375) (lf 1080987063388209192) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 945846088077295652) (lf 794719) (lf 794719)) (node (lf 140754468946140) (lf 7453367388276404027404) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 9002956945263654748180) (lf 2617368583)) (node (lf 10805813393) (lf 9664200720) (lf 10805813393) (lf 10805813393)) (node (lf 96718788228421268288241696) (lf 16643981376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 909834883244310596) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 702640716170477700) (lf 3244369) (lf 8560172046994641551398) (lf 702640716170477700)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 8265123247394833252438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 5460866824533992112136) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 909824988512075826) (lf 83418980840614172431630340)) (node (lf 33538930286643) (lf 810742494416699432) (lf 33538930286643) (lf 33538930286643)) (node (lf 2039961) (lf 1004418175020449804) (lf 2039961) (lf 2039961)) (node (lf 13872496543863466164280) (lf 9002893888271801679880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361547) (lf 1597524) (lf 7453376426261984362564) (lf 10537361547)) (node (lf 66524279136297) (lf 1116987273641459756) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304993) (lf 122606687223846) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 7748371182666264117268) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155655) (lf 17248952545) (lf 801722101559345172) (lf 155655)) (node (lf 85837127663781805736280076) (lf 123158389325908) (lf 1044942872938086468) (lf 85837127663781805736280076)) (node (lf 136351858458776) (lf 12080119860) (lf 136351858458776) (lf 136351858458776)) (node (lf 1892515) (lf 97862910705714) (lf 1892515) (lf 1892515))) (node (node (lf 9740061028098481635332) (lf 3326259) (lf 828752496758816804) (lf 9740061028098481635332)) (node (lf 125906229436549) (lf 8855419019271705673744) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687883271) (lf 138552290541646) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960491) (lf 990900776048754758) (lf 7449960491) (lf 7449960491))) (node (node (lf 18143082815497) (lf 3539291) (lf 8560118005998136262698) (lf 18143082815497)) (node (lf 11611226276) (lf 837755296490520604) (lf 11611226276) (lf 11611226276)) (node (lf 63228026216531) (lf 1004384089891045384) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306159701) (lf 6125057697579801018376) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659603) (lf 927848735823216664) (lf 990893079265771576) (lf 5838659603)) (node (lf 93089501971846011145191444) (lf 963870381587218472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191345281055680184474) (lf 882786897200971796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3293449) (lf 81369229656084) (lf 1597587)) (node (lf 270351) (lf 6862891436130552741904) (lf 9003002015344788996178) (lf 270351)) (node (lf 1126002723126591642) (lf 9298239976024551850036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 122607895019576) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885902347) (lf 3350935) (lf 882795694166409252) (lf 2885902347)) (node (lf 3825541159) (lf 1134990677302902808) (lf 3825541159) (lf 3825541159)) (node (lf 1908933) (lf 136354475212896) (lf 1908933) (lf 1908933)) (node (lf 7584211051) (lf 122609103372362) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3178857) (lf 1098971775352045610) (lf 5570207763)) (node (lf 7583834157) (lf 819740899725983772) (lf 7583834157) (lf 7583834157)) (node (lf 51132995624981) (lf 945830694914506760) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028021) (lf 9002758780282980319240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31337759285257) (lf 13086752808) (lf 8560280143281303289912) (lf 31337759285257)) (node (lf 1499191) (lf 688168) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 1099000914557960212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492541) (lf 9002812825677532119052) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 891794097328144404) (lf 13221568645)) (node (lf 1826959) (lf 1134986279256391696) (lf 1826959) (lf 1826959)) (node (lf 33538661785629) (lf 131953878499386) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040927463) (lf 6375997500) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 828753594928267302) (lf 9887652990688889487364)) (node (lf 1400875) (lf 10201071640) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 9150666037728258162766) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 1099000918718709842) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29138736029715) (lf 3277173) (lf 882803388868755506) (lf 29138736029715)) (node (lf 100617462112403) (lf 136349911810076) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248573974) (lf 801717703714160652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 828737105475076104) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 963877535123947578) (lf 111057922768956) (lf 12416393365)) (node (lf 1107986675685277846) (lf 8855247897879028072492) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843423) (lf 1044957720103157796) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 8560172032700990390284) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 15100813457) (lf 113259361976336) (lf 15100813457) (lf 15100813457)) (node (lf 614467) (lf 1080977167783411776) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 945863680263340100) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 774704907479523460) (lf 3162451) (lf 8560199068592405823526) (lf 774704907479523460)) (node (lf 7315234859) (lf 8265069170114444247064) (lf 7315234859) (lf 7315234859)) (node (lf 1071978770998050958) (lf 9150593986731289870426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 6789032397843495747592) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190675) (lf 3359103) (lf 1044932977064804402) (lf 99516071190675)) (node (lf 33538661834789) (lf 11543085096) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398278171) (lf 1044957718492545036) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130805) (lf 8560235080896750436360) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 15033983072) (lf 891820485607211076) (lf 14698111123)) (node (lf 66524816023605) (lf 123156845821996) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 122606687453222) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 6789149498030877360148) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 8117369114535909539860) (lf 286739)) (node (lf 121506572230797) (lf 1135024766928781398) (lf 9002956972751445442630) (lf 121506572230797)) (node (lf 67624059232307) (lf 113261777895476) (lf 67624059232307) (lf 67624059232307)) (node (lf 1597603) (lf 1004411580500721714) (lf 1597603) (lf 1597603))) (node (node (lf 9731907719) (lf 3506487) (lf 9002839860469435924516) (lf 9731907719)) (node (lf 1026919682161262724) (lf 6862891440528599253016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 16107044948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 108858899685446) (lf 16040943787) (lf 16040943787))) (node (node (lf 44532435656713) (lf 3375457) (lf 990885382684377130) (lf 44532435656713)) (node (lf 11611177100) (lf 1080949679992406044) (lf 11611177100) (lf 11611177100)) (node (lf 102158438020455122562727954) (lf 1004396184519131144) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 8560027915313891016712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 107212853018652) (lf 882806687403638840) (lf 10268893319)) (node (lf 99517816152213) (lf 12482723880) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 909808494965243924) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 747674507984289804) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 81371108704276) (lf 1409359877)) (node (lf 188431) (lf 8043483056850111528976) (lf 1098999263142969436) (lf 188431)) (node (lf 68723839311931) (lf 131953610063926) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 122607895183416) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3522881) (lf 90167201890340) (lf 10403029131)) (node (lf 57728185999399) (lf 6715425574329711493144) (lf 57728185999399) (lf 57728185999399)) (node (lf 127556637982856) (lf 963883575726997582) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927759) (lf 122610311200848) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 3342697) (lf 9002839868166017318962) (lf 10134659219)) (node (lf 7583637521) (lf 8855274910680699322396) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045637) (lf 1044909887320743944) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513076) (lf 9002776794681489833992) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330428900450345598984) (lf 131954482479144) (lf 9003056044246666379320) (lf 10330428900450345598984)) (node (lf 93696104730989123407855654) (lf 16912449576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 1004403882979688484) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 828739304498331660) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 8560199058696801173524) (lf 11074183301)) (node (lf 4362346525) (lf 8855211853688846254096) (lf 4362346525) (lf 4362346525)) (node (lf 95507501207548606221221916) (lf 9298167921729048674362) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040911015) (lf 127558314950716) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3260747) (lf 828753598149492774) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 1116976278525181976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 1117010363385823316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 122610311331932) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004497941) (lf 3408249) (lf 882803390747803698) (lf 29139004497941)) (node (lf 133603213631667) (lf 963856087936303132) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 882782497342480396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1044909887320457224) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 1597504) (lf 134148203872316) (lf 12416393353)) (node (lf 35737953558581) (lf 8855274919476792344620) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 1099000915631702052) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 1098955282677628940) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 747687703466000420) (lf 11208351879)) (node (lf 417827) (lf 136349106503696) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1080983764853276736) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1044942872669577284) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731956875) (lf 3342675) (lf 8560235097389424853030) (lf 9731956875)) (node (lf 59926403964941) (lf 1134990677303263256) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 9298276037806919712880) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 630578721870413832) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190661) (lf 3506559) (lf 945853785531105330) (lf 99516071190661)) (node (lf 64324987412517) (lf 981879282806915112) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033349713947) (lf 1099000914021089292) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114409) (lf 1044909887589253128) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944730714125) (lf 16107724912) (lf 909834884116725828) (lf 15944730714125)) (node (lf 35737953443865) (lf 1080958476085788716) (lf 35737953443865) (lf 35737953443865)) (node (lf 843811) (lf 122606955495466) (lf 843811) (lf 843811)) (node (lf 8658067521) (lf 8560036929110215540756) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 828743699323617300) (lf 1204357)) (node (lf 121506572181645) (lf 1135030264486920288) (lf 8117513259410799607882) (lf 121506572181645)) (node (lf 94905178124558541550600218) (lf 131953475846196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 1004423675128807474) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268844169) (lf 3391803) (lf 90165322678308) (lf 10268844169)) (node (lf 88859811120682653817520134) (lf 810731499300388888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 122609103142986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 720655664502898824) (lf 3514795) (lf 7305793452179133595690) (lf 720655664502898824)) (node (lf 11409866894) (lf 8855211860285916020764) (lf 11409866894) (lf 11409866894)) (node (lf 133605092909203) (lf 122604673794056) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 6789149491433807593480) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 882806689282687032) (lf 12282159239)) (node (lf 134702591025317) (lf 5637668904) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718605909) (lf 1004418175557320724) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 765688906493804556) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 882786896194338836) (lf 2483134469)) (node (lf 1319063) (lf 810727101253877776) (lf 1319063) (lf 1319063)) (node (lf 68723570860077) (lf 8265123229802647207990) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 101162318291000) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3227973) (lf 1098968476817391652) (lf 13624270987)) (node (lf 7046766629) (lf 819738699360550936) (lf 7046766629) (lf 7046766629)) (node (lf 58829174300683) (lf 1135020364117213262) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 990907373118521426) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3260781) (lf 97861904072754) (lf 12013723795)) (node (lf 1369155863667081232) (lf 1080949679992602652) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 12544308438262509879364) (lf 1098953083654234120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135043461982748852) (lf 7748434226463977652232) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10268893333) (lf 13087703092) (lf 107757508788284) (lf 10268893333)) (node (lf 101717107957911) (lf 123151745450024) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 891802892548751396) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 1044912086343712780) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1044916484390387732) (lf 1006706695)) (node (lf 6509830169) (lf 837748699823554576) (lf 6509830169) (lf 6509830169)) (node (lf 532543) (lf 14362001472) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 134155384815676) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3490127) (lf 1044926379994873894) (lf 95117487743109)) (node (lf 102815948431499) (lf 117657945423896) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523139599) (lf 1135026961187029076) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753663541480) (lf 1099005860212703327) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801187861) (lf 3539321) (lf 8117459203021131530290) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 8043744272225569259548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040023) (lf 1004411577950584844) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 7748515291257270468616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644179) (lf 131954482479168) (lf 1098999263142838332) (lf 3959644179)) (node (lf 35737953558569) (lf 94563637657644) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 122606687060006) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 9003056020057410568204) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 9002758795676143108132) (lf 7305658333200028598407)) (node (lf 1466531) (lf 8043708236831480463376) (lf 1466531) (lf 1466531)) (node (lf 1459212463387459588) (lf 1135039055815114816) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712081641) (lf 122608700719172) (lf 16712081641) (lf 16712081641))) (node (node (lf 1171595) (lf 3408215) (lf 9003056034351061729318) (lf 1171595)) (node (lf 4094009357) (lf 8265123213309972791320) (lf 4094009357) (lf 4094009357)) (node (lf 1513262256791076880) (lf 122606687084582) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 6272559592575707807752) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733705035423890) (lf 89619861864464) (lf 1044932977333436466) (lf 810733705035423890)) (node (lf 64325524332597) (lf 1135001672419213352) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 765693306889125908) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018041) (lf 6272559594774731063308) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537319477269) (lf 113255335444515) (lf 1098986069003206724) (lf 33537319477269)) (node (lf 94300641405253634983526424) (lf 9298239971626505338924) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892581) (lf 1004423674591936554) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 765693304540315668) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 286725) (lf 17249050849) (lf 8560054943508725055508) (lf 286725)) (node (lf 51131384569869) (lf 1135020368882270286) (lf 8560280149878373056580) (lf 51131384569869)) (node (lf 1116994424628740248) (lf 102266661453876) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925351) (lf 1099000916034355242) (lf 1925351) (lf 1925351))) (node (node (lf 22541666230281) (lf 3227955) (lf 801730900873592868) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 1080943082922999824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 123159127523406) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 122608834707526) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3391835) (lf 9002812842170206535722) (lf 1187857)) (node (lf 59926403915789) (lf 9298167903037351002136) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 630578720997998600) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 107212584779800) (lf 909828284765143096) (lf 1677910023)) (node (lf 64325524299813) (lf 1080962874132037672) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139035) (lf 81370236289044) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 666609716033650700) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204363) (lf 3211529) (lf 882786895388966932) (lf 1204363)) (node (lf 990878240020267148) (lf 8855121781696298680336) (lf 1098999263142838352) (lf 990878240020267148)) (node (lf 137451504287914) (lf 8043744285419708792884) (lf 137451504287914) (lf 137451504287914)) (node (lf 7315693605) (lf 1098976173398679602) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3244349) (lf 1098968476816998436) (lf 5033271307)) (node (lf 2751782949) (lf 83568521183256) (lf 2751782949) (lf 2751782949)) (node (lf 1908935) (lf 131956025983066) (lf 1908935) (lf 1908935)) (node (lf 13429788191944845590572) (lf 1044946171204460618) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1204243) (lf 3260771) (lf 8560172049193664806954) (lf 1204243)) (node (lf 3020234769) (lf 8855247889082935050268) (lf 3020234769) (lf 3020234769)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 8117315064743311228936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31337759301653) (lf 107213926793256) (lf 101162318168120) (lf 31337759301653)) (node (lf 1098979476296319124) (lf 136347495432232) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 81371108990996) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 7305712370893166362636) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 1826971) (lf 1008885487810969616) (lf 1826971) (lf 1826971)) (node (lf 35738221912093) (lf 12482936890) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927751) (lf 122608700391484) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 3211591) (lf 7231925408891845099558) (lf 24740957921293)) (node (lf 7046897705) (lf 102264782405656) (lf 7046897705) (lf 7046897705)) (node (lf 12175328519691862294538) (lf 8265123242996786741326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1958119) (lf 122609640243282) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 1098976173398392882) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 119857237147676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 738667311078342668) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 828737103596027912) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780629) (lf 1135014320695902262) (lf 1098986069003108412) (lf 10805780629)) (node (lf 135801968418983) (lf 1117024657037197352) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1004418176631062564) (lf 778331) (lf 778331)) (node (lf 139105000128732) (lf 882782498147827724) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 8560280123490093989908) (lf 4764852231)) (node (lf 15100813469) (lf 79170474868752) (lf 15100813469) (lf 15100813469)) (node (lf 1597507) (lf 16912449600) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1004413780731969604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 774698310208405636) (lf 3260753) (lf 882796793678037030) (lf 774698310208405636)) (node (lf 3020251173) (lf 927825091759816728) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929432590) (lf 8855419057754612645974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843688) (lf 6051162634893771505672) (lf 17181843688) (lf 17181843688))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 9002920932959310135346) (lf 83418980840616371454885892)) (node (lf 31339638579237) (lf 819749693805658152) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354475983000) (lf 990868890211549196) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710259417144) (lf 9002920909869565952008) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550643867) (lf 14362894422) (lf 891820483728162884) (lf 12550643867)) (node (lf 66524279136281) (lf 1135001672419377196) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821409) (lf 1004418176765280294) (lf 17248821409) (lf 17248821409)) (node (lf 2023647) (lf 8117306064141126238228) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 7231925398996240449556) (lf 286727)) (node (lf 85837127663781805736230924) (lf 131954482479188) (lf 9003056050843736145988) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 98961684168756) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 122607492366386) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098951421958) (lf 3506485) (lf 8117396144929766834212) (lf 9740061028098951421958)) (node (lf 810742502000967812) (lf 9150593946049359642640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504854511682) (lf 14362001492) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255266891) (lf 1004423676470984774) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140957193) (lf 3244381) (lf 828755797172748330) (lf 1140957193)) (node (lf 95119165653132) (lf 85766202261532) (lf 95119165653132) (lf 95119165653132)) (node (lf 50033618214931) (lf 738665112055087112) (lf 50033618214931) (lf 50033618214931)) (node (lf 64329148440629) (lf 6789140484234552836104) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5838659591) (lf 1116999920173121560) (lf 1044936275599523896) (lf 5838659591)) (node (lf 101716973740197) (lf 1080963973643681832) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 1004410478975811604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 738667308729532428) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 945837291111677972) (lf 7158066364012550996100)) (node (lf 778273) (lf 702640711002193936) (lf 9003056058540317540434) (lf 778273)) (node (lf 35738222026805) (lf 102266795671606) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 1004410481391730744) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033385995) (lf 3375425) (lf 891802893421166628) (lf 5033385995)) (node (lf 2751782921) (lf 6715389545532692463640) (lf 2751782921) (lf 2751782921)) (node (lf 1613961) (lf 138553498501216) (lf 1613961) (lf 1613961)) (node (lf 7584211047) (lf 1098989367538212938) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 3211625) (lf 1044928579286925354) (lf 3422740499)) (node (lf 7583670289) (lf 837755296893321244) (lf 7583670289) (lf 7583670289)) (node (lf 64327135158341) (lf 1004418174752014344) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205941) (lf 7231889363602151653384) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330320810210796666888) (lf 1597480) (lf 990893080339775544) (lf 10330320810210796666888)) (node (lf 31339772796967) (lf 15033172008) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 1004393987374891044) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 828739301277106188) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 9002902902068126203924) (lf 10000375941)) (node (lf 999887088542466190) (lf 6862963493724590800912) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570810925) (lf 136351925076026) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577798375) (lf 14965932092) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605194) (lf 3162443) (lf 7231952430489609371686) (lf 9887652997286160605194)) (node (lf 10994520700901422022666) (lf 83568521379864) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 981897982089117834) (lf 981902372551442516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946257) (lf 1044956066809110620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074131) (lf 3309941) (lf 7748515314347014651954) (lf 46730922074131)) (node (lf 133602945179827) (lf 138548935098396) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134471) (lf 1004400582834143244) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 882780298319200264) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349897) (lf 1135014320964337722) (lf 115454224498748) (lf 101715631349897)) (node (lf 1107986675685179542) (lf 819749694476828716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827035) (lf 90167202013220) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 882782500026875916) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1098959680724369428) (lf 10134560903)) (node (lf 303139) (lf 9664364560) (lf 303139) (lf 303139)) (node (lf 680003) (lf 131948912214080) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1004418178778546244) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301739535) (lf 3195219) (lf 1044926379995037734) (lf 5301739535)) (node (lf 24741897609229) (lf 981868287690965016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 9298239996915272777818) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 630578718649188360) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626131) (lf 3383707) (lf 97863783284786) (lf 99516339626131)) (node (lf 33538661834773) (lf 927836086473162792) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626206978123) (lf 76973062479884) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 9002956938666584981512) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 16107044899) (lf 9002902928456405270596) (lf 12550627467)) (node (lf 31339638497305) (lf 131952938975276) (lf 31339638497305) (lf 31339638497305)) (node (lf 876647) (lf 1099000915765919782) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7231871355800711905300) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 8560090972305744085012) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 1008926176385433690) (lf 9003002008747719229510) (lf 88521223348365)) (node (lf 67623924949035) (lf 117659824472116) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 1004413779524010034) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3522871) (lf 882795691481989156) (lf 10268778631)) (node (lf 8412526040113556504708) (lf 702645109048705048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 16643981396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 122608834936902) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957257) (lf 3408225) (lf 1044928579018129450) (lf 5435957257)) (node (lf 11476983951) (lf 1134992876326158364) (lf 11476983951) (lf 11476983951)) (node (lf 102158438020456222074355730) (lf 1004400582565707784) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306045013) (lf 738665112927502344) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282175639) (lf 13087506460) (lf 7748515317645549535288) (lf 12282175639)) (node (lf 134702322573477) (lf 1080966172666970152) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332555817045) (lf 1004413777510744084) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 7231871351402665394188) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 1098959680723976212) (lf 2483101701)) (node (lf 778263) (lf 8855139796094808195088) (lf 1099005860212736104) (lf 778263)) (node (lf 33539064504349) (lf 136351656640566) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547813) (lf 1004418177973239864) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3547567) (lf 8117513238520078680100) (lf 11476770955)) (node (lf 57727112241161) (lf 810731500105793560) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 981897974504915022) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995278) (lf 127558314950736) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403094675) (lf 3178861) (lf 882803388063383602) (lf 10403094675)) (node (lf 7583834129) (lf 9297996768450533867548) (lf 7583834129) (lf 7583834129)) (node (lf 51132995510293) (lf 1044957718224109576) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863540) (lf 801715504489578504) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330428900450345582600) (lf 136352529055784) (lf 1098979471933669432) (lf 10330428900450345582600)) (node (lf 93696104730989123407855638) (lf 113255335444520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 122606552842276) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672658419804) (lf 882782497342455820) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 9002920916466635718676) (lf 13221666949)) (node (lf 6509830173) (lf 810727102059282448) (lf 6509830173) (lf 6509830173)) (node (lf 95509714830349899919687708) (lf 9298239979323086733370) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16577781959) (lf 7248273468) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 3293515) (lf 9002839861568947552294) (lf 95117487743115)) (node (lf 12550774955) (lf 1134990677303099416) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1135024762163740756) (lf 1695823) (lf 1695823)) (node (lf 70926084186193) (lf 1099000919389798492) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46731190542357) (lf 3424633) (lf 9002893911361545863218) (lf 46731190542357)) (node (lf 133602945163411) (lf 981870486714220572) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843415) (lf 882782499154460684) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 74774038937608) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 117658683621440) (lf 990907372917112892) (lf 6789122479188201341064)) (node (lf 31339772813353) (lf 9150422824656682041388) (lf 31339772813353) (lf 31339772813353)) (node (lf 70925010313297) (lf 1004396186532397094) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105595) (lf 8117513225325939146764) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 8117315080136474017828) (lf 13355835527)) (node (lf 1351843) (lf 138548129792016) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1080987063388209216) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 1044957722250641476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956871) (lf 3424597) (lf 9002956955159259398182) (lf 9731956871)) (node (lf 4094009381) (lf 8043744270026546003992) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434513) (lf 122604673818632) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 9002641686692668473352) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626117) (lf 3539327) (lf 9002956961756329164850) (lf 99516339626117)) (node (lf 64324987412501) (lf 1008900880973791272) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694811) (lf 738671709124853780) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238713) (lf 9003056017858387312648) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 16644595832) (lf 9002920942854914785348) (lf 33537051025429)) (node (lf 66524816023593) (lf 8855401020266358947884) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 882798991828877354) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 747678909252026388) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 7231952420594004721684) (lf 1597573)) (node (lf 720662262378037388) (lf 684626310882066448) (lf 9002956974950468698186) (lf 720662262378037388)) (node (lf 94905178124557991190806554) (lf 136351522422836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258181) (lf 1044957721042681906) (lf 7047258181) (lf 7047258181))) (node (node (lf 684626317392527492) (lf 3440955) (lf 945846087204700196) (lf 684626317392527492)) (node (lf 10847144912192639614982) (lf 819738698689347608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 945866978798223434) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 720655664502898824) (lf 3539297) (lf 7453367404769078444074) (lf 720655664502898824)) (node (lf 15973302438) (lf 9297933718055750565916) (lf 15973302438) (lf 15973302438)) (node (lf 1089990970954113218) (lf 882780300131205128) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434528969722038816768052) (lf 747672308961034248) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 9002893914660080746552) (lf 14429642887)) (node (lf 134702591025301) (lf 117653516058664) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398294557) (lf 990873288258060308) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 7231889365801174908940) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 1319055) (lf 837748699420753936) (lf 1319055) (lf 1319055)) (node (lf 68723570860061) (lf 12482773050) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 122607895412792) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624369291) (lf 3260741) (lf 6789167522324991524902) (lf 13624369291)) (node (lf 31338833158153) (lf 100065759117336) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979607051) (lf 8043744299713359953998) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974511) (lf 1004423677276291154) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 3309933) (lf 945853783786094642) (lf 14161207443)) (node (lf 11216124835160998084624) (lf 1134992876326354972) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12544200348022960848916) (lf 1098953083654496264) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 8560090965708674318344) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 963877534721294388) (lf 945863679390810172) (lf 10268893321)) (node (lf 135802102669491) (lf 131948912214056) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297944732) (lf 1004411579561197604) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 76973062193164) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 81371108868116) (lf 1543577607)) (node (lf 6509830161) (lf 102264245534736) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 14630469696) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 891820484734795844) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 3539279) (lf 91266713354278) (lf 95118293082253)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028331806791) (lf 1080987063388209236) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663541480) (lf 1099005867393450088) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 891810590002561074) (lf 83417800140907063963435012)) (node (lf 8929061900174174208146) (lf 9298140883638609985564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761433) (lf 909804096918732812) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 8117450172732132589576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127819) (lf 136352529055808) (lf 127550597431356) (lf 6107127819)) (node (lf 35737953558553) (lf 963864884029161516) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095471648) (lf 1004410480183771174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1098955282677858316) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122313) (lf 3211569) (lf 765702100633337892) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 8265069165716397735952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221259480481796) (lf 1135043453861691456) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465828) (lf 1098986069003329604) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706443) (lf 3424599) (lf 1098969576329019430) (lf 13892706443)) (node (lf 7315365933) (lf 8855419023669752184856) (lf 7315365933) (lf 7315365933)) (node (lf 1513271052884099088) (lf 122608834625599) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 666607515668217864) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 9664225296) (lf 9003056040948131495986) (lf 810731505810817156)) (node (lf 31339638464533) (lf 819754091852234792) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 1004396185324437524) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712016057) (lf 6567707499954620760076) (lf 16712016057) (lf 16712016057))) (node (node (lf 33537319477261) (lf 963883583041880142) (lf 8117513256112264724548) (lf 33537319477261)) (node (lf 101717107974297) (lf 9298276000423524368428) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 1044928579018416170) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 7231889370199221420052) (lf 8657969217) (lf 8657969217)))))))
set_option maxRecDepth 524288 in
private def p33667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31d663a8c6ea6a73d5477982011e0d31d6639850718e94d46329867ea60b18e4982534f910a22e29a6d069241614c49164b9188d2010c0b293070901148e382852295572e44555534b83ca036410f5349900a1f0a874cff921ee14c487449df9b5a3b342988e80936f40dc8ed8531238d148e0a28522931f26dc4ef83f5131d4d1e23a869b0c2d4d16305802505494d0e11d824303ad30ce0258071013d2e4661983f507be2e42619cba707c630ca56ac2410496075a561c05909092aae5618aab07ba2b529a0c13b0a494cd699a9338a67f008c04f533d8ba217342b3533b86c200bc17081ef08554ce603882a4a66f173c2e8851ea66b196432a87eaa6670b5c213434784ea0d1a85bc26303ad3f9e23b813b0a453f963c98428989f313c7f285291fcd313e29b8531216d2d366328b4d0866313a998c68904e60bcc9514229900a08a2997c4770a454cb632180630cd60234995c933105b244c41651efa3de47dc26c91fca6531e4c21553278d3603041714fa184ca037c0914f9d9f423e741768fbe9f430bfc1748fa085d70bf417553258c3e19aa991c31f26431b1c361861688fb11a423e531f84e6029416a531d8c3e120298dd26b10613bb608981171dd94c6602a8178a62f329c659859919554c5616482af1f313cae79582b11ee94c4e3f887b8a62300fc241530f84e602c416a44838c4a120a460c91311814c3631c8059052921164898844a6170144147530988d2080c94692c7260f230c423c8ad108d4c1602c80eca4a7196c929415d82ba082a981c0f902454c063fa84648f93037c06c87c900ea00ba977c27707424bba97fc4690c4a11fa97ec11114e14ad6311803725694bee05292a6a5f3188c3d886a6a5ef221441e52f58f1a200c3f5477b88e6174c2e8849e852709b4149476f8ede1dec3f552f381620b4a442c95f11094bc613b839b25df015414a52eda5da47ec314922aa5db188c31291fca5d7051429343b788c20eda974c03908fe0224973c82711754b9631980eca5c700e423f407788e601dc082849ea59b11cc2e992cd1bc90d5e017925506ae0f32970c63325bf0c2c96ec05101d94b6e05c84cea5b300bc0f1824ea5af245c96ac96710a11e363c7878d0c2d0a4e07c812481db09dc14940e981d2006c07652d381721342929c27924a54b4631787770cfd13b62e9810509d94b3e05c84d2a59b01ec24f412181f20482965c8b31237247448d52c9809e49d401742298d721faa113c227047608a2951c5fb25461a9a963c3770a764b160958166a5870fd41f18c30a583188414252bf8c9601ac24a52bd85064aee04592b990ca209e4b08826a56f1afc37152b584de4ace1c38305050d4ac603181a301194abe0f985690f4216fa956c8fb12de2122955c2c305054aa63d786a6a54f00cc08880cca54b204445c52a3926e257c49052a184de00f41838286a53f1a1c351529d8d120bd4351529b8f62071294cc47f252f1a9c94ac8bd1277254449d52918f621c8243bd29110ed207640e894d0e414a4e3ab81a10799233e467929192be22e2947c1c30372093a946c629008614ec241528b8c22180424252898a6604b40b352878c560e2c143528584ae08e42ee885912de2452941c167250321a4421c945108549fe2bd8239120e259c42d527d8406034a93dc18b0e8249e60da876724ef213448e895a90ff1af437148198d7e0c8a373c46103121d0c1dc8767112225bc4a941838c660a420bec183003a05f2354c47510311a9632983c100f20a920e2c6a90bda1a920ddc1bb038a05e20ddd275049e06ec0bc46e18dc21f6c37348198d360304268479b8f36109a40ac6d50c360bfc3d8833910fe220440a8819127224c435085ef0cd149c6003800524e149d609b8135049d49ce13b839b051d49b631890ba90df49b443744ed8d9213b291dc5d30d9213c23e4c211042e0364127813524751f1e3e387d70f9148ee13c80e5005e084410b923aa48709f41cc9242a4bf0024001925ea4e31bc41a3526f8ba613b2933c2f324cd232e48988caa4b7496c43b48c592be233a408c811118949b64af892c91af11c446b526b92be21da934c8c711a1499e00380030d120b4a932c6890d0e447a479c81d11e5498e004800124c3190c249492f902a24ba444c81d1111231e40a88c6a4bf1a1c262525d8d4e233c92dc95f126d21c64b0887091af18d424248219042235a92cc95f10dd495e443887992a221e214bc277052d067e322866a8337066c0cf802ea4ab06740cc802e832706540c9802ea4a701ec1525251913625bc4b1524f872204e41ae473d85b20c8239bc73d0c021cda926d24d07da0f541f48b90a49b0f6c61983d7174d0f6e1ed83f11711492e925924d07e60f6c55e524da49630cc1ec8ad4a4970fb41ea83eb15850bae18082eb2231492636d86d92365490e09c86ff06b9429e0f281e909a5420e30e875f0e350a0e137828286d7420c921836b214e0d9c8a35083a1060df41b283792111491e4f4850713cd49163eb908583ce10a21b5c36b07024212921d243210749141b883872105491684a836d2269490e845913306ea464a920c6d90db6477a91fc6d90db645f291ec7dd00ea48ee03c824e9ef7014c2424ef9809e0602773cee71df200cc01b8f7a9df33b9c77c803d1dc93b9e01a803b00823b9a91cc26108c9) (ReplayFast.packedGroup 6 0x1a8c49b93cda4d60b4a9e5c04f01c94f2607b8124a78f03e49e2c2d70641216e96a885aa7871eec4b5c85712d54f0613680fb02494efe0f0857aa77b03e47d053bb832e0f3a9dcc09d26e94e469c885dea76f099c2da85e8a76b07a42c853b3848a047a9d8c1db0b421e142bd53af895204929d6c1570415213e427890ca75722cc48d85e0a75303e419053a780960a529d2c0f9272d4e8e96585dea743203c45c539f80964c729cec84d11654e6e0ed87850a0e15e29ccc0f905ae4e5e35f8320a72b1b24190539391e622fa9c8c7bb2707253448b533b9182217a99ac055263b18cc14a530980da01bc1275301903e217a97dc23912554bce35e84eea5d3008404f52e38c524dc2966c04b051d4b1e3f985a727194b06363867ea5531afc18f52999146247a943c1450e0a0d7a942c0c3024149f63dc86230f75498613e933a8f93013c3e452398b8a4a127f1c46925312aae13c938294d309e499a498f88d24ba22eec7f90bb9261601d927c92ef188c95446e787ce1b9a4bac32514d125ce2e38fe28f1f00e498e42298f1e08a24b8c985131d121623a848492df261c555496d88ba4c02241c4690905259e2e892cc92cb11a4971496180864c224afc69125e5256617a92fa92a311ac930491d80824a1a489c26f2581242e02192c684ff09bc13f42d184e60b4216ac27305a90b4e13982d28bbf17142ef448f88d6123a24ac46b09290ee623083b8853b09c414e429b84e20a6a14fc271053d131623684c4876b11841da43b388c20eca142c26f05090a061378280859f09cc167428784de0a1a1a4c27506910d1613a8344916f117491c446588ba119223fc46908fd11ee234847a8a2711bc289449188d61242249c46b0925125e23584968a2311bc288451788de145a2bdc5c70af513962e584e490bb22dc42e48b5916e22d2451c8b71145225e45b8896909f22dc4274239923a08e247cc91d11f1215648e885491bb247446e48ad923a242a426c91d1099005e4568016915722b44554883915a220a436c8ad10d920ee456883a905f22b4417488d915a223240fc913103d23a648988e89073244c41c48f792b223da47fc95911fd25364b38964920f259c483489d92ce2272493c96f124d208e4b78822920b25bc48248fb92de23ea46dc96f11b5226e4b7889a912325bc4484945928a2532488c945122122a64a288a89133251444c490f92a2243a472c95111c9234e4a888d2914f2544453488192a2220241ac95110691ade4b086b691c72584471492192be2482407c95f101d23b64af88ec8fab25dc3ea494392e21f52495c9750fa924a64b987d4924f25b43ea46b792861ada2fdc9270bf5249649285fa9247248c2fd4921924217ea430c92b0bf5217e49485fa8473217c11c485d90c208e242cc85d0471208e42c8238802f208c00b481f903e005a40dc81b002d205e40b80169027204c00b480f901e005a428c2570b8a177c48b896710a2076410589650f0e1ee448a896f11360ddc20d52b384de188c959538f80ae4d9a20fc45f083d106622f84188837117c20d441d88be10722bcc5c70af115262e485488a9717242a5454d8b921532274c5cb09d1139e2e584e6898711b426144c788da131a260c46d098114562378514a71b17142ee45db8b8a176a9adc26126b54ce613c93389ef711c47bd4ac388e22b0a9a3c27b268d4d0623b9340a61709dc985530f8d224c3a96dc47525b54bae38292eaa59f11d4967528d88d24a32950c6272541060e13b8182a5a711d496952bf88d64afa945c053251549b631c926ca4e70154939429584ee0a52147c277051d0a4613b829089e3174c278538b88ea3dea2c5c5cf0b154d9e238848489ab11d426a44cf88ea133a266c4750999493e13e924e89d7174c27544ef8ba613ba28fc4770a3d0a9613c82a485c709ec171435984fa0d621aec27d06b9149e23b85268a4311dc29045558ba215521b0c27d06c10d6e13e835a86bf09f41af449f88e6127a268c47509a1134e23a84d28a4b11dc29245938b9e164a2c7c5cf0b1d16362e7858c8b23173c2c850a788ea429a2f4c5cd0bd14d162399366a66f11dc99b532784f64c9a30ac61526894bbe31b92eea61b09dc98646a584f21a9246bc05711ad4e26095834725ee059a9c3c1b1270b2464425c95910954e0e152865506414e0618e810101f2027a42dc85b04714dfe0218480a6fb059c9bdd30709014de644a8901923a2402449c95911254dde35f86dea6eb09a4092537383ce087a9b8c71f26df12049b6c8c1129d43a60958b909fdf3fbc874536b908a253a9b4c7eb0636093a9b3c07b0cb6127a9b2c10101fa00ba240c46909014d8e0cb83cca6b7171440085dc94d30c9c1948a689fe720042d2815726aa4b5c9ad452388ee148a7f7cfef1fe614ec8714fef8a6614bc7f7536181f220629afc27700964ce42fe80eca6bb09dc32992e500320a929adc25508664d660ec820aa40314cc8ff50ab8a7614cc90050a98ff216949aa8257123e082c42bc8b710ad3f8e0f0878b0a0e15e2627c793084d1aee62790a91fc614b485545e18b8a178235cc6bb0d72185a9abc91912af25644ab53558b8a095c2d285dc930f261c9aa8aa307c22a7a9aac3f907ce2e224c3c3fb07ca0fdc55e4985930e26141fc89ac930f0fec1fb898697432e745cf85071741)) (q (ReplayFast.packedGroup 6 0x74e05380cc8383074c0e0824eaab316dc0f485c0aaaf50fc1dc55558d0e554e36986a2aaa31914030829aaa9f029c34384c4aa9b190c0318492aa970e249488201129e2114944531f8d120bd498f554987760a92438c8711025551e4238164aa8b1cc43e15543817e030421554538eae514aaa0c045050d4976053868724ba1312a23c399288d21ce14d8339110221caa9fc57d268154f64a2953b8692242ca9cc43f0e41549623295250ec554de3d187a72a6b249ca99c9530ecd54c631586f1050a54be1a3888510c554b609986f70a2954ae34386a6aa5300441a455278ef21ce2a92c8b512b9548e4a2893ca9271bdca4955218692223443048a5910a2292617d36f0e41019613880a900ca005a595cb2b186210cc617551f91824a32a8ec80f1079546e92c829aaa3306b45c855178d121a8aa8ac01d004e0392a89c481252a1a8aa39c061055251caa88c1271721543e34486a7087e4c3a948c5330dde4a42a86c75f0e3d213e42781b4aa17118c5d25509860e0a0aa83c56b098d13de32180630cd2022c27b8492aa0b190c3698668aa07190ca4f5501811653fe9958668a93f1b6c33452698822527a92fc4d924be49a493154fd8c8619a29f1c66927c61a8a43ed49510fa20e4a4b54fba9ae0a12a7cd2e7090153de01c848125ce022aa6fc04529bd53d6465885ea9e71c241d354f1859600e446188bb105e24bc04683e7264953be43b847ea9db10445e854eb8c6e0e8414b54e983165144a73d277036153962be851e953b2a745bf50e98a7643a2a70c04529c20a12a71c063011952460d194909fcf1bf47f354e190ca24bca4554dfa8220a12a69c063035a0232a68c0430902534445d4913a9a6244aa6ec6070c7a4b4c26b8492a9b7029406654d985f60a0aa6bc86b29ab230423f54d38c862194a68c92f299f1b5433454cd920224aaa65c03706ea244aa64d3fb0cd1531e3448920a98b1b6ca61c11314e5530634884c4a97f00749b34a6d89b229b29fec62127fa244aa5ed2b9011952ee4638812a50301041bf81ad250152e601080e4a96f218c4358867118a20e449d84c5019a13dc35154b58c86123aa59c57d259d52c605392a6a95f14ec24054ad8c6a3deaa55c895295321340d854a78daa1a82a52c1450e0a0d82a51c93b0d4d528649d86a0a93f000c00282d524ae0d22a4ec9372937186ca4cc6d50d45302e2198c0aa92f02940684fe38c4a3f8aa4ac4110d124c7aa49c41106914de641a8866880f1de42034ef98c5e1ce2594c21d1df12c8e9bc946a96432c8c590843516514a060b29281122552463ac8406a91f190ca46c0630929522e3219324a913153c7f354878dee04cc2895485827605faa41c635009b01349b34c0f8de21c7a5c2cb8507ba303a54eca9d07ba0f8c55b4a9d953a0f7c5c05481809651fe31b8294a8fb117c3c38926a8f74f74141547984f609e418f47bb8f0e1eea39ec02f26ca1cf2a3bc7d90fca1b7aa3ac74103161532a39c08d25720a12a38c74103161fe412e81b11092213447d895b0a9a1d9c243865d09694e0e3f99382a8df03d407b802e81330264049802e883707643c3841aa8db1d541e8523d8fb648f4191546b8e8e06441dc54698b4e0832a33c18b0e82152aa32d0a505763d5aa31c86d10c151863168480a78710fc9e1545fa8be0b2415d9090a8bf3d2c15e8f0e912f1784a2a8897123d517692a802f069a0f32a2dc351085151661a0841ea59302dc13d92c8a8af02dc075544f87ce513aa2ac3e703121d0c1dc545383421552a28c7410ec5513e0c4944aa89b078c10f413f828604fc127544b8ff24f9612e93e499e3006401080ea999b079c1274a918b6217a2547c1e708552a065408cf1152213d46664a81950213e427b8cc895032a3c2798a80820b1b2408284eea77f1e2c9df544983ce3f92a23c6ff0e7105760ed859f02b9511608082a10645038e02380e2a887018414e54398d9250e2a20c7df0ea21d5c7f3858ea7074e349c187b8a87f225c3ea53918fe64e42a1ed365064550ee23b84750b1950e60828322a86f079c1115435a86206d246fc85d11bd50ce0f6824ea78707643c393c3041950c6425885890b7216c105542f839a05f2a16c61f08fd4c060308645260125ae4b587b890a3169c428542b883a15ec45688a0a72b04149ca5429819a509e41d88c2a84b19aca11c92f11754fa613393e8a8430124a0fd309005d50760e68566a8374c2404f5419848a0492a02c25702ae50149aa541783d216c4112541581ea048aa09c80d256d08260ab8208a8234f74240540f900a4adaa06c0550529502e3f093c4a81323ec48a85e0a80f01c401753eb83b24faa0f2c1e303ca00ba9f5c43f27d54ca60f39328a80b4e140db540381a2500635393ff907625023a7c74f0fd54ff633593fb925e21929fcc4c51042217a9fbc03f01a14fd63c885af0f894fce16b93c5048a4ca29e7c43f279d4fc62d387f30bbd4fbe3f0842aa7db07649f5c78708394fa640685e882e305c40b5802ea7cf24a447f854ca76f201c9db53e58bc24e140da53e3925e24e29f0c31d06461b0c17153df850a4f7643688c2a7b709240eb53d988ca4e740da53d7a4aa0f3a9eac79d0b254f4e0ab81b0a7a3037406b802ea79f1e1c0ec85a70fe6095c48a891711364b544a6841d041a1eec93e80a50d12) (ReplayFast.packedGroup 6 0x9743fc938d06274d5c3b341f98156019c26285f9002d019608581a32b42019208ac067101d019676f80650dde18a424088bf128a1c6c18987a12b8a3b42032c1151dbe18a424088bf128a22e444288c3021634142e885c30b9e3b0c23b92eb1c3e0194ac28da480cb1bc4423862908d20ddc485812b0e421c7c12881db0dea0d241a385a10af210fc0c48909121a224c451885d28aa01949f641159dbe18a424088bf128a230c42388b9110a11a40858d050ba2173c08a8ec308ee4bac70f82750de22a0c76895851b4a0ddc485812b0e3e09440fc83472b7e169c39055bf8b9a17442e185cf0ba63394663819128ce2c1cacbc8ff10b12a0e76f88bf128a230c423862915061e842e885cf08ee4bac70f85cd2b0a16ec6d281f312152a0e76f85d10b9e11dc9758e1f0de2042c0d185cd2b2e1c6a08acedf0c52120445f8945117223b408581a30dde144428a812d022a564c541871b2b431d6499e55938216068c3ee87e707a6564a541c10b0b9a173c66c818b04ba1fcc9c3938c822b042c76f8629090222fc4a286ef117223b428a812d1b4a049c48881a3022a0124541836302f207cc18985aca8070fec93d41158c52120437788bf128a0454541c3130e4104563148481117223b43778515025a042c28888bf2b8e0454189c7b31ca9045648889450c5211e42d594710e35042e1898ea91db61a1c0858e77022a3b44a018ec30ad614a4ad08a831dbe1bbc28a8011000a131c46784829507500c76181151505568634388f111e6234c45f84c70006120aa01c1151da23b6c0858e770ba2173c23b92eb1c3e56146d280430a6e04ac24188c3108e05841028e54990701cc3bd4af58a7614bcadf8da4822b3b6c0858e7719061f8c3ee85cd0b9e16dc2dc81f3022a35b410e8da50f86010cad195890906324476188c30a1e211c0b041158b9e17342dc85b71db6042c73b862506263aa434380a7007e500c1848e5482171f8c3ee85cd0b9e042c57a811499bb1f8c3ee85cd0b9e2bd63e185b6822b0454761810b1dbe3b6c1898ea90fc61f742e78ed10f8214ac540c56b0f5e337208ac5cf0ba2148499b8601297d042ead086350e120c4c754846d15ea320c68287e90fba17342e185d3009a34dc46b8da515aa04b401a83d30ef2128475b86dd1d26151c2a284d900c6574446c88d1105e231c0448493020e045408585f51502005c3b280af12ae2162ae8ceb706263aa42508e9309b23b6caa794ad1ad9573e4128829102224ec24985eb0d4d569615f93afa5de373240ec81d117d2a0e76883131d5215ac541852d0a5256946d24a8386263aa412685cd0482173c2e98cd9196e3adc26c84f51d264ebc54155cd875e387aae5c11109b229f2ae4c0c30482091c2e78149040608842b5852d16ad571e1be8e54ab53030caa3c5cd0482091c2e7958696bf1f8cab54b5b89024f74aa0431386263b0c2e885cf0ba6133c26680270c1e149a58fd54711850c4e2e785d306264b6c6b643138482091c0618313044a3b6c1898ed1163e320c2e78e550f6a081c5ad850716bd2c7ead78313ab52369418995c52b86030c3f187dd0f860c4457d4313ab8638040528edb0d12030c2e685cf1b9a189c183803d06262c7cae385b928071e8476d81f32805571e76d8307163e57162e685cf0b6d2c7e72a8edb01861f8c3ee8241048e3b443e282250f6a081c58f55c38b9e174c060869b09a9570637f835eab533b6cae095a92b7239da519c111146556a601d812d08de14c4ad49310ab83080472a4aff95fe2bf2575c5cf0ba62bac2838ae69447044426c8a22ab7f56147614aff89e62bfaadec7a10b6d56ee096937b02c12bd657a8c830fc61f742e685cf0b6e2b7c56d85071d864cdc37e87c2ab73173c2e984cf099a006c2ff9366ab6f13cc5714b0781e203cc4074b0392ae1d9a57ac5cd0b9e3b44ad78af51da239543da8eda95eb2c0c57a8b06ab6b17442e79582ab6704e40bf536b82ca2b469b587209593173cad98ad1159210d458155b38b9a56cc583859d15e156ce2cc8af58b2e2bd2ad8c3791ca956be3f187dd0f8956b6120824704454a5e2e785d325b6133435484cf1ada1a043038e0100423b6c3bd82f51d2611ac312929726212bee02a94ea95f317342e885d315d22be42798afaab571f8c3ee88d70f8556a698381609907320cad3c7e90fba1b92ad2c8d71ced56762668ea8990717342e88c9d2b3a17442e98eb709e6320aad1c53b0a623b7cad0d5891d85567e41a8828ab3b174464f559b906a205aaccc13b0a4d565e3ac8566ab0b17442e79584ab2b04e498c55938f024cf2ac8c12b1722563e0d1933cab1b14bc6b2558b8a7614c46ba8d652b131bf499b5587843e16e2ac2c13b0a4154f6378812b090222e446188bf110a211ca9e558388ee4baaac0cd5d268a352aabfcb5b0b322d5aabec79d03e210aa562c44b087e2b12abdc629128e253c44288c124e21202abcc6872a271894a8946f58dea1e1c1a455778b8a168c38985dd26ae1d8a97bd2f7069155d6a118668aae70b24a6753b384764ecaab8c06b0535541e0539506aadf0c1c48e54b7814e1a1ca5b55678606559aab6c513001a1252ab5c5050b2a162cab4c56b1921559e1c2820125060a1aab2c69b09a5558e30d950527f60a0aab0c1a30acd557e08880d2aabb1e443f5555b821e))) (q (q (ReplayFast.packedGroup 6 0x230c41d88b911da173c2e9952d0a2a385c0088127190a072c02485cd0b9e1a3c3af8e3307223a740bc8ca503e61ea627a80ca8d1f1c6c3d98e4a871b0c0c3438ee30bee0c0c4f180150a5200fc032861f090222e4476856b0a2a14440c68127001a231405384c3117624bc45f8945118620ec2f7838d0d1e1ea438d87b31a3a187c161866a8f53187c24088c3105e1d7c3d481a3039a3464161808c8f531d7c2e685cf194a51c456f468f814e17342e7807f0092072c347875b0ebe329456f944b0366136442488fb0a991a3e38f836302f207cc17c80d0871b17dc18189e3002a14a401f80650c3e120445c88ed0ad6145409388c5014e130c43e88bf122225140618241048e0e3402481cb0d1e1c7c1b1822502f11a3e0e5875f10be12a46df84d91b850e3618189e3002a14a42fb803f00ca187c24088b911da15ac2888515031a231405384c310fa22ec49788bf12222514461883b0bde1f742e687e70b9e1a3c9b8871b0cce19ac3d987a911aa2c043c083d315de33641c6825d2952223a580c5cd0b9e33b458085a709e60fbc9f28c19810e032a46ac56519b51a3e34380650ebe1a3c0e68e3e8d1f01943ae875f0eb617dc2b58515024e21f442f8cfb0d1d217e2e78821263207cc2d68715183120861ca839b1c110056ac280651cce3a04737861d0dde14ac6828cd70ad611b4a8388d5104223cc42f80150a2934162e885d30c8a190c670cddf268a3982347c68b0b861a3c49589010ad6144428a818d0a9a121c25a4cd78d0e39f265ec5d10ba637bc9a28e9a96ab17442e79598946b561475f4a098c7201324f1d5851d7e01943f487dd0ba2173c76a8eb50dba1b4c6538c9f0a0e32522ebc5d10ba61914321848b9bd24d14747430380ca282446b8b55060639cc01f80650c3e562475f80a708da17442e785d3146a323c6488c8113c61204286850f097222e4407892100b6122c2eb4a35807e0194ac48ebf014e1fa43ee85d11daa28d428386d50dbe327a51ac6870c3e131c486c8c5117211fa181cb55014e56243f18cbd0c3e00fc66b8a3508fe230c41d890d01a20b9457d8dc706063942486c5cd0b9e167c4864a35818628d266bc5292ad532f6ac480c30fc6173412082470b9e39bc2b5956b194a16941128b46977b00fc0688b579076230c23f4b55ab12030c7508ea51cce14a451ac5cd0482091c2e78c911926166c1128b4294135624061824d0482091c2e78da11b2e08846ce856b14122d5c2948d8f290634346cc811f022228d2504cd971b4256246ce856b0fc655ac2e685cf121b1694652487d8ad654b22ebc63d0ef63a3a2bdc6ff02720e641af45758776490a2b9c62d2a8112eea4b9427090512362e785d325b50a1e4ab892883f3567c045410ba95a173412082470b9e235cac3406583f239dc032810b11ae3692085c1f91cee019408581a30b9a1744a4185671a6e1de40d68e3a83f339540fc8dcd0c5a011403285cd0ba2042c0d185670ef238ec1bc8edb060a535c14341f980ca562476181f90216068c2948ed12b46369457d805507420b940bf817d027207cc10e8e1f1ada395476d803f0c4a11fc43e88c31c0220ecae193ed01a107e6032848d03f2010c02293af1b4912363128eda83f30194ac48ec30216068c2e685d10902230c43685670ef238ec0fc8127025a04cc6d28e1f073205fc02480551a6e3734ad295b1050907e60fc84898b9e32420fcc481117212ec5048e9300ca562476185cd0b9e07e4244856d0aea3b4475495bd252d122608584bb0b9a17440d185670912136475b448982160974476881100ca5624761846f1a0a170c75495c31c0209cc58384890a2617c437486f7092a387c24686f300d249fa246c0650ba216542cc859b19ae2d54396932906be04e4ad6448988de143424441f9890222e425d8a091d26042c03285d1117a24ec462881111865624761846f0b9e174c65a89fd0316151475b848d101e124c05085ef0c8e07e42678ea883f3077c085825d00ca5624761846f1a0a170c2b981f910ba1f5476d87fd0fe61a7a246c0652b123b0c2e985d1196a1514286810b031627f412e846f1a0a170c033848d12421a045de885d047224342bd86871db515ee3c48d050b863aa42bd95c30bae3804346892a977b173c2e985752b392bd6035864b0925282603285cd0ba2042c0d185670ef238ec12587e70ba64d142548deb079e34dc75b82b3035a0184a7b8da509ea490cae68c38897701942e685d10216068c2b387791c765624761846f0b9e174c66c8cd119722824287850d09123a4c9a284a91bd634dc1598bbc8913173c2e9848b0912203c49080a109761a0426a8ea8829f1bbc568928880cb019473b8cdd1da2053c76f87e90fc61f742e685d31d6e3b6c3e086dd0f5e338465e84f319c505662909337004618243bd414f88e23b7c08585d10b9e2bd46d281590a66053c76192eb266e148470f86012516007425084af1db609d42428d6d1d6e3a4c69b8ea908d6018c05384d9102e234caa74af59dbe5614761852b19ba3b4253dc5d10b9e174c53d850714f9019676f8af51dbe18a4032803f008601146b68da51b9a561476186ef2b2638ec1cd95c726161d6476d8e5505ca0c2c3d88e010e361a24a51894aab8f01146e680431b4a042c0d195bf873610329f6c0a71d512a0e0d195a09147) (ReplayFast.packedGroup 6 0x18dc97848df83964cf2410cd511ae201943f487dd0dbe1b54ac28d650ba2173c63a84631aa515ae139861b298d08963f187dd0f8a237c2b5882107421cdc57d83a10aca1fa41268241048e05f4190830b044920864108ee31dae1ed472e482190421ebc3d98e5a90433b543d88e528ad7237c00380650fd21f8c3ee82470dbe278c53e856b1ad23b5418586d51ca637f42158c7d18ae118c2178411104230b253ec7e9049a173c67786d51ae227e618583208ad727e436a8d71091a56142b54a7b836228269ce846493c71fa43ee86df00aa01943f394eb24e61e044f186d51dc638fc3af8bff065a31fa4f1c9e313f317342e7931693c73b5476b8e390daa1d7c67a456b9d5a15ac76348df9b4236a403287e90fc61f742e685cf0f8a1b7c36a931690af1b4c0888546800f237c00347d590ae1f5246fd5c30fd2093419048d5a79a22e22ecce4f1ca61ebc29586d319c515be2e885d30c8a190c1c6401580ca0024432892f057a1884003801509c6533c6d4401580ca0054ac2800910ce24ec43588c105f200f431085cf0ba656e4266868129323b547638e7d0a521202064c68929310056032800910ce24ec435883905f200f431085cd0b9e174c26785b90b6e133405081f30f421a040648113294e3ae2003c0650b9a173c00a8007007a0be4004886b107215bc75685b9014e07cc068456f80ca188401e82f90012219449782bd0daa15bc11686688adf1a1c053856e80d304e40bc4009807a188417c82bd0505001e03485d9006600fc0038dd11cfa282469d4007ab0a00fc01980650fd21f7436f8009000e23542578d1091ab00c434740099b8e39bc5048d2e800f186c01f80090006001c2e88e671a0a1a1c36a8301293224dc4628921098e14342858cd2911f18e456145478ba2173c2a345d98bb21fa43ee86df0186019412682411d72048ca62487d82660d2242fc4d915e91ea621b95388bf34bbc77145d980d2005403285f90f521a1c053861b0b9a173c1809499127e20e42ec47a99b824bbc75845f980ca186c00a80692b0a0c042fc8ea11b82015436a868f1cce14bc24088bd127607143d88e4a8d1f18e49b3468b818609342e882410b9e3a7409181130a8d17e6032861b0d0e17e441d8941293117e605385cd0b9e1766068857183e616e22b6c687014e17342e788c3117a20ec2b6456f8b9a173c4358867107215b649d80d10d4e07cc3d085ba8a1f191428745498dde1ec49984547950e2a342838a8889131884955438d9d2e4d146f643038c8a190c110cdaf268a36fa034d5a90029019e10f85ba802b019418180151b42365c0338dad1b42363c0618241048e08840348dad1b42363c29a848880d3138c29a861d007e120445f8945117220442368cf90ba2170c2e7856b0ade367423b92eb1b0209d4378838d0eb61d74490868b097224ac48085470a92152c03484928a8f17342e885d31982166c5a844e38ba2174c32286431af64d146c9438d8de21c6c3d98d8880cf01940338d9d0ad63664061824d0482173c2e984a1095e364c686811f2b95019e23880a708da17442e792eb1b024cdc29082750c1218040938023009a1dec6868d931b3200cc26c80631026231caa640158606030c12685cd0482173c2e989e3002a561403384a1095e047c1c68eb31d1634bc26c811114f229fc2cb8a7c871b0c0c4f1801500ce0e342958ebb0186093412084a1095e3a6c08f8d41091f13640888a7a871b0c0c4f18b5f00cd06be0e6933c80cf56147508eb10a561f8c3ee87c11d5a1ebc64c401593c60c0c03287e30fba561400a84690c3e00fc03381af1d423ac429486ef090222e411689210f823ab43d789f8845b17442e986450c86378c9a28e84835f00fc032861f08d256142e885c30ba6029c1168d031d9a06bc29a878f1172230c45d881124b22314417892f098e13142b782c9071a3a2c9a295511bcd0e36321806309c60e3424a422d807e14a4a8388cf090106be032861f2b0a3b3469785350952120474588b9118a123c262406793c60c0c00a803f00ca187cac285cd0b86173c2e985f7035e340c7508ecd014e14d424088b9117e25141168d2f039612a4745854700ce01a475984d9190a321c56c85710b3217644119083109206d22a3d58509523a2c4088ea112a2123e26c8eb2845b5614087822c871b19ac046875b0eba5334a33422d8a6a00fc30f8481118620ec06582071ca106be2fb85ef13c60c0c00a803f00ca187c2e885d30a52120445c88ed071a3ac40d78d29045a1454006848f1bc64d1425a44e591be1392247c8b924b2123a116c03f0c3e14a424088b924b220442f785d10ba608b4aa68e85268a378c287c061091f0adc14d422d9a0214a42e1885f0d6615b43c4803f0c3e14a424088bf128a230c41d88b911da20442fb85990e361d6c3ae89271256245446e822d09d2143c2a387a8845b08b4078848f0bc1143e46e82390bb213920d7c303071a3ac468089e3002a00fc032861f0a52120445f8945117223b440885f90bee17bc23485c30d1e1e242b684a91d0a06bc35987a90a1e15142a38b0710be166438d875d125608e42ec8e9c90bf173464947a98bee17bcab6448f807e166c3d441af89523a140e5807f1a0217342e185d3091e124c2a380671d3a321c56c85d9286206ba347c03f0c3e14a424088bf128a)) (q (ReplayFast.packedGroup 6 0x33f42f585f30bea17342e785d32b124cf444c87590a6204b42408af115ce2bbc45c88c311762c1c423882f125e0584046866f03b6166c02f87fd24710ed60d386430c8a12841da8d6d1c0232f431a8e8b06fe2b0c1814e8b834e190c32e8225060638561bc8e489c03069c32e83810706393a1dac3b50942069c1b186430c8a380465e87790c6a1ce437f8e1506de3922700c1a70c86215e1c48e488bb317342e887790acd0ed60d386430c8a1fa43f187dd0cba089441083032b0a334c2b78cdd0dba226465e87c1070e17620d3c6430c8a17342e8865d034e0ed468284af1c76215c11288210606073416180370ace15bc3ac8e0090af190c3228857197a0ed468284a108e233f4320863f0bd617c43f4824d0ba2170c2e780351d160c0c1618cff10c621ac4348867110a23b4422894511023adc44c92eb0a424cdc70a8127004e183c1a4840f06423a1c36d811705c60b9419c4eb7825a14cc28981650a2a1c7c390818b0eba1e149f34ea9a61a17342e885cf0a42008c74ec2a507fe10042b34e93840a1ecc0a74e8b876a223c6824857876a34143218645034e17ac3bc958929064cf444c8e3b034604b401a885702ca210c4348cff060639561ce930c99ff0b0c1424857876a3414a418856876b190c3228e8b076a308e29d8531197a562444c43b59d16010c3218645034e33f432085eb0be217cc2fa863d0ba2170c2e983b5197a1de424088b9118623b44238cff268a1dec254805b1c7656446ec95b50726226409685150a262e440b3880f03b6062c2a681a9184603c4acb4cff9d16010c2f581a70c8619141da8cbd0ef2120445c88850be218f46f089672b22385437f839306ba008c1524967875a0eec70a812b068d0ed674580431caa0c0c3218645034e190431f85eb0be218f49b8875d0cc60ed46f0877b0952259c02d8e3b022e53da1dac043090222fc4a2872126e20f4c67e85d10b86174c9a28cff1252224c7498e15076a0e3c1dd8b7e9d27010c24088b9110a04ac1a39455172133fe2e985d1268a1e947244cfd8ba2174c67f934519f939562f585f11ca93a2e3218645034e17ac2f8865d044a2084181958519a6011444c8cbd0a5e39569b884810cc64f7a727c2250605387e6f08d5d80e2552255dc8bd12761a7a553c21d0b710ff670a93451bb1069e32286431ada17ac55395b5034e38ec1658d5d07fa05240d68ad5113204b470f8d0510ae4a0455d83970605215e25088569c3f04b42989518913317442e98de7268a3a2a1fecd5d0c8a190c6b681a71c760b2c55385eb0fc61f7432e8007044a208468183031c3e04e49218399009e00dc0d183ad03020a1410e886911320ff43ac87c50e6d357632286431ada069c71d82cb0cba32f43af8d5d044a0c0c01b8e010add35763ee87e70cba1e040d381ab8b9a17440a48ad50acd069e55395b50c8a190c6b685eb0be212a47458e4f09c6357472a81a7197a1d7c25793711a09069e55395b50c8612a47458e4f09c639546ae86451ada17ac2578d05282256d432184a91d1639546ae812d19fe19042f585f10be617d42e18481172222e446181ab034e23b442385150a26059c2a681db120621745838c23072e0c0c16082849847174c6114e778c6e0e5c9d34e558c86191429885331a0a520c65e4e4f8396387a6aec043095e3412553c6450c8635b472784e31cee378412587e7079a18f499c86450c8635b472784e31c7606b41658e551cee1f743f3865d267a1e0455388578c86562474586451c761fa412687dd048219742988d05295a3a1c6ae811f0ade1b7442b4e778c8a17ac31e85d10b9e174c9a2877b0952376468984a1004604ac0d68d05172214c42908de69cab092c3f383cd0c86191431e8ad509524ce46f04e4f84961f9c1e686450c8635b42f5863d0cba052454483030582387c0d181cb1c7600dc142886b105a393c6f0808d00b60a92727c77b00b6023271dc5d10ba634949a28d129c3f19143218d6d0cba0524544830305824cf43ac856f1c02011401b8d05094212bc6924e018c8617ac142886b10ca2304497866f0da6380468284a11d0d38062f5847e9b9b1e042b34da58ba2174c9a28ddc9adb17442e98e31268a376a69bc2c32995340e2e885d32b01340614d8cf9a4b2209267ac2ab0586344a677c3871bb90c0e2e885d30605338e71c83791ca5335eac28cd31c6e0de47284cd38ef206ba642cc8506ce0de47074c859c5a0db47044c7f905e23325ffc2f71c8d2c06294956891af235c4104afb857a0192410c8211b512b7e31082bd293d20860038d450b9e174c58082251af209bc41080650c4236645ff84e31b5a2b7c236892512761b4c34f87af19ba3682410c065044a35e43108afb0c6a20846c74c578b9e174c05c84d497ff1a1c3448b5f9b2e570c6bf4afb844a35e40038d4500ca2bec7bd8d8e96034b6c6cb4afb8c422086022847f118621b415e94d8844b2a240328821044a36a4a568d8f0c3e56246ce863709c601443f487e30fba091c2e785d325b6365c3438afb052e0c2c6c486df08561b546318c4d085e307257dc46f0c6e0d8c1cb8d891b0209d437b81332a42104496f8d7e844b33741124adf8ba2173c37786f1151b3674ac18d80951308944108a7f843a17342e785b894fb0934120812493c71f0c2de4821844a001c6a28cdd1042) (q (ReplayFast.packedGroup 6 0x90412385cf295a019a110ce391a6600d4a69414d8fba17342e887e715aa373200ac38d0442005430f84b900b218649b3405f87123a4a00ac65d071a0884112801500be05341818c2309710c0e1128de1029238ec3ee85cd0ba21f9c2e78e872b4e0c0c6b68ad5035a159c57c87812b1222642838aff15d50c0e986839d197a14cc44c93370c123aa20a6c38d0442223c25c8469002a38ec3c788bb125e020c2e685d1029a159c3ac82c92649053623480151c761e3c46188470cba0e341108225076a00d40d18b9102c20d8c1818cbd07120532181c65d071a08841128637052a014468182010299017e32e838d044208940a480151c76056444c846f00be32f431b83030d22006402c877b097218243c788bb125e17d499e8739073a2b52348c38d04421974112805f197a18dc1818159113211bc00a8e3b02924d9c25c878f117624bc2fa933d15aa182e1ce82948beb005471d80830eb21de499282cb1ad90c0e0ac88990a6217d202fc159113219741c68221044a14cc0ac8899002a38ec164805e82b317442e7815880bf11cc181865d071a088411283b5002a38ec01a8cfd0b8611bc30587590eb64cf40d184a109721e3c45c88c311da211c41785130a2a05840ed805e8c17005471d80830cd624cc460878f0beb128425c42218ba2174c110438d802a38ec041838d0aeb00dc310957305f624d44368488871b17442e9838c8a4f1a043438c571bc512e62e885d319c10ff609c8180876b04b409583b511321c141fe422d834617620d3c3bb080900562548e87095208b43f487dd0cba1b9436d8e49002a36fc2a68d6d058e542a00ac01506c612a472486db0106188415e82f729920a0200ac4a91c921b6c3ee865d0fd21b946f0822d034e181c04194811b7e188400a82bd05ee340c62b8e8509722084020838509c512e6236826f0ba2173c2e995851132149c6128c2918560a0425c850d28c5149e1b6837907fa15d46b644e38106077a00ac4a9045a069c304865d0c4200541da80412ace562444c85310be90ed62e885cf024e04b42938898845b069c3058cbd060612a411643038ba2173c37786f111324bac1fe422d860636fc1378de100e232f430e81a70c1a182c30486070106197442b822d000e208415e8d0300922d541da8c5711323a1423789210d2237ec05b802f0272138c1fe422d860636fc65e838b008208b242bc61d1172215c02084af295e398242bc8631bc218740d386090cba208415e83b5050a01142fa43b586ea0e041fe8d6d0776493a181ccbd0c3a069c2fe80830cba089402593a701da0d8c1da8d6d071e0ff4378812b095e39247308469008614ec18188b909010c0e13a888512420d242088dfb2b860c0c74243b586c619741128149197a18741e9875f074e56d444c846f0dde14cc38f8947129624ec1da45f3879a2aaa1dac0831c920ed46fd856b1d2d0ed617295c31d0a3a5c34392f8834f1f743f3865d1906378413c8071034e0ff4ada83b5113235b42f98dbf044a012c99c8e77197a1e041c1875f0dde307c1a6834f10ae1874299871f1cc2251c2388639260a49ac017861705ca028416c868105a637ea42bc6ef0c3e010c29893708be7069c1fe83b51ada320c70a8c830be617d62578e608be7069c1fe83b51ada0b043108045050a21ac46080452859175e299871e8adf14c424041a799063784038824b0fce0d040d383cd0549138e13a95c31d0a11b472482f70502218c49083038d0e3a5a0d3cc831bc24ce40d383031b7e153465e83770a9a32f430e84e28a9b0e74a4044e39bc21bc44b3888b118212bc7308043295d0c0e0d3804106e608b60418e8703bf188415e8adf27f60a120d3c0830fd2093432e82251b7e18841908e872b862b7c74b8e8512620bec49d95548107197431e86450c86069c0418e3b190608b411288210606138c1fe81df06ea35b46698cbc89c718f43228643010638ec641822d076a3a2c6b643b59906387a116c6450c86020c71d81a706c618f46f0822d0606520442b8cbc845b0dcc1bf83fd1aba35b20efc1a70cba0d9c1b48e4e8107069c32186450cba138c65e8083044a0c0c1c3814d9b4a3922041c6430c8a138c65e83b51a0a00e40d38cfd0c8217ac2f885cd0b86173c29d8377090222e446188bf11da211c417894507fa56d444c8083025a144c0b0851503e6076c02f86630e361e842d085bd0bad020e322864309c632f40d3837707fa56d444c83b51a0a00e42f5853b090222e447685f1029a14540d486430c8a0ed468284e3197a069c1c4853b029a08b467e81a50b8619042f880390bd6120445c88ed06ee0ff4ada88990a261534481885d11fe22ec497863f0be617d40ef8577101e24a4041875d0ade1b4433743fd8ba2174c1fe422d807217ac24088b90be617d402e880f015202ac11695c31be9138e321864515ce334c2718779076a341401c81a706c633f432085eb0be217bc2e685d10b86562439b856711321e840d18531025a120445c88c3117a23b4423882f1276144c28a816103b6017c1618661060618dc14882e50d4215ba02fc091011a094c02f805d2b2e1532573c6430c8a069c12585d10fce174c32e8d6d1c0232f4573822510420c0c1b38e8b268a0f3c577d2431bb12b9e32186451ada01fc0a48ad5035a190c3228e01197a0b2c1da8d050072) (ReplayFast.packedGroup 6 0x1d64a7043b58b9a173c4318285154e372a1c6c61f0d021a1c62b89131b810d9e00a846b0106092c3f3865d076a001c11288211a9636bcac2826f0c42379c1b3844d0972334c6ed83cf0582490c6ec86f7097e377c1c682851bda218c2938920897f19741da8821000e352cac28de7089a52b425ccdef0a5633746f4444d8cba0ed441080071a9611346f795851bce1f8c3ee85cf091a33746f18de91bda1f04540444d8cba0ed41128daf1042334c6ed82c10fd21f746f286dd1bda1b4c5df436786ce33bc6f7436784961f9c6698ddb079e0d9c57743b5802a19740a883b5097e377c30f838d0902230c41785f51bde1134374856d17220d8c25c87590e7218dc6d7837f1bb617646898cf529c512e61da84bf1bbe187c0a880150ada2e4422685f51bde19741c68481117624bc25c8de70ba2173ca45861519aa143466d461584961f9c3bc8ddb079e0f5c2b28ac08adb12e46f3844d0dee37642fa8def02a2005425f8ddf0cba0e3430f8481117624bc12587e7034615b499e87590ef2522c6ed83cf05820f8c6d78397180511362fa8def02a212fc6ef865d071a187c24088c3108e22e447684b91bce0ed412585cd0fce173c28a844d1722059c0d181f30c2a4cf46f487790b76376c1e7872d170a300a226c151097e377c32e838d0c3e120445c88ed076a12e46f385151186211c2e685cf0ada05840f98615089a16ec6f4456d8bea37bc0a88015097e377c32e838d0c3e120445d892f03464cf43ac877929160fbc6ed444d8f42054425f8ddf0cba0e3430f8481117222f449d856d1bc637746f6844d2a5518560a885cd0b36324a2fac151097e377c32e838d0c3e120445f89450972379c1da86ef0bea2e44541871e8beb0e246ee456d802a11ac04195c31bae15ac6f644bf8972379c1da8151002a15b4a418d131bca00d4adc8de3097e186c6f644bf80c611ac04185d10b9e174c26c89fd196a32dcaa6850d119a231c00b84bf124515b625c8de702a2005423580830ba637bc30e86ef1bca56e46f184d913fa12bc689856d2a9a1a04a7a456d806a005403184b91bce1bbc30e83b502a211ac04185cf0ba627f4aa68cb7119a231c00b8923014212fc26a8de2897305440a48015049617443f385cf0ba6197423b850525d60f4425c8ddf095e3794ac493370a420534307802707a613546f184d9196a30e43a381911646152a25cc5d10b9e11dc9758dd9076a05442e6865d0c3e0e34ac493371bde1ba41bb937117221d64ab043b58ba2173c096812b1bce560c6ec438d808601141128dae82a3054425c856d071a0e1472395890a6239421c6c56d097201043108151002a17342e885f5071a34841618cff10d60ed441687792ac2538a1c6d589008218842e685d10a6234bc1c682c319fe1de44358567105a4ac22fac56d2b1212e402086210bea14c42ec8e37058253ea2fac56d0972010431081510bb238bc160828510ca24bc04186691cd61b4c73e45d98b9a17443bc81d50acd15b625c804102a2005404185d10b9e174c2b68ddf1d020e2c2998e6f08ee4bac29093371c26049c01386090dd2183c26a8e670bb2348499c83ad057a54c22b6c4b9008218840a881490ba2173c29d89df1bde11dc9758521266e38a409380230c121ba41b9856d068e0eb415245d98c4209bc235806319fe218c408880f124212f4aa6456da9aa222a25cc1510cba12e42b685d91b7614ec6ea45d9829217342e885cf0bb2185429d89df0bea37ba30ac5cd0ba2173c6ef8e6f0beb148499b801d004618243008e9d052917660a4824b0ba21f9c2e785f51bbe176473745f58292092c2e887e70b9e14ec4ef8def0bb311dc9759337029a0f3430493388adb12e40a88149002a1fa412582470fce56247378dc71bce187c02182770c6e15b41c68221809601c4110438d9c6e05246978ad5071915b6ac485371d7e18dc02185cf0ba60e7424782950522183c00d805105ca3b1c26a958b1d4215b423f44b982a2052400a87dd0482091c32e85310a6636ec6ef8e810c6e08b41da839d0ef2123c14a86ff1c8e0144709836f1ab2087c9bb8c1f04022c2c3328b26876b0ed430d8e7c891f18dc1ce9526876b348401a814915aa38bc1c6d33d059606b43ac932c845b18dc13b85050fd2092c12387e7009601c42a682219cee03b41e681470c2a1cf20a8c1510c024cdc31a8cdd0769054602680150ba2173c56182211ef60544a5f852082a305446978533021635020a8c1491dce56e423c824d048205446a48dc11b8e047c2478dc282a3018c2ca846b010609bc31082c3045a538c9968825105e209c408893510ca553424a866919fe1d043fb838b070a0dfc0a88763101e256c47c853d0a12248425e8e4a845b0b0c31080830346056c1428865125e56843354221871a0ed4110852d1b8e34bc75982c3006e018c116808d034606b42ec8e36845b2094408954d09b256e47504221876a020c2e685cf1b963afc6998eb50c420b0c01b8063044220944178811126a553424a86690a0e13cc65242219a66018c110822d01190ed61da8ed70a663afa1dac5390a5a3b321c6c4710ba2173c2e992eb2b12148499b80270c1e13541da85391baa35047148eb11d761884161803706e613641c68284876b372c76b8d331d6a3a9470e82c309b2532c1c6d54d0607232c43540678b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1364adc87e90fba173432e8d611d42044454284f30dca1a2a0d3c0830b9a174caa68cb914f2204408884f9125a352431086688303197446b41618aea370a077c65d11ae5624a418d2f0c6a4d9c0298d09021656e469995c91a51019eac4824d0b9a09042e9865d044a05240a880672906395456a95a701de05846978d2b024a1b6c2a38cbb09ea337a0b0c65d044a06b471b8e35049a090409286db022e151a077c24d04822bcc0928acf066e2892033c65d044a05440a4800f001256241b380151cde04b41168d21006a019c71781ad29a620ac421816506f6391a033c22507fa01446ac81490482091c723821f04022c4a007c0092b120d9c32e800f044a4bbc0a880671cde08b41648d2080cf4bbc32e82250fc6092c2e685d10482091c3f39483261a39541cb8ad5079a10a42b3872d00ce088c07782cb1a3a34cc564820507c62cb2077c5cd0b9e38b471c82052afe2d62007c009001e03bc32e80071042334c0c08d5081df00240a880ef057a52b46dd40ef81de188416180412b120584a418e6f1c8e3564096956682c334bc096828681df09041238149043e09346dd8db71a92520c1008d11023e28cc6e1400f85820b2c6dd94831a21002632e861f001e0e640048161058203bc6db8d49000e00ec1008151025a0dec9be40ef8596187c32e822502a2010c09684811172230c442884701de069ca408e7706c6383c2848d4e82c300241e98399001e187cac4836704f21fa412582470fce19741da82250c6e05240a88043025a058424088c3108e08840d3cd1d034e34221dac0090732003c00a861f0cba0ed40038d491aa635c4022837912250ed630f8151008604b424088c3108e21b427b8db71a92069e1bd850882c300e400a861f02a253e4a6940ef825a1bdc1b48b9107c60d1a004c3990cba03bc6698821025a05443bc8009001e0d9c1da80430c3e12044618847057a069c2a6839d081a068c5c8816109720b2468e44b984020dbc6a742879a3a559c68441a79a9236dc1c6850881df00241cc800f0c3e19746a880070076054409684811186211c0778db51c5a08040b3836329020b2468c40ef857a0026007861f0cba03bc02281a71aa2001c0a88481118621b400441a781de0114007861f06ce19743bc8cd31042054424088c310da0a141b183730012069c6a740ef801e005430f865d01de35246a882250a9a05440218d090902230c45d882f125e12e2077c3990c3e1974003803b02a204b424088c3108e03bc6da82871a3252041b18e2d0a1308040b342878106187c32e80070076120445d892f0cd61d640a4807f15aa4cf2077c0150106187c32e80070076054424088bb125e19ac33487f7118620bc45c88ed10220e6409687090b860a1c67d85d91a22018caa694e3092a53dc35881a503521514a2880ef12a6257442e89270aee1bcc28a4287802a020c30f865d000e00ec0a88481117624bc3358669118620bc45c8399025a1c24235854d097233dc28487f70ba2170c2e98bb717761ac42a2828728a1142647686f30a2a1e244d889208973020c33587592b1e538a1ccc00f002a187cac48709010619746b280070076054424088b9118622ec408882f10da24bc1cc8e37097219ac33487f70012371c2a68d2f00c6538c24a946728a212fe47d89528973562425c82bd1b8d12e62a682c91a5d0e6632e80070076005430f81510902230c436882f108e12e416082cb1b8e0e6469744b98076534c69784f71b8e0e66a408e7706c6394470d82012589003e00a9589001e0e640a88043097e12e227bc37f050912fe30f8481117624bc16395031d6512e600a800f0732010c30f8151090222ec4979589010638dc25c8d2f0a9a371c56f8eb28973187c24088bb125e230c41788b910220b2427b8eb28733187c32e8225104256146698ec71b8e38dc0228cd70582244a007c0150cba003c25c83991042334c6e88e3f058212fc1bc8e5a87330e6425c800f0a120af46e845098106187c0218151090222ec497866b0eb2230c43683671ba20a141bf83731c7e069c71244bf8c3e17342e8865d10423744022828529c221ac3ac882d0ace068c0e594e31a750e661b184b9001e005430f85d10b9e197425f882119a60e646e88e3f1c4a01141608ba10dee04cc14294e107c254ba25fc3630972003c30f815100861204461886d1ba20af414244b9801e187c32e82250c6e0544021812d090222e444284b906c60e5c96f8e251cb6524c70144b980a251fa1fec6370c15003e00783fd0c6e0e74226c05105290ff632e800f19a62084096865d19a62084021861f02a2120446188470ef217342e883fd071a55840b243fd86ce0ed61dd839308090e361c68db3070a383a1c6c37306de36da007c00f058e06061b3824d04961f9c16482bd1a3236d431b80711cee4b7c2f9400f8c3e020c32e800f044a0544a68400f802a003c30f818108f622ec49795051b85060630f80450902230c43694d8801f005432e81510a5220841c6800f0302338c1b1804f043a0ff4642418186c6013c6da8dcb043a36dc0c08365027236ca1c6c5cd0b9e00e40228d111b96072c46f821d0b761cb40be400f8a52187c23580830b9e0e341da8811089a2484007826f04ea12546d9850707322702226c61f010617442e785090a161bdc24a8c2700c60e6468b8db311be) (ReplayFast.packedGroup 6 0x113c31b908b058e2ec2227c1ef16b20a3432e87e50fb61e0417682ff0daa113c1638ba5178e0f841fc875f171e2aa488d819706320f3a227c2ed05fe1b548848319219a0ac45d8428d8daa0a3431b87db089e422c32e87e10fd22de4158945f20e229a418c8ba717ae35845e64ba78e622e841a58bb6889f0b1c5bc428d8daa1f6c5f1865d0fc21aac3f287c30f022ff45fd828d08c62e843d8844b163a2a3c5bc83190562435a146c6d516f21fd422e86d5058e0b241988e2b23263d1452a875b0f4602744938ab3115e096c4b641ef96b207bc31b90a521260b1c2318d13174907be0f787db16b219743f28781051a429484990bd058e118c3af8ba6851b376c17487e10fb61f0c1468ce3058e377c18c910e851b18e432e87e50fb61e043f087c30c061fa4196832f065233f465d8ba914822e9c0f38a8f04ca113c07c831908520b841278b81027a0a341a5802f032601bc4c390d5233a34147a64ddb8cba1f943ed878123c646443af82c71baf2f1c1968ba683df2d640f790a52126118c6898be283df19743f287db0c6e1e043f087c31bae376c0f78ddd1bbf0ac416390d49bbb2dac5bc84630db6469a0f7c6370cba1f943ed87811bae1f843e18603063210ac0f781eb18720b1c1648f4d0096501a6edcba11bb219941998be49bb32dac5be843516d1375e8f191910ebe0b1c5bd4dcd81ce03ac6d2c0f904ca04926b0c7e1151e2c742218be29abb02dc0734bd7979a2f5c5ea4d2b97e62f4c21a8bd89a271b6c85a4b85aa3a059a5accb590daa2e125ebc42f17c52d665ac8bd71a261b6c5d84bd7a14a1f843ed82b1059241ec18c908105d22f5a689cb592169341601c8cf980c2143c67c808a9a0710448434c2d84ca087a5accb590db62e165d88bef064a318a5acc7e10fb618dc3e18b850daa2d6417f8cf717fa2e8415887b1185a43ca5accb850daa340c5d882b116b2436a681c6d517dd2e163f087db0c6e1f0c2ff8b8523a60bf41748cff06520ac4220838f19de2d647cd850921892d6618c8b5899ff33fc6818cef071e1102681c7e1065a32ec0f38ba90852113c1c78b8099ff33f45e4843d172d33f61968ba9087a2e4a5c2c7e10fb618dc3e191d319ee0ac45c28ba1185a43c25c2c7e10fb618dc3e191d319ee0b2415892730c7219743328b8521fe3fdc795838900960a3c1c790cb21ce33ee021853b0de24b8a5c2c7e10fb618dc3e18cf7063230b45ad8b8499ef1f845be8cf716d230e4214838f16ca11145b54c3996fa33dc5b481e7187133de21a8b6a97af32dc5eb872b0f8533be3f0842903ce338c1928c7d08a62cf2671cbc908922e92670c6f102560d22616c6010fc20c645db842b07760e3c0a0835c88831104227844918211106616844118f9337e5f184290896079c58e4cddaaea11fa66dc31912be420266bc8b924b2143a66accd505fe0bf47c84cd59f1e0c048524cbb865a2c3e5d48453161d2f5e2fe8f1700e2552418c8bb7210e42042088bd50cca2f5a65bc5fd1e2e01c4aa48319176e421c8408ba108220ccc5e84c898256060261ccb7d1612112c5b54c2b86622f8a614c92712a61d8a612c0612a3622e2611d42315e1300e7dc830123a52eee3d88bfc976f1f8418c8426970b2e1436a8ba197fa2f5421a8be2970b45bc895841117aa1b5419994ed22dd2d6e30085fd07765524011836096b32d6417f82e922552d668e982ed22251f2613c87c8829f14cc0a7473da8f21cf21abc61106ad2d5630e950c80bf14b402f456f808615ba596c38925212c8e3f7957695ff188caa54af98066557a579c61b2aa52bc630d957295df187ca704aeb84ae51a2428c43910a12b9e312847a8adb095c2b6450b8c5a142a56fc62119fd2b3e01e950889ef010427b4ac98c3e4dfa137c26f2add2b0e30d950495831894a954a9185e65252544c10124792a162cf939a8bbb17142ee4a838ff21b9a498c62d1261233617a88cc891300dc2444a81a95a337220dc43f083529e61338a909467099ca0b4a2584ae4fc24fec46926211e3e234878e92bf09cc4af491d84de247245bc801116d270602592e493630524544496781f64bca1b3c3671bd524c6022847e922708ec12281229207187c4b248f18daa2de246bd45f05720b1c78a44f5975613d45d748cd814a1a2416948578afa134a3e0c049039605fa326c64d0c9e1faa3c4c6ff07261ce21dbc743076d1dee2d893e88de702dc05983208d2307a42c7468b8fca1f8438386b88c2b0b14a2f460b8a6a14ec83345f58c8a0a6a2f9c5d301f6093a2bbc25b036115d613c84730cb61e322b6c59b2719151e48788f08a4f1b0430b450d817e1614269450b808a2d6a284c0b705c512e62e79432876b09b40914399869610a412183c8850f56346ac422d8ff25142110c4d91911069e75895c31c0d0606378834682c31fe412e940928cd03be1c583771b65003e1c9835c80130024077800f1cf9019e02092830509003e00480ef1cd6002403380ef1b76003c00a85cf0ba619740c080071ab2058492f92db1ccd0606004806701de36ec00a800f0082058617d956281df019c00780150fd21f742e685d30cba03bc031818102a200d40d3861b0dba0584a8286d3126632ec66f882d09ea022a0b0c08302c1069e0c080ef0c6a520c033800f2b123ae40a88015049a09047bd811f034e)) (q (ReplayFast.packedGroup 6 0x33e60d083d0841f11441074c7f8322152a4d2ccfd27c1268667c8cf691b7018ca478c7f011515de6f08e9c89cf11843a3943f28d508d63f985a32719054e2d3844b0779052e1a58fe481e70d2c7f2824307a103c6279826106660cb408387db0d561f949ba8125096a3584132848716123e3c48c89151096236c273823501e603c40a582130f020f4c5b881570aed052e4d089a51a06512c2bb81530296022c41388129f734dd40928a9b047609946818ddb161210cc2158b6883db16442c581ed265d08ae06a822a9f2320049d188b6912f097444b4f8f8ffa17827bbc5af0b210ee644983b89e971d0c1f3876681a718140694f1990024f92504c25b02aa110c50481b29e2b05041274f0d8e86062493c4ee789e6513a76fc7b50f6246c276dc1f103d61492768c0370912018c95d4ec3836a49dc3b14eb983420f3a75bc04505093aa63f087db0f893a860228c2a9d3b192cab84c2ba8f624c25d1c03d29b64de414140d381a60f1417382fb05ee2e8c15391190632437a5d1ca3b17460f1406982fb05ee2ec414991d3096649025d1c3c501a61b2417382fb05ee446418c90df054e2ec48e98aeb865a2e8a3eac5c50faa2baa115c7e924aa333412793e103c60a8401741b78fc21f6caa241b3836e08ac0d9420b8462082a52ac7e10fd21f6c3f28ddf26d1083e2d38a2525ae083a51dc97514762de46158a5490a31fcc4284077a68a01dc18e4cb78ff6062465b4e97858e0ab483c45f5a4b217d2749c7fb196d3a2e92491a70daa46925d1cb9b09e62e8a73bce77064a0fec5694e7795520fe45d24e4f9c9e3d2c1588f1c9c9f0b2415790d29c770b141568f0c9baf375c192832918f532de12d93d892eb32dc4ba832d065e2902715cf0d05623c5270fd2e70121377e03c8dde8d3b1a745da4cfd81fa33f2437c6450a1e21bc3344e158e862c8a701c25d0e8606243fc8e02996f32dc4ba8a489c07178448c884b1126255c7014cf9806a33e2701c3b703620ddc3b14dfb8daa47ea6f6cdfb1bd934063258d0101153806821860b20d937ee36d86d920d537b682f86d520b937ae3a1818925f5379e038806f07a137963fc825d0bc1378e1f783eb16d5378643a88cb257d377e1e082a49a27344c36c8dde9a27344c85d4ddf8daa42ca6eec3df07c62daa581c465160622c26edc25b0731358654d83331561340e1fc83fb16d533fe5e7833316cd33f605b831c99ef4e1c2f04cef8bc2056c9c34c398c8a19a25f2c26107312f5e09c835c977749ac4af4b7ba4ea05e25acc24902390ef69ad92cb116d0e6640093ab116d0b86995808a84272f941998b7a83df0b2479540d383de084c06982e105fe0e6484583bd05fe0bb483f831920e60ab45d843bd85fe29421ccc2ed05fe0c043ed85ff0fc21f9431b86330f02463c7de91170a120c6486e82ad077a2e949858dd707c20e645c743bd85fe2d62170c7db03de084c06987e1077a0b845f18bd708c6424431787c3177642525ebd0a30c5e2de48458be3058a0fa41fa8f11179a2acc0e583aa877b1f6c3f087e50c6e18cc3e1878105c22f8c5fe8bfb077a118c3d891b4877b18cc8c783f716f1034e1de862f0c6e428c17f8bef01a60ef2534c0f90239034e31b862f01a50ef63f087db0f8629a41de8bd697431d0c3b340d38db242ca067c0d30006033a1dec2ff18722ff45d087b117c62de430186010fc21fa4222844b06622f3458e8a55151e079c13280f90632093c214907d077a04f41c882af043e3c6406d930924c130e617f82e097af29a43f087db0f8630e45eb4bd180722f4266fc1f10b2530e661c8cdb98c60c945d84cbba6764a3265bc32b064e2e9261cc32d0d3a0ca45d44bd797de294636c909c94772f5c528833314750b861708bd897af0cd419b8b6a97a3022c973896496b31b648e84a698c6618e42ff9273078a0c0417f82ed1f7a47848e19033222e4c2c2848363071e103c8a186f102562d621e2cbd917de0b861998b6c851b43f41578f76842707bc1468bd705c230e4849846304260ba4840831920f60ab45e38ba48427424c85e837d08c61f6c3f087c30fd21f945f38bcb16d61ecc1d583a5058a0ab485c8f1720f629a41a583c517a210fc58c821904264da261cc6332366118c3ed87e10f8630e4174912f063243ec1568b98987346cc23187e50fb61e0491b8be717ca1c4c5ee4bd78c5e18dc85d4b7d8e8654d2220c0f906390b863f087db0f8607bc14686030bfe0b841748b7d19aa420405b8509063241ec5e38cef088210841a88ce3064a1fa45d28975055e3c5c023811b283d2f1e196832917312df617482fd0bfe18cc67f8fdb225e0ca4284930b071e33ba170c7e10fb61f0c0f7828d0c061fa45e390bd16fa2ff45bc8ba117c60cc4222844b14aa2f3458e80f9151e09940f3831905c2093c214907b027a0e44157821f1e2e036ca0f4b7da4da42b414687e117ae0ccc61c8dd916fa10a42228b6507223fa429d8b7097af49b485690bb051a2f5c83d8b6b055e12cc78b4bd7863242042ff86190fc22dac5f38cb700721b243bf8be50e26120445c926b19b642c45eb957d2a8613525ebcb5b1a062f425e3c7e10fb61f0c3199273246e41ac1c48bc717fa2e845e6838f19bd2f1e67b8ba786662f625acc349089f547c445428da3be18cc85241ef96b207bc36a828d05fe) (ReplayFast.packedGroup 6 0x317a671cce3169e33de21a8b3099c7054c2198c5099bf04ec0bd4cdba3a61b548e84c4381f648ea593cb271822310c21b8b3c98f71fe43fd8c768f971f2ca334b038ff62c0a63ac06318e700dc95e4c098db2088213fc037257609fa08ec26501be04725acc23d16b12f8607b819d00f92f7e3949348966f10bc2218445166d2f1e11e8be0978b09ec13b830e9787318c63084f318b12e7e3128bd0964f2e7c593843318112e7e221842f1669213605a80b3049d05860b0884c876702d41d94161842605825cdc88f09692e4e3a08b7296eb08eca0c4a5584860f324dac02702f525b60ab85a90fe62dd244bc23d17bd22561fc88b083b7076c424442da4a21eea0b0c0f10d7e058444b816101e20ca421641618d7e21344b6816104da03e44da86c701e20a4c9db81231bae39dc04d80eb016a33f405b8a5511290086010810127c125b635f80f11bae03c44da86bf02c221345c9832507f2155c1498ce3178601fc4b64b938d7e1b0c36487e10d5631ec63e87ef18da172c13680f918de155c0918e770e2631cc969874128a2256c4a9890128fa519c621850519be31d20b0c9b502c21afc0788c77064a2f12575d4e70ecd26d65e380f0930f09449e9496d83163a4a44bcad3064a2aa244ac89505fe0ba48874895a2120bb48c847fd8dfa04ec1d446c585da41fa175c2eb1f3905860b086bf19b603c20b0c0f102c21afc6eb416181e20ca40b0842d865a2a8a0b0c0f1065217543648aeb02c203c41968329109a041c364842c84630e64118896c8bc30d4c842442d84ba178448c89570ffa2e6c5c489871dce062444b416181e20cb41948aa30ffa03c41968329112a17542e286c90fc21aac3f2825d136a0d3c57585e1122a1b141e983cb04564a4c18c8243173e10b43a08161172651f42828ba913bb1ca438346c584ba175407883290d922bac2f08917129a24644ab832d0fc21f6c5ce86c517521ca43e149b581e20cb419486bf01a64b04206829117020fcc4da80f105fe0bdc84949b5a31e1b548c8496d82ae42a2459c5a516e90c4e2f087410625225635f80f101a621343b49321112a277419289b4912b0ca419689ac909b1afc51d43b7876e2254448891b109a254c2ee81b10a721d8a411c5670fca0684411945308e64c8413c827d07a1208e36186c70fca11dc449932104f20f420aec44302b9076e0ed88228b6b16d43e2420b84a2082c23248b182ae096c22585a912da082e45888b3109621541054cef83121d0c6f04bfd87d6307a452c8a508b12fe6a2383cc97cf4b74076804b02412f86124812497bf09240914b2384ba2c8a5eec1571bc12f6e0278178976f079c1a58428974309e413e83ca96ef4d5c3b24b7584a24e3448c891710964b54105c20b03612dcea3e8787087e258e4b187b896e3241c4a146c58ffa1c4c2d18b690eca1f3c36a87b68a4f1b142934b6f86a610a25b4c7ef0e261d8a5b2c7e924ea05ea0aac3eb02a929ee0c992d882ab096c0aa49b982b61c646f049a7873a1f0a0aac155088629ea4d1c04f02f526863f087db0f8517d62fa8824912f225c4d08ba0912709f423b87050c2d0ece10a80ea84570d3c1e640f181e21afc51d821381f24ee2078c6bf14761f6c078826d04262acc5bc8be304b60fd42b085570bd20a4c5fd8bf517ee01fc3fd818b0e8206d4424884d11f6256c2a594510a0e1c4c5fc85af17f9084e35f8a3b01e209b43b480f90d8e034c6b085610aae0a4c091867f04263dec03f809b0fee340c1d983330cca26e45ef927b1d160944205822b16310ece68187f701a61f843f28b6b13462dc45b9825b03161d0493d81b50db6212442688fb12b6152ca2885050a5e1c2438c85330e0e465481e839116c903c635f80f117dd0e6612e8157270e4d52078c39901e21afc51d876901f21b240698d61066626e45f08bdb17ba4c8412e87fd09e63e3c48c889316d22f3c6ee818927ca33dc4d3807f055e05240ab8bcb07662c64393834104ca047406d80ed07512da612e87db0fca15745ef818b134e2da45e543998d7e2fbc07886c90fc21f6c6b0833304262f845ed8bdd1a06199412e84f31f1e24644ab87650e121c4c3e18be681e31afc51d80f90d92034c5bc8a9b16d62ddc5b789a316e21ffc27980f107322dd467f43998d7e2de43648b6f09e62dac12d87ff01a6268c51d80f90fc21f6c6ee818907324f9467b89a700fe05240ab8b6516121c9c132811d01b603b43e183a906a637625bacb6b04b61f6c3f2855d16e6062c4d38b6516d31c9c200834f0f020f34259823d0249269e6f18cee81e32ddc35f8b7916d61ffc5b88a9b0d922dbc279825b1f1e2464449895704262da436380d30cfe245448289a3147603e43f087e50ace06844d384a1095203c47dc86ff06320f425b4ca9b16d6340c12d840b16ce06243a18e0319ee0edc3b18b6502920d04a7949a78fca0684a2985050e0a14641e88b75176e165c5b485798f1607842bc47cb91f654ca3b4c27b04f211023b2c7690f961d924d1c9a3134e4c8246bc7410ecd185630a88d6a17310d43c387130f7142ce2c982430aa9425613280ea9bb70fe46ed5083857a0a9c7945075a0ea420a843c6790dc1420e85982a721dd41d615e82b120e941e616482af057641e283ec5b327693786a738762841f055410745e18ff21782069c6bf01a5))) (q (q (ReplayFast.packedGroup 6 0x53c492c9442a5d7016431c8296a5b31ec431186a09f2309847c852d78e9a1faa965c2990645096612c808728054ac60609564a55b203435e85e9047e13ba94bc6bf10324a5c18f410182020a9207ec6a901fa1342380c7030e021faa07ec0fd06414a5e07e82e2a51724c494184faa4a31fbc3c393eb24a21ee2941c8e5117949fe37d86f90fd505de0b7817726c91d2e0ab81b1255a152a3a4c74b0e92185a487cb950666313233ac675121d0a3e02a828e921f19ec3c6409189320412047c0910002023a2d6c539251a243c2d652498c52242c3788ad094130fac504522fa8f200bc9b28071064542f685e90ab1c01473e15382b921a543fe2ce8507245942f6917920ea1531674389934c996f08fc12280df185a32dc0bb946ea0fb1f843eb86dea0eb19cc33c878ca0431cb43e34f778fc21f5c3714b3b8cee19c43c64169801201920b1c169000a058a599cb3316753ae615682c721b93aa615682c721dd2cb63118b2c95ff00ec57f4c7b843a492261bc7f718f530d61ca959497d31e447bb422b8ea208aa56fc03715bd2b3e3138ace8bc31e5c2f04bd58f2241f25b2c7571d7113962e584e4943309d4a904a1385e6543a507d2831426283c6324a1387ba0fdc61b4a0f87ca30c24cac0432af125c68108971141e31924b8c3f707f62b323e2d29508f51956471893881e71f140798a13013a1f9432a899512de0f2c93f897102c126564d086550f8a12cc37080f31426027403f87e502c225c493f83a107963a2c4ca8913185a3f9461a8cb0932b03cc3e2809b142619540b08971013a0c2c9c049718caa1f1425986e1095e03cc04d8095013a0c3418a80b70232046c06f8b650746310423b90d7132919563e284b30dc203cc509809d04f2195436189a10e621ca430b89711d1627d2509c4b317a9283e1fa8ae481e71afc07949a789661b82411cbc3064a2eaa2dacbe917da13cc5f740f38f8a027475492b1134e1f843ed87e5095e12cc41187c30e5a102c854928b252e03cc11e8249034216d42d790ff132926a64d48b1093e3318c6268433169526a65ca8433173126563f087db0f861ca4172911706c642f44f89075239e26a44ca49f193e227244cb89d5086649024d6ca131432141c50749a9935a10cc4d452c588662752411c8230ac20582887cbd9221e2c6a4f8c9f513e24c82411c7e10fb6208c39687c2a39f427481691bd239e14c428548238fc21f6c3e2809d0816208c3e150dba1b64c825b2c04916c9243e48788bca57f18b402294faa57b14cc7e452bb84da4c0a917d22f0a6241b2391c629008614ec9b7872297572eac5d848238e621ca441152b18fc21f6c1cf87c2a557238c49c81c4a5171f843ed87e525161f0a625c43318954a2e945840aa52f0e4c94b46958d2a0c4294cd4530acd4a5e2058cf90acd4a468d88ba4a33b1884031919ca5170e4c1e85287954a2e641ef8b8a8417055c105528397662e641f08b8aa50318cc960527f8fc21f6c1cb87c2934f1f843ed89a697572ebc2798baaa4f3256498d88cca34f02c4a6050838c56469a83cd3dd0ae52cd659a8be28f8b1f140904bdf992a324c2798c808f8b1afc3e249dd8cfa1b823e2c1b713ba1f1496f84408f8b1f6c3f089a10e5a05843e280df036e1ca45ef49dd93421cb40b080dd036e4d9c96090a925be27725efd27908ee11d45ef4e2ba0f2420c715427f857609fa810caa517660fe45cc501fa03e40942979020972304b42988b90a4f30c3413d9320a4ef251443d526d8a5e4b8a85ec769217927764ee84b4a4c30aac02293fca4bf0aac9fe519f80724b8a4eec6c90caa09e43f087e508e601dc92993210a9e0d3c4ee4d05856e34128cbd1970a7614c48d55197a33e14cc8cb4f5d8dde1bc479e4f039eba3c04781852f1e153d767ae853b0a623dba7aecf650a663d728d3c2a9234d493e2aa8566a493013c66f523d8dde1c828e8c8cf098946c65cb843316291b0636092cf1885469e030919d806e4aec1424e1f92ca00e470f4c4184fa31028b7c0430a764b8a6eec7051bb944be34482f5014a5004066512b9eae477c85291c5223700e448193dd15bd43ae031806121d52f7e1498b7517bd445e398863a986b30d4571511382ae0944677c3e719dd443e219844717a5442621d8c3ea1ff1fa45b1c13f0a412cd65b18b1d08622cd2878d0630a5e410262ac62d1d410826128820897ab1f6c3f28ba38e5a1e025b1c44708662f52177c2ef17452cce5b1843508962cca5b1cc5508662d8a86dc2d706a6313a86bc2d70619431609d8706a17b1f843ed87c3036e1ca499050bb944a4a649f550b381c20c52547c2d7151d42a618c830ca10b28b4535501d8e26168c9c14439887230fa776ceed1f62043c7a34fb9a50e514a14ec06b05393e762d493ac9f1f1d0497d4a2d945a28bc21f8a5c885b10b49f54b3f886e10e459f4a2d886a112c5164ee78db61b6491b4e77a03a44cc1b9908a8a3b14742b34c41988200ba5efc5930b711ae63f08bdf036e1ae2701c6d927850c4e3fc83129bc754545ed4ddd828a14926ecc173216d29563f087e5069629542144dd78e860f845814d61847617a2681c019297121f6378887c996f05bc10f4c798fc21f948594c3598c62d2c6268c35086632da620c7e9027a3c522dac7e10fb616d259dcb3b188210fc63c4cff8b36) (ReplayFast.packedGroup 6 0x16c6ab805b1cf607742e585c5022613f4475886d1a5a18cc6dc803d25663912696c05b1cf607742e285cb022613f447088c509823994475883b11da204447985ff0b8e172473a8dab1cbe12a468f8959006637dc06088571cda1bbc28b8011019a342e1848e4491e7016c0ee88f31cea39ec3198db91ce21ebc2e585c50db20bec95584fa99bf013c6c648f380b623cc0ee4303860636aa48ec5c509ee155c64948f38c0239c473d84c38b961714369854709f639b447088e7102224446d58d731cbe14e4a448d8c80b7077430c805b098623cc021891d0a6a11ec45c88d311da144248ec6010c323b4c6cf87c111c2238c40888bb1b5611ec746852f29123af2479c6191d2211fc469c8b9117620444718dab0f823b4c7628e950a6a153c27b47c18b96171436984fa8c0b24c423d85351b9117ce1c58ade89ef172464744c380b6077430086190b961714261803f1d2211fc45c88bb102223144718dab04de13ec3698ec51d2a3aac2be854f0a3d130e0ee8619098614bc28888f3117e11ea261c1dd00b613dc2ca85cb0b9217142618dab0be614ec94688bb11c613ec3698ec51d2a153c64744c38bfe18642e585c70b8a232440888e511a622e427d847f0da6000c2618ee08be718042e585c50be613ec3698ec51b4e522474a45f38c0217fc30c85cb0b8e238447188c51176240c23f8003098624742f98e9f29123a0a2f9c5ff29663a242c0c4a91a5913de30086190b9617146b786d309f623844718811117636ac946847b0a5e1f02137c5cb0b8e4c5a02dc1dd0c0217fc02d85810c66181445c88c30be623144368cdf1a72343c260804509ee349c696857d29664d04683826f1a15337e45d88e30b961714931491d9b2a52cc6cd47c19ac6350ca448d5a8c0b18644b28d391a1e011497f45f3917e24442f98d391a6214d46b945f39172204430086190b96172401c8e910be614d429d8ebd1b3e52247658e8c8be718642f945818c3234d42c08ecf0a6a17ce08b8d6a8b03186401c8e911d82180410c93411b4614ec3e042198afa3a9c4b288b9118a130476c405b83ba180430c85c30be6181402d863b0096247429a853b0a5e3b3c6d18ec103964d0466f85810432506a48ec5cb0b8a389c23d47c18b8e17242e28ccf0aae336202dc6050c0218642e585c91d32016c03987c108f622e445f8811118a23b44888491098214446b98e891d063a34a9f891c8f833a64039805b0c6618142e585c90a6a14ec2978d77117220442488dd30f823a226bbc93125fe37246bb8dc5007e072c63d8d469d3317cc48e80490396027a48ec6050c66172c2e2891d1aee4a34713c8bb11c637fe36c84fa9ae7171c2e28e98923b181436c8d728c0b17cc30c8dff008a3a4471389311ae622e446188c510da20447628edd0c0a24746d346058c0a180c2e585c70b86012409d802f0142130c75580bf017a4a3c04f4edd8b96172402d80731db92476197891c9d2314bc9454dff9bfe3b622f9c1070be6016c0398e909dbb124474a4e918b9617242e28e2709fa238440884911ba73a443198dbc8be7041c30085cb0b92171498d853b0a5e374c71384fd11c2238c40888bb25fe00042f984910c6636f46bb94891b89374e08386190b96171476e8dd308fd4c6e08386191ad54a2e24093930a213b867698d6f1d5652cc76245118b8e172437785109dbb01142f98dff8c66373a6b5c5cb0b8a13f4941847a8be7010c01f86050c06170c6b58da30236046476c86e1259249d436c8dff27a20bb45f745ab843a36345968e44832b1bbc30286030b8e172428b8127025a3634027821d005e03940bd8195038e17ca2a3c5c70b921bbc29585ab0a8e14422d5c5c70b8a1ebc29585aa9b2302e401744f78b8e172429786ef09ee120a3e0c0450c0217fc30c8edd1ab60c1c3e085730a1652dc29a853b1d063a34a9f8d908f830d8c1c58d9102761f0276ec5c70b8a39fc24188b9117e231448884c11d0652cc7468e998f5e16aa73fc5350a763a346c88655839631ea27bd3930a2107760ee84f68983172c2e38687098113de32a84f71db9077632a8edd11c220446d58e9903ba128473f46558caa34fc2e585c51dc223244729263822e13f2770c6551a7e077473f85cb0b92498a32ac1dd1cfe19542588edc8cab1954470881103ba39fc6d584a51d3136ae2e585c92969195627b84b31db913de2e285cb1dc1077632a8dab008607742e585c90b8a22e445d881111c613ec36d8edd094e12cc94542c1858213da98bc0a70985498e25192629dc31b6c27d46558caa39fc02b85cb0b8a3b849b386311dba1b4c27d88e11022172425784a11a7e523c74c4de187f23782945cd3f24c73a64765c06309213abe43684889c4f172c2e289311ba74a0c27e46558caa374c31685cb0b8a24c46b988bb11c613f419783351d41381628088e510cd35ce2e585c5251519562e585c70b92171413b8055262e35cc32a8edd0c3e4c6c69f86db09f623844718811118a23b445d847f0006001493184c31d323abc2398073017200bc09d81391d96389c37b85168cab4c5c6b9805525ca172c2e282e50616381477086890db21894351865509f54c5e089803f262d4c6e01c8117262f172c2e284fd11c622ec0eed2ff1dc102b693580ad05aa077440753118dee0d1a981c03301154bce32280611172)) (q (ReplayFast.packedGroup 6 0x132c04885110a3217cc02685c30bd208ec11f826b24de13bc93f84750936128425381550c0a1e44264858f0c2e00ac99746058b8e172463883f915ed05560268637222e08dc3e685c9182e31740aa8adc899717cc28c84cb27ea17cc02686370c5e18d488b85190a2202443e985c7045e08dc3e685c9184e158c4dc8af6899717cc28c8091009a171c2e185c90c0a31c44ec89d70b5e132caae84c90bd21be430b823f0cae13ba302c04d0a32170c30285e9047e49bc277849b24fe4d1c9ca46058be6146404885c70b9216bc43f8ce706662f022d5c5c90ac616aa2f9c5190122171c2e485f314f2326a2f9c0910b0214642b18511012217242d5cc5d1946225456e45818b922d1228dc6fb0dfa1a4228cc5c50b9214620f8c1f10f3a10a2288c5c90a22171428cc0911939144604885c90ac23282261c44b0431127649b951684df08f410f42198b5225ac7ce405782ae3782026c5cb0b8e171402b8511009a13b466341dd89d648ec3f2805b84921552026c057009a0774137805b098613ac91d87e1048a164a02dc26f00ae0864275826f08ee144402d85c50a3614644f585268433127402681dd094e12842548e751a6a18a429a82191d9d146e2e485c5193909be24e851103ba172c2e485c5198209bc66587130aba332227dc1f127a909be288804d00ae12742e285cb17aa2d4c2e48cc10abe17242e285cb19822bb40ab855d199209bc27d449d8a22015c02d851b0b96171c2e28cb9141633645068499093a31e428c85268a3714442e485c519a114462b08557009a07742e385c90ac6144467488d315ee1c4c67593b716ba055c27d83f918e114462ab805703ba172428884cb900e132a288cca119461c4c64744cb8b5e35845f4449d89d649bc2a7849d048a164c09dc7950f32185a02bc5810aae04ec02681dd0b8a132c76780571cea14d46494057827601342658ecf00b607742e28c9326ce14e402b8da2899712b402d84750b02171409d81dd0b5617cc30285cb0b8a321c2e38ca5099627ac2c0813b08ea016c0ee85c30a9e146c2c485191926149c288853509de367c6b3823f01f64bf4a108d308be7172c2e28c870b8e32944f586310a9e146c28c8c930be6144429a804f1b3d18c62e28605992614bc29a8ebc8b57077409d8e710b8a39143d987c7195d16162a781048b0317242e28c9d027601340ee85c90ac2158c62e84f719422b741fc84fb0a7214442568ece8a8f17242e285cb0ac23302288c53b0a7239c227dc7d3045e08dc3e68aea832b03ec277413b827607740ca84fb0b9617242e28cc10ac216bc65a8cc30e26331227dc1dd009a06542be81050987128425484a71a6a39d476080390c523a420cac13b0b8e172464d413b832a04ea260c3e7252630f2183c5c519250c0e00d89b4832b0774048819484df0fe463541958b96171464385af0ab232046468713191504ee2ab85c70b8a3292039c54f0afa215c307851e809b0c1c181804d08e6077413780730b8e17242618d570982399405c87c111c223ac47388ed10da251427d813b1cda1bbc28885170b5614cc09381331b1a2ca4708804f04fa0e540bd8099032a36e227dc54f11dd130636984c089870c1c02681dd04de01cc369861d0b96171427d88e311d224e449984a91a3e2bc42f78d0b0d450c1e250804c8607013425081dd04de01cc73881dd04de01cc2a38e6d0f5e0134369805b0b96171426184fb0e0a23ac47388e30952384443689111272347c69b8d73038a36e429c82e51b1a0154076404d83ba09bc039861d00b60c0c72f804d111e0c1c6de430384de1b4c2e585c51b56232447284fa827739b47328d5701721612026d38f009a3dec447830280e71b4c30e87c1098223844718811117636ac946847b25fe259429a852f006200fc32a863108f614bc4b288db0b0202e423a847b0a6a2594946854f11de18146cf8d3104ee04ec039802e91df171c2e4857d1935236e2978e891cfe348a469c5c70b92333a2f9c52709d613bc05c8103005d0c0e6a18d071ab6351c18185f284df09bc02d888f1ef601346e788db1ade044469c426f83ba18742e385c91cf623bc01f826f1d2211fc7558ec51172234c4088ed31b5615f474a854f193523be73d81dd0c3a24342978e910a2200e44778d39118e36ac2548e94921b35bc30e85c31d8a234c769891d0a76369c027821d18f6068c0e681cb038e06f471e8d39109a0b2c07281071c3d234e30e85950a6a234c23d426f807e243413748f38cba1b92468c6bf0fd519566ad84a91a0d18c66af8ea31d3e349c32a8d948a030e0c5aa405b80b618e430c81dd0c62140447944c18b96171426084fb0e2b238c46845018da6172c2e284af19be343c08b87150a01337e36982bd05f6337c6968281070e346a696c863102236ac2508d2299bf172c2e281171c0a1222479c6390b9617146e786db095e34e408b8e0515be0e1c72c4023804605ea46dc5c9095e128469c8e95006e0b0c46d471591c220446d584a11b790c1e2e585c50da60c1c27d88eb11c623a4436893912664a8435181c50bde1c54333463180b618c476c86e10b8a1b642e48c9f0aae32aa0cacd1f256a391202dc8f300b607742e585c51cf634b40ca88e11bfd16162d5851101ca14cc66f41958bfe231447684c11cca02e4a5992d309a639b42c281949a5b) (q (ReplayFast.packedGroup 6 0x26260898201019d16f62be85bc8fa7183c3e9496b93b60cd44be4951866a318a48ec6f301cd2446021847e81eb03ec07a84d0921b1bc41a4490791ce41c4158909091df201437248eb96da2f641988a5291cf0af48e748db85624342469c6f301d50c0e06c830291a30bf424d41f783ee04a40b348c9882254a416a4329a57e24c41949078912b1bcc91745ed8c5a537a169c03f014a0334418883b24d6230c16985ed08fd21c6021853726f9217607c832287cb0f946004163a6f6058a405c75719f1126624c81948fa70b6c99147d18c6e03b22c1c6970b06134a3e6d2b1272a133a3e0c56925611e7637e857d0a491e668ee853b23811e5617986a724b64c3a106c1d9087e08323a7cfb925251cde1618ed08e0b1c14526833717511c16199833514d51beea56821e8df32c8459b8b3f165d1a4630785248caf0d0c89946558ba21d3a318c80d0dc506de0db90da8c4f11840c4885c8c0b2b84adb8ad88be71d441e783d1069e10322f3c79716dd0d163788411068917162bf851e8b87465c80f45af9316262401745ab8b562ff457245ab87da0fe455c458582664c422c0c7df085115662ac8bf3086a2f4a2acc449086231422a3d427019d149e312861f0c5248da28dcb57019d146630385ff0cfd144640688d089ef066478a84cb8e9a0f321e4c34d079113263f084288987079410f44c190e20a6a24dc03b04020342245c43f187d09ae34486a683f32d0c64c85a7192500f62458eb503f2019436d87e90fba1b9424d826b1a6600f46e585d325ba17f42ff8c8318ae3a3c1108ea489371fa401e8dcb049a27e4245ceb503f2019436d87e90fba1b9412682411ad2048ca61426b807a372c0fc8225006a122c03280831d6a0b2408b808b105e24d45788ed483f307e42598d3283f33ad42608d690226126c739803f03f2230c41d84cb05fa394a0fcc49b1ce613046b4803f007a372c319896508fa18a41358ed72b1250340fc44c19daa3ad401e8dcb093639cc319862509821b6445e893b25ba00f46e582e50616545c6fe44c1893639cc312803d1b96259423d8d3304d64e7a24dceb50fd209343ee8241093612346b48ed502461b8c08986d914e5126e7528ed509463a3c75a87e90fba174c3718c0889131fa412692ca874309cc052880e84d700f46e584c31dae0e84ac481f99b4214c475f403d83f201943108afb007a1b6c75a41f983f212b4739403d807a07e4739848d1d4a09ac0418669125a24d4408886d050612240008d33094a3a3c4a884d91d6907e60fc8d330c5a09ac15d8ea083f318b4022826b03f22bec61541f989563a3c316804504d63ad40fc810709363a9426c847f1d42230c45d82b9054e21b44718e391bd215cc27f80710ca61b2caa492d109ed126e246803c83f3174c01e85cf03f24b6c75241f99d6a12ac747803d008e18b4022826b09b211fc75088b9118620444368af50ae637a40388653013e0ae471c81c92a92126c6d0403d9ad200f413581f91a663ad42608e730c5a132424088c31076044c26544f79dae0dd470e44cb819a536c0538dfd2b863a92260c1f91a6613042588afa898307e46998d69098239cc2528e8f1daa2b3c432892f096201945618eb4898307e46998d69007a09ac316828310d6230426084c989863b5cac48ebf0a6212cc00344c38a7614bc51a8da0898327f476a42efa85225920fccd69007a09ac15d810f05de3a9405380cd091607e2177d5c31bfa0bbc3138ed4891717442e9806100c6122a24dc3731c390c1e8e8893084d70bdc7294237825a14cc119c6ef0a2908be117901b0a5e404a117c53b0a6245da0edc1e904ce16c411141558b3a25ca02dc90711f901360ed81b08057172c026802b0b8e016c2e48557197d015e65b8fa0809b0c1c24d805b0056013402b93b714f207a428d87d70b221ccc2ff92d31465015e183849b00b600ac02687090fa6172c11782370f9a055440385e904d62d0456c8c8118b2015c645415580b600ac02687090fa2172c119822f0f9a17240aa449b80b600ac2ac8546860f016c015804d0e121f442e58233045e1f342e485b10b5e05562ab8563198a2d4465a8ae9098631a2048c0471b21016e01585cb0b8a321a015c05b0b92171464e85850b8a016c026802b0fb21f6c3b985c9193a157c048856680b7016c01585e30bce201c40587d7009a155c2e48ca1191e16ac2c081e90d223f9c111405b80b6055418385570991016e015830702aa171c2e285c919ca0f4c3ed87d90932157c02d8afd1bba13020aac30700561f6c02687090fa6171c11782370f9a17242e2815519ca12642af84ef15fa03ec76181171515055618385c9005620342e3855719ce1b644038759009a1c240aa8737072638f2183c02b060e171c2e485c519ca202c67443078aae00ac02685c70b8a1dcc67641558fb21f4c2e3822f0f9a17246758c7119d20554a9285c90b8e31c41e9860507c24d8c61d41558b8e1724225843516ba491462940918932016e02d84ee8057024401583068123155c27b802b812214642f993b70b02024428885190be60134384849b0fc2132c2f4823b04d6170ca1d858f0dfa4cbc01585270c6a18bc0aa45c38fa6171c11782370f9a17243028bdd15ed132e28c85f30122171c2e485af1935126e2f985190a220244265849b0b5e13262b186048937) (ReplayFast.packedGroup 6 0x8644e3945304a628522c5c9f70d5627922c3c15508ea11dc4e484fb13d113e63a1821916d10776239847508ee136c0ee89e089b727944fb86ab13ca07a430886030e6611dc91282678b62491a105c7110e1632ea0f4c9e503d224144fb86ab03d2164c30886030e66082c26d847704ce48b226dc15508ea11dc2d08999133d099e2c981e90b161844301873304ce1364105815513ee11d423b8b2f139613ec2c3420b8c22180c399802d08e2007c23b84db09f214a4105934c89f300b400f8477245a14dc105906489b700b400f84770a6a14bc29d820b20c5099e239847704ce14d4297921284cf11cc23b84f883d3164c2c586110c061ccc239847508ee136c47981e904ce17a43ed84eb13c2136427cd2150a52485a0f4c9ed09b627ec47981e90b161844301873313ee11cc23a84770b46485c91684d90b0e266c62181dd135a13e44c045878b0e141c50044db8b62136a2c3ca07140627144ff85870abe263226dc58b00561844301873313ee11cc23a847713f616dc4f487ef0e261e14480850713ce514c0ee855b138627844df84610e860f9c26d8c28920300ac4fb847308ea11dc90a8ec909b227844cd81dd0ac627d44f389bf141a2404a33459382aa11d423b859313ee1aac30886030e6611c4239847508ee47bc90289e90a0e27840ee89e6920b055423a847715f627222c5c6110c061ccc4fb847108ea162c35591f68b17055423a84770b261844301873308ee11d4479921f0b1627a42838c268b171844301873308ea23cc23b921f0a5216dc2c545878e86161a479c9f70d571c4c4fd45b182aa11d423b859389f627222c5c47108ea11dc8f8921d0a5e4882129c507244908661f089d48417158c0bd415593ee08643f787870c22180c60b873308be11cc23b858b041616c44f289e90e26171c129945313ce1d0487f8155121222b42f18957141a24ac3b088f313e9094e4f282190b16082c4fb85b113d2270c3a1825313ce156c2ce87ef137e0f9c5b48955129a42e44ea420b8416265a2c5c9f7043227944f684f113a9161e1f38b2289e31e1c1308ae484a7302c02d8154841707cc3088603182e1ccc4fb802d08e2007c23b8253041616fc10c8787087e27a44f28c3b215224140bd855b13cd086660b89fa841708643c389d518124b1460b8a1104a627dc10585631321094e4fd85a913c90866604847308ea11dc12982190e7e1f7c3f285930b1609142ca84f12826305c4fb89fb13ca27844fa87ef0e26172c5428b7284a711d423b87d70bc6162a10ccc09182e27dc23a84770b0e50ec2c985950fc2086496289fb13ca1c4c92882cd275108660ec8c1713ee00b40128029003e27ec4f289810fde10fc38982530432158c2d7458788e611dc12185550b9e30ac2ca85870fd61aac60b89f713f627944f387ef0e2617245c94c2b847617a4604cc1718121e0c6154c3b93ee27b44fd89e504ae4072615cc1713ee27b44f2825713f610fc80e4c278aae279a105c7fb07f2082a60bcc17281e27d260bc9af13a928363fb847308ee2a1449587410e8628344f349af866626ba608c59713c923ce35588f29817141c63f4c0988ea11dc2c995590b152ff6830852f20792fa6239847508ee414c82c84d920952f76079885c97ab187c5648643267515b63fc856c97834e142ee4a6984ca037c53448b7888a0fb445b49bb88e611dc3a0874313752efe1fb8152975310fc9ac49c588e611dc4e2945313fd267e27d89ce845b1fe423984770ec608b43a1899e973b4d6c4ea4b8987f227525abc6f716ad26fe01680250052007c2d749bb9376514c4df4b6f8c5a3ada1e5c74d07952d76200935096af04cc5aac4110692495c98748cf89b226e4467954e893b079c212411592be49ac24e40ab8156045257dc4fb0b7d2bde57d8af696a703cc9d44b51821e029c31282ee968b18944b24b418c5a0a0a542c6b1165e278214ec64b053928763ef87c2933f271ca298a14933711cc23a8a848b4316844cd899e87870f0c1524a178fca0c7a506d453138526763fc85da933728742cd8a1a84b31fdc33282588b43266c2d085a7142d266e4ce8599133526664cc85a90b4e28324ccc9990b46267259bc80926ed16c62d881e8965f1b24239847509d52a1635e84ea83d307a4a1d49638696132a482c785150a1fbc389890512c52b3e5678bae9643494ca1c4afd84c63332515cb19066228aa57dc44b0df12bde37c8b3718152bb6537833118b52bae538833118c12ba69c9851495cb10d480e4a5794ae2ec256ed035214a0e2c8f1442d887e10b256cd28309fd2b4e3808524959f2c440a98bb49527075447349078b4e095c9c848e791ce3a5c48343d987d60f645c44a5982a628a252bc6cb12a20cdc5214a219476058442e4a0b947a282a50fca1f066a0ccc5104a0b9822282c52c4a3d947a295c19a8b80947b0ccc19b8a3c86572db41958b9895172a4c1988c7c94cf0ccc5334a27944e2aa21cfc39f081903560f28265049e048c06a9254950f0ccc1988a7292a329944a88b98944f289c1988ad2943f287c5518337155129e637e8524946b1c943958616946728cc36d8dfa946747e436c920c94170cc45c349f9950e2efc1988c6e93d70cd419b8b9c88a3114462249d9a482336a4ebc2e501cd26e601f847e936b135c354498b85fe4a6a3e2c7c50389)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383a077c5cf0ba203bcac189051b39263673395c31bf125f637786f112fa371a4c2c6f10905260e2e885cf1c4a560c76349818e4217dc97c497dab6a36ca4bdc377249125e67588e070daa0bb408a4977a51a010c58f49739d023b8c4ca8eb092d70a6467a82b71a210ace03281690566240a4b1c04124bd255612582410eea4cf425981d692a317442e78127025a148476649278dd21bbc37893371c3516662cc8d788b5733fc59c43f38b56319456683f31819165e2cb85952b5d16760a480068b3307346da45978b9a173c2cb8ca5195e167464945978b32168c2cb8ca88b3332642cc8c908b37166c5a78599168d166e2cd85a719512416766838b1b8d03be0778dad1af20dd46c040ef81de38a41b98dd492030184031801491ff1bbc3788e6f2b6a384a1afc3cf07a20ffc1af48f7900a1b8a21acac5152a10d454b47478e8e31fa1dec435077923ce2988533238a52b48f1472f808e506a393c72f0e4e185a467c8050d721b8a45bc63325e1225637886230f621a24390894724d622144644513825a14c428948738c5a01142978c2e890718a429a87af103a120a41bc7771df119ae335949101191fe61319343043d040e081802e85c3018c08b82e12a05003617d8c548003000400681648c1b53d42494515825a145203ec60d0ca6194403e802e8fab1e443e145a98b5232ba27dd2d309f519be3f287db0f0119b61c78b5b052903561bc8280818b19bc2f5866c80b7016c062401f803e03523e9c01f14691f2600f943c8f73007c3e94091803e024209dc01f0275130e00f84c28f6f007c91741e5803e07923c6c01f196d19d600f86748f0b007c59d4749803e1d220bbc01f02ed1db600f93d68ec7007c83a4761803e310235cc01f0d711a2e00f868a8e7b007c39e473f803e51720b8c01f02e11cce00f92c88e33007c9904711803e4f42385c01f26451bde00f87c88d8b007c97a46c1803e1e32359c01f24a9064e00f81928337007c0cd402f803e00ba30bc01f0c2d1aae00f86f314f6038a32bc01f01362254091461383163c62308c9850f5e20dc41d894512821c842fb8976879709f413c84010795180e312898e8bd304ac3788a188b8b1894467434586e20d12159c2b325e50d5e30983568b6301145a045af8802258a2d0c7030b890b0631082c08a23173428843c983320f22015c02b1cd1164e00f847326c9162e2308dea8b0f1b040ca456d84a23e72118c7f90461083e128820e89cf172427343f987f23a4a1abc75106ad158e161919c8a9710bc59f415d84aa057203bd39500ed15060c5943489f3201c9fa44db8fe61f5225fc42f07aa195a23bc02b1c9911d601f949688e711cc13c827b0ed24aa44c1897d08ea0cb44bd447584ee09ec186447388ea11cc4d5447588e60cdc4d9827904f64aa2239c27904f64aa43b4847313060cc44ed44738ed20ccc4b5405b80b625ca0d9c6c5214903de04381b2813309f413d8c4e8127007c13480f7012602649e8941481ef007c090937501ee4f420dbc01f036d11c60ab815b1649015e00f805688cf32b464584f3196111763299338876f1bc4abd871e84cf235c25f947484a71db43b987ea845b018c32582af10e5088e2f78aba8433191431082ab0cd507a602195ba83cf08fc122822283bb3d747a186f71edd063e21f8c12831b27e44f58a67148905564a88a8714ad052e50f8a26803f27544d7801e818f18a4240401f803e27d2062c747181501364018ba2803f277400f402d8e9a0f3a012c7f32719007e4fb80251712007c4cb89e5018a0774a248341004a01344fb80c7029600940d182190c2200b4239847725320d720a5c0c503ba1e4c5db89c2818f09743fc874303120eda062c1551391007e0aa89c9005a00940d1801f03e605ec026825d13ee1fe410c847108e611d423b84fb13ca16e40ab85a520c641042b3852f28a633bc4e1404d843227b2014c5c70099009610c815513ee00b4012802908ce11c400f847508ee27244f2897913da161c2d784fb1822157c4f381e90e82079c4c0825f0bba246447f88f70296152c4cb85b901ca06340c791ff1fae00fc06380c5102e203c41a88b923ae11fc24d86290a81079e012801f005a00a42d7855f03d2279c10c89ed0b0e3044116814b12322e720a5c1551392079c0ee89f70e8208644f6858718221fe44f286110c0611dc47f88f712ae302c4e1814b0e7226f438c91db0ec60dec2a0422d804a007c01680290b5e027408389f70abe279c3a081e9043227b42c38c110ff211dc23a8155139213ec2388473132e16e42b6921323fe3dac48c8063131e255c314861f0ec108662ab8218809b055c026421983ba4edc0f48b2f13c2158c4cb89e5005a0094014801f0b5e05ec0ab8be883d3099c4f241dd83ba27b42ab84da83bb11cc23b85d5045a094ca29859303ba13e41ff856683bb08640ee87850b0d07764fb89d5043207a44f285a3133a24644ab8b6907ee1fe42c5876108ba245c4a6891503ba172c3dc87b7124e112430d86b10d661ad49f14593845a26f227cc47308ee514c0aa89f70e7e1d044dd89cd06964d8c2b3425393ee07a44f282190b46267448c895709f2270a116c9f703d2279410c85a3133a247c45a88b713a908662c589f703d2279423b847502aa273c27d8a1b0b2e267448c8957045a1844301873308e6) (ReplayFast.packedGroup 6 0xa5c1b18597007a0734594933d1aea1dfc003429183d20a5c2e685d1052236dc1c58d8906b61dfca0e42a9806e0184154808c86b707a46db838b1b120a5c1b18597007a001c6a9821d285d0a460f48597007a0e1c1c48d790522001c6a4821d06d10a460f4838707120a5c14885cd0ba216643bf856681df1414ac4958501dd07a61b2835d03d25624ada8e2883d30d7414b83650b2e00f40f48e291c36383c2a686371a2e0d6c032816906da042c709436d856e020c14b899106ca1ce46c0435b852e26441b28d81006a0d8c9868183052a384c17280510a62353c100835b1be2570c70b8b511c490d6e25d8e2483d30d7414b899106c61f8c123837503d210ac1ad939f0c664c340c18295132e0b9400c801d00a2127cae08e9b1b5a3b346ba8e071a823a042358063025a08041d0883108e90d6e3f1824703d210ac1ba835d06c60d6c061836d06224baa1b6c225007608041bc8065052e26441b68ecd1c0e350474089df08de04b413980a512024e843c74379852e26441b1854d261a4b347038e8113be0b9425d8ee286b701940f4835d052e0d8c2e9835b0a9a4e9c6ba86190bfe3b8c969897886b71f8c12381e908560d741b1835b25d60de4a56831086f3165c01e8a811ae90d6e0328083052e26441b1836d1d9a35d47038d411d02277c23780510f1e19b477188b91bde49642b582b728861ba41d6835a86db0d8c31b836c83d30dd41ae8297132209041238861043e0de40328225091207a239cc531184a1e3a2b7c61f0add13060858d20891312240b441e990c2570c166829713220d8c0d38d7503d2350498692cd13be0b9477186d512e507a6100829713220d8c480803b014e3b34096846f261a3a044ef861f0f1e22e446181e9101e20ec60c899286f32184166835d052e26441b1939f261a060c4cb82e506f2069c6ba8d411d022d447714379852e0d8c37f883686eb0d7414b899106c639446c48e5d08de04b437f883706ea21846a995c31c96029c14b89911b120d7472e854d1a3a00d403281690106240415b827109810dd61ae8e5d0c6e0d8c3f1824708560db639c95c086bb0a5c4c885d10b9e0db4ac1835d044a0e241ba8d5310c237d4139837890c30d8c335c30b26150de62e785d1052e26441b6958306ba08941c483751aa6394409686ef08de019430e808306f221843358d1d006a240400b80b1091a392a335c5cf0ba20a5c4c8836d2b060d7411283891ca214cc377846f00ca0d8c98693a71c8e17f45ea8c831c910dd62e785d1052e26441b6958306ba08941c48e510a661bbc23780650c3a020c1b183751bea09cc1bc892111724c3472389fd1cb50de63448e5a86eb173c2e8829713220db4ac1835d044a0e241b18375261a391a1bac5cf0ba20a5c4c8836d2b060d7411283892b86392c053803b1ca2019430e83630ade22f449d83751a3a4b341728e5b0daa4a7a1bac5cf0ba20a5c4c8836d2b060d740328901117624bc461882f1172173c2e8829713220db4ac1835d044a0e24728812d08de019430e808306c6203c138836707760b24335436d86ca383c1c48d8086bb0d8c3198297052a006424f805103060b949cf8991261a265c1ae83891ca234747238d531c9211bc09685330c52018c24088b9118620ec1d08df52b86556c725435d86c60a5c0c182e5273e264498689971b12363c6ce86290a5e120445e893b1b5218a43d88ac104d62d7a14bc29106c60a5c7208e2d070e0e244d7429785220d94704824b0fce0db40b48299079e490c4ca829106ca382437f83630fce092c1b6816905320f3c1ae801d24860d6c31b82971b0601943f487e30fba09041238e2d08560c2c71f8d5126e61b7c10086d516950db64aa862f05220d941bc8e0886cb0d8c1b2836f06da0a441b88375135a26be6da8225266a360a1bacdad1baa0dd44d849ad871a1ddc31784b319a6129c99e8d0d1af2364c0d184ad1b52018c6c78d99052a1894028898f022235121c6c597007a17342e782251042001c5538d4886cb0d041b1836506ee0e344d68e5c8beb17d404649ad8b2e00f431b81490b9a090412385cf052a0144ac349ab8b2e042c01e436586820d921bace41116e37521b4c29106c616640be4365852238b46c4836506ea36dc45b822486cb36241488cd31c590a4612083d313560d941b18369273e092c3f389ad03ae0a441e689ae852326ac1b283690c660d8c3f4824d05220a5400e93c52b8126be3ba924a935b26ac977836487ab2a7c1ea8aa293570d941b1836913560e0c1be93351b1126ae1b2836906c64cd44d58dac86d30d94112838306f60da40b48e5c86d30d94112838306d226ae1bd8e5c86d30d94112836906f60d8c14c83d31c1e267e31b87e704960f3c37f835d0e73007414a43818e721bfc70743798eea511a1b2c37907020f4c12587e702d218bc3ba895517f20d921c0c38107a626521c0c3d30fce092c14c83cf06ca0de61bc8dd506fa36da1bcc38106f239721b2c3d3248632146d983651b6d2676ada8e0893370ddc87449999aa2044471a4997932e010c01c8d0c932f363c01a8d20932b26544cb8d8306f236224cbc37f070a38b24cacdb51af20dec6db449f8ba2174c328849e82f301240bc437586ea39741b68e28932322dc4d84905840621c20b1c04302c511f60218167260e11f21bac375070e)) (q (ReplayFast.packedGroup 6 0x3bc2e685d1094e1dd42b381a3257e391c73e8e671cc239ac343830509b2018cae794e283570acc0038d588217165c01e810b011a002415f80ef257e002404683d31b1e25540d6829080130024688808d07a6165c01e824d049609042e981ab035e05240d681d7048e128454095b91b7e352408f8dc11446370a123c75901de36ec24480650eea37544be916e835f06ac3ac80091a2203bc6bc835d04fe01943ba84ad1baa36ec4be852f233d06ae0048d11048e01942538dbf00c606ac6bc933d095a068c6dd8dc30982127c0d741ab811a0f4c0d54247811a0f4c12585cd0ba20904123827f801219740a48007035f12ec6a4408d80120aa40468dbb095a09fc6a48385000d023613f800905523524688808d01de06bc3ac877f0ef2001c6ea897d0a76467a0d7c27f00120aa46a48d11011a06bc23a8065094e36fc0318563098318946e84475835e35e423c848903461302154c27f011a165c01e8475055206bcaa34563a67a068c24f838d1b31127e088898e855300dc07787590efe0aa21c2c149070911d613f8597007a11d40a4954688eb09fc684808d1a1a001c0e6877f267909fe13f8597007a2a0469084bb1a1a11d40048d1101de347424f886b05ee15ca24fc0451182518223ac53b0a623504ac48d2e84ff0024046827f08ea01940418597007a2a0407785cd0ba2127c25d89971042130416185670eb24ff2260cdbb01de165c01e85cd0ba2173c2b385b70eb21de43d087231ba912ee2cb8a7f0079127e0328901011a002407781a3039a265c4108489058652f456f448981de36ec30f8b911b8e5624ada8dd506ea36ca23acdc30b2e00f45408e6b0c5a1dfc0d78d992b1e0e360778b911d665624ada8ebb06ea386213fc48d0b2e00f4540800901de0e346948e671b8209fc88d806484ff0e342468d290012370407784a71d0a018c08b827f05ee392a1c6c597007a2a0400487e90fba17342e885d3071a1b9425a93451c562eaa1c6c597007a2a0400484a7071a34846dd8e6100c603bc08b8bff04fd0e36253800901de0e346888d250c5a011426c847f257e10ae46188bb10da238c2b98329064e13fa1c6c00914fa045c25385d3071a29b46df438d81de0aec95f438b90ca24bca7e436980123444690804506d10e1e004806512d605a21c0c3ad08150de6300867e86cb17442e78a8c86bb371cac28d78852f03bc65e8e810c5a0db2046c2971a3200246da835d1c5e02341ae8e2f02922554720853b01de0aec2f6408d82920194046814c86bb03bc2cb803d095a128454080651c6238d46a881110ac50a5e0048db51a3200dc2e685d11b060d742b381a306ca38bc14b8e410522129c71883790576538a1bcc0ef104e219415d8b6e86db00dca39429181de01940b4829115bd0d962cb803d095a2a040038d50852f165c01e95851c6e1bbc01b80ef0b9a173c29780c710e60a5c46187a11ada20bc2dd8063043a2664044435d9b06561471b803701de1d641ae8775095a390471786ef24d90d7601b80ef0553019404182c327f9091e0eb856683d33504697852f1a4100261c0800900ca091c97789548013091c32e8225136202342cb803d0012042c717400983d2197411281ad00120adc48080350be907a6123865d044a26c40468597098200f2046c2410496075c00480832b1217342e880430c3e023468c8d2f056a14c40f48566811b010c120824b03ae020c2e685d112020adc2b38759264a24cc41688c1011a1e3c0d685311c6d091e1b6835d05520d941128065132203bc1208247073a39540b4821f1ab2391c1c68d2086db0db41aec7e30fba0d72154c7e30fba0aa41aec05107fa0de2154c46906ca089403283871a7634241c58d292b8610ac68a8d4104e60bd434482a90dde0d721c5c04301de1a1c154812d0a6215bc461884702ce080468e42a988d234bc15495892b6a056413a8d41124e349429d8bd4870f0d94112804308d20194480838b1ae211d41c38ead1306029c13a812b2742240a1c5c38b08eb10ac1b6c99106d910ae2e785d307fa123c00d860f09a90e2e1b2822500ca26440778241048e0e1c1c5839d2b1205a46b2821f1ca20e3615b820116150e2e1b2806512020894021846907160544ac5853b04e23ac44a88903014e4e821c5c36500ca020c611878e870f010c0778597007a17342e7812d0a621e3c46188470ae2059a1c2c5972a8e00f21c0c7dd0fc60de63e185972b8a00f21bac62913350db62cb803d0b9e0904123821f0b9a1f743f189e286d303bc69092e31a810d9612687e9064618cc3f487dd0efe1b8c9a8435d8c36020c490949c86b711a42358e6085c30b2417042a98ba2173c68b95831a5d0a5e01b946125ce0aa2148d2b9055107a63ac9425090103be14b82910bb20a440f4829706ca0d8c2cb803d01de34746888d17070a1bfc68681391652342441b800681df0d6c148816900ca0a5c1b480ef19a62082077c29103d203bc14b836506c617342e883851ca21de42b38381034618d4154835d1c8d0da6032829102d20adc48081e901de0a5c1b285cd0ba236cc6e3838d006a1de42b38789034618d40468dbb06bb20bc29888c30f1d0d6e14881e9052e0d943bb862f06b61e246d9435b852218bc14b877706ca0d8c1c08789070a334c6c0429183d20a446ea8e5d070a0d947148dad0272) (ReplayFast.packedGroup 6 0xf845c040018002506a126c0010e5d092e0008252848f0004355424180022dea114c00115a508960008afc803f000400f41c1800207020f4c00109ed075e0008b628377000442641af80021c020d5c00124fd069e00092d682d30004326415980021cca09fc001027d0546000930881df00049b440d5800208a2041c0010ded01ae000876e80cb0004362403d800206ea01bc00124e9005600087ea8013000412740078022001406640018002002401b8006801300040358479001203bc00a803d1a8a56141438d7511be00dc3ac8065044a05a404192611a9100f600080d500d60024077848d007a12ac25d8d971b2613640a892bf085624c20a8c48d0002365c06a806b001235e44e092e105ca36a46bf86250db2045201ec0010b2e00f42e685cf154e208200ac151006e019400a806b01aa03bc02284e2802b000403580150c4a18a46d485f91ba10056246800101aa01ac00480ef0356019441082251b8211ec45c88bf102223144a28159002a05a426c8dd5029a069c38f415980d603540d58001044a11ec45c8811091a3704004885f02b106ae00484ab091a011c00080d500d603bc3f481ab08ba0eb40d78dbf1b8235e41ae847b09b222e444288c50b0a469c6d98db1027202dc3db41af8fd20934970832083570024255800103ae06bc6c981ab1b7d075e0008d7b1b5e06ae97781aa835f1234000800901de192c0d789c125c20b940eb81e9035636b46d48d7f1b1222541b241e9800256249778d9c83af00244e082e525c24e7c246800101de075c1cb92ef1b02365c6bf8b571b11075e970800100d611a40d58da91afe36b42a48d88835f03540358dc108f64a9442f41ab8b2e00f410e87e30fba17342e789e282a30004035800901de092c3f38d4502a235244d888b7273e354497783951aea0f346a7862908ba352c1d783b7034f1d6446f41519ae201ac077850b060a354a0a6c5f70be213140058492800300dc000410b8bee1c82000c10b00d6010c032942d117a24ec00084b72b8612340a882b50556069c29d814c834f01ac30f80d50012069c0d781ab1dc638fc2a68dd0835f00246a48d510a9a35d20d3c009034e37cc2a68db082a3000424684b701aa01ac0218065285a22f449d861f02d205447718d75034e06ae369929c82a301940a8814d00d6010c032942d117e25143af85010dde06aa0a6c06b001205340d595a1034607541ba899d1c6d06ae06a806b00860194a1688bb125e187c04180ef0cce45bc36986f11305053600084b700d6010c032942d117e25144618847117223b430f800900fe03bc0d5400181aa01ac0218065285a22ec497861f010600240008ead0da6199c3ac814d02d23ac43af8e3303aa4cf20d5c12d0dde4a24119923d1722144c12893b10316213a0a6c0650562042a000c06502160024000814d002a0aac0acc4a91b7d0536000814d0fd21f7406a86dd0ba608820a6c0d500d6010c032942d117624bc45c88110106042c07786d30cca374410c801502d21364771849322de002c2fb830680030354035804300ca50b445d88e31186211c45c88110106042c00480ef0db60ac400a836702a2136424984ff0002041c0d18c32821701ac021810b006e50b4032410b806e22ec49780d500d60194041861f293d035603580ef01aa1d640858eb32b125614ada8ebb029a3662085c0d50eb200242598065010612a4743806b01de042c75d85d902d238d415a8aef264a370c4998225118215ba085c0d50eb20024259806b01de14bc377916f25c608940228dc281ab01ac00484b300ca187c2e685d111be3664ab0838c80d701ac257800880d71fa43ee86e31cd639f436c8e6b0ba600242548e6100d60884733406b9cd60024254835b00d63a0447f95c3091a37e473e8d5905ea1a242598065010615ac49b8af2811b192c490406b806e26ac004808d1c5e01940b482b5095239840358d591cfa123473387e90fba174c73586dd09b21b4c5dc408d8bb20022035c9ab011a00dc003803b00d5023605380a5131901aeac489ab1cde04b400484a91cc200dc0b4806b0bb238bc03282b504e20a64237880f103e218c43a82c1053a36ec1d78e13072e267a01bc4b30013002404682b9006e0354690800901de4afa06ac0d5006e02341e98597007a2a0499e8d09095a167456a40d5806e0024046875902161dd40328169070e347431082191a7624d4182886d01a9042e3ac8037011a0f4c07787dd0fce35043c084ad1a42042cac295b51a1a0536493916e821700dc6a08d2f03d21bbc1b44037821602341e98597007a17342e785b7006e12b4ad5814c806f042c0468009057e00dc1e980ef035e2dbc435882d02b206ac0d194e3052d06ae3ee85cd0fce174c99e87810cfa2eac75d415981de023400482bf16de21a44a285ed0c5a173c2e68597007a16dc3d0810b07a61f743f385d3035614ec0ac81a3267a1d643c0867d0e3a2eac37493371d6505660778b6f10d620b4316803706da538c44c958502b2364a0d7c5cf0b9a165c01e85b70f42042c0468009057e00dc07785d11d0223fc315828510d621a441689450e3a1d643af856700ca068c25394e31cc106ae37788728217023408589ab029212ec0d585cf0b9a165c01e85b70f4216e4004808d057e26ac1e9824b0ba2174c3ba85671bb23be430784cd006e))) (q (q (ReplayFast.packedGroup 6 0x7e203bc06705ca01ec07c807700ce0b9409083b509522f9c08290871046300a071c03904fd01ee0d9805101f211cc9828be7261617fc06986f32752142403d935f02361edc35980e280f711cc5ba84b500f6494c39f834b0b0106ce02880f917ce17f42ff80d31bbe1bcc9d48509036608ec5ba81eb0cad06ce07c9095001101de03382e500ee05863198be6829b1cb4073c8030f8501de37082fd05fe03e403b8fd3076a04842548105104501de07c806708e60b94028807726be046c5f385ff01a61bcc3db93a90d661424071c1eb001101de03382e5260a0b9425a865b01c64ea403b855d02c1038e6d282e500ce0144a2b40db854a0794359800880cf038c17282ed0d7e1bcc06d936101ce036c0a6806705f60bfc17340db85da053407182e501b6014c35f86f31b99036e17681b3060a194c33c80e30d7e1bcc365814d00ce0b947bb80db1e22429484b909d022e00e497f88bb11c613fc26b82f9070d077e10d82150011036e17482ed0d7e1b8c40283050ca6038c379814d00ce0b9417f8f17216a045c6e6801901b6077c19282c514d6424c21e9549248a2972174c2ed0d7e1b8c4028f7703660c1432980e30de61b2c0a6806705ca37340748cf10062013c0838b7505d20bdc78890a5212e427431292ff02a222ec84588e32a9213fc2149327070d0bde17b83251672114c63342f98d36135417c8589060d091e17b8325064e091a183c69b264e0be444984288367019c1b481b2860b1b8417642e79e22425c83982e721390bee8568f1720f642d4173c2af022e00e403082e685db25d417d8067214a0c1407182ed20fe02dc0a680f905ca4ee4092826501d62d2c571804f05d2055c64a430580ce294217dc305029a25d407c812504ca0bea182c32d00ce0bfc0a68975052642d46898bc3094e041217dcb4b088e318a174c0671fd20bfc7f04247945e114c535414d934e038c023847305ca053467e824701c6053467e82fa829b053417f80e3008e019c23982e500e225d407c811b0952041417480b7005e42d4857813f05f242c426c83050966344a182cbb9064a31b2174c14d05fe0ba40339080829b269c0718067214a0bb483f80b7008e11cc172814d060a091e07c811b012a2694191802f03d61f84123430580ce0db407142fb808e275a0a6c067029a12cc851414d81c6011c2398067214a0bb483f80b700e200bc18b909d0db20b9430d8975020e046c09f84a9213e041484c846f0c860be484d83670d0e281427f88e1102223140a6892085f302dc34d932709f6135217bcb0f088e112458b42e781162f4441285eb2a35086653a8a6f0e2629da0efca4d08922902071ccd500cf11cc17282f705ce0bec17c8fbf2232019c07180f903be437c19182a701a6086438c42478ec210a210cc0f906461f8405b93e121be041c10c91c500a612c45ba812526ea3d5c21485e704ca1bfc03491e315ba420a10cd0df2872041c31682191eae01845e842198956474c8e48e9d10ea232c42f824683bf038c07c806705f60bdc173911905f23efc05b82e503be471402984b10679077e0ef94651eae18b40838218848f1aa48e641df8c5a0c6407c80b7008e01c408d87b702b204fc81a91d906fe14c415c81df2321038e03382fb05ee0b9c88c82f91f7e0b9407191d3060a437c153862d060e3d5c030811717a1038e23980b7062e0c6407194651eae474c123830586e64712123c1170c5a08665e880630609038e023807101c6091c04f406785f60bdc17291df057a019c86f838d01f20c8c0b08759065e49644968218865f143c74e8f5709524722062c35d065e3412033c38d05f60bdc1739119062e0be47df80b705ca019c06291c500a60cf684a8124818b019c083831723be0af48e993750db611e47ab91df2256240c1b188c31176220c497833d018a0fb43ac840d2321019e18c831723be188415e80b708e6011c03887b70236049c0ac813f206a47641bf91c501d607cc0f286fb15ba23cc033437f8a6217b40ef837f23210e36370838c848f098c123438d85ee0bec8ef91d30db60b9c88c82bd05f23efc1728d5d008e0e347ab432b8656290a1d7c2bd05763d52032c74900c90e3608b8a4881cf014c0734387894e0d9a1c2c5f308150dce0298d5c86db0b9485282ed060e41fa1b4c2e905fe42021b3d09b09b242621b2c61f19b90d76164861f10dd0d6e03086452a010c1e0238d5c860b129c8e442c18376039a15fc7d90fca1b8a15ac7e10e0e1c62159c68112450aaea6d83a110610aa621182e283871a243ca413b827616420dcc38f062906b615d800c82a306b41628e1e80f3013c0dc81c3037601e4072821102a10a760cc8146853308fc9ed426984d203e4004415b82b60fac4008443116501e623981bb009e05c4072407580f201d400442978dde144a0cfc61d033d077e852829706e645141dd81de852f010c24088b9110a077c1d683bb0b0a4512148c42100110a1e02587d083bf052422e91df267218f40ea84af238a010c143829103be474a148c363080e2b720efc1df21490a1e25791c503aa4ce42fe854d274e478c1b1838f228a102c378875922dd0a161bb8c8884ff14ec4859307018d0906013817e80930124120427184e209fc8328535207d09fe294852b208d09c6878906884a7134426786970b1d093e9268b7f183e) (ReplayFast.packedGroup 6 0x4b1a007c6ff001d00a6128802885df00e417740ad84e602b20c5c18b0e9508b6018822c822b189408a42fd85fa26221f6c61f08790f365d0873e877f11cc35c43af806223aa1c8c36307223fbc35d90bd04e219144b1424d84360854126439f98ca319c3898c5a86ab30cc9c0433d80364ba2183c307175d024ea09809285731bfc15c4295a586144a134cde706c1024e4ee809282770ebc78882c92145024e14a813b032e024c15f936303aa09a214ac2bf0dc219cc84389a716ea3ddc09d809308ea14a406e80d705be103423993a50a3a1afca22873d06160a5430b430198ce169c59c42df879a2e8435942958ffa1c1c1cf829c84fb09f414a83ed088e2eca14acb9907e2319213ecb83088e3032049c9dd012502eea9186a081270a5413e847501260074013814101750a86296830124090a5623a827d0a9604ec14a834d0e22037406b86b3067a0afc15083ce852b04ec2a586e108ea09f406e86730cf20a541df83550c2e0b7c18643bf82760cf437084a70e9e159a19ec4750a9609f409d83bb0dc20cf4206834d0e22129c5f0433d82760eec1df847501ae09f406e811b02320cf41b0454b8a9609f409d8475112e048415f86e1079e01c49d282d90ab2026c39f4559a73e0c522a5c47503721032258cba10ed90f6e1f683da88bb4a54350413ba81e277407c813b277225ba09dc6e126c211745ba8475273214a49d286bf0a3a494c4b380fd0ca60c2c3b480df0962421c25685c10276152c2cd8b330a922eba2a5d199211e46bc0d68f488a93422c15d8f448a573d1415790cc897712ec599435386a6109a294c9a702410c1e1838bb48a3b11d416d93a48a37074c9ff929e8a272b341ee8abe8a232ebc5f28b988a1720243c04501a31e0b247a244fb8f1a047225dcce3097513de86682b1231d138e46d91a489ab09546eb8b030e822e321a8c351084913362b0840a898b1f1c3ea85b8831f063c60244518a961142260c25d159912ee61f8b39087e319a17fd34d05fe4804138449f8baa127a258c21313ba102a255c13f0451127e0fc85a30b4a2d3a246cc67159a2ce462d87f3280911d623a832980622db217dc2fb0029048e091801f065112261538f0f055e41c2134cb7504d10ae637e8146854f0a9c15d82b91e3911d6a0786bf0c62269c23a80311b4a12221a7c34f1e4e0a9c789448997e22fb45ec8bf3177e2c6a078c03101e111d640480310cfa03c4372444987ea0f74557444787d20fdc60f443d807e146a218c53b0a6646fa215c17526cd0f7e5b58a9b07be2d9a1adc61d06b5108e7a782b721b11086218844716610d86359802f001205041e8434b88160d841d1430586960c121fcc18b07f1101e5678b98849f493412743e5a38647848a18cfb20650f867ac8f4f1dfe33ec79b43c388e61f4c3e1408f8c360adc322808e876f0f3c1e8838f08190e5e359819308150d6e15b835a871b2b6497f438789b213fc38a91a686ff0bcc7cf43738eae06841e7838f10150a460d082912525093e1278c1f07ee0f921b6c43515310da61728559187e10f4633408fa9fe023a1b3c189295651521aec53b12ed0d3e15d82af20ed0cf604a93c8865f18cc96e432d8fee1d9a195c51d0c2d0ca60dd80ea864f10043938780809b1d34200804c864b200c0d343198d7e11cc404874900290c1e58890bb17290c161ff9362860314dc13842ff84e214ec9a642fb8caa1d4c30b42f980a2357217bc5310a763f62175c13f265d0ba67c18f8d0a5e3e22123c7550ea2185a0f6c697002907962ff85088367344c1948a3281c714ec29c920881a71dc43be8014818b0b241b240bb832609a203bc4730d820532033cad102cd00c603382e5260a00c498592cd03060312018c06705ca02ec9728055138200c407180d312ea19f440c807703660a644b8407785ca00c405d806701c6034c4ba92e500aa2064122823f043e27041ce82ed048e01dc17482af065502ee17280670062038c06989752552206435f82450176079402587b701da4ddc2ff87d728b64a5a0f2c2e500ce038c98280c481a711cc07c832301a61c64076801b00964f849d985e681c7019c172805125ba00c4069832301f20792062c03101c60ba403b81ed0602477c06291c485d33d5c1808eee83db3ef40628fb681c70bfc17e8ef51fb63e6c0628fce80f705343ef804c80ef3e5418090de8063019c172807705d218cc4e080ed25ba01544ba807b0cfa00c43fc8971036500c60f9806705ca18cc07680550062060c1b1935d075a4b7498289c1073a0e3c07182f9060240d48e291e304fe451203dc06705d218cc17292dd05d603b402a801b260a060c9ae89c100ee25d433e82f703660bec03d8397256e1f649b1897080f719f41d382ed06960f1c1a7932705c61a6428889710b82157c0f68ddd00f60b1419542fb80ce0ba431982e525ba01dc4ba82eb063223dc12342f780ce0ba403b897505ca18cc07680550062060c1b1935d075a4b74982839d071e0bb412382f9060240d48e291e305ee451217ccf811f6e3f047d182f7991214ec9a780c685db11cc40287630f850ba603b86e112e9038e17f82fd1dea3f3c7ef8f8b01c63eaa173c65907850a9623988050d721b7a0d9c1b305fe0bf47da41e581a624720b0c53708f901de03382e502c201da0d9cfaf0602464203dcf531e06)) (q (ReplayFast.packedGroup 6 0x10241f9806d8136011c04f807100da0aa429689a714160c7416b866b06b2239c7458b8f174a12fc5cb412389ae2bd206dc01f0136036c0918095023604642398711027e0c3c04d84730e22046408d80d7008e1acc00481eb01be024c03f840d07e63a2c0cccb2705fd048e00f840d0541036e00f812301360a8408c811b012a024c07884a90062011c03f83f3144211cc9d486570de60a8c06d81ed033200240f58e8b0529048e206801f803e026c13881190236025401b812308e61c42091c09b003e09c408c811b012a05640788320803f09c404a8123003e09a215ac13d074509a604d81190236011c2398153016e00bc09e82d306160e8a00fc12304e2025404d833d04e2025404d8047023211cc00f80f111a5048e091840a8367010c9be412384e2026c09180d70232046c04a804708e60e5c388813f027a06cc2a6828b06160ad20d9c09b04e2046c08c8123012a11cc388813f061e026c08d8119012611cc388813d07520c3402380d701be0b6c0d982690fca21720d9c2a303661ca488b861683670d8c03f81b30a960bfa15ac32327520b9c15a412384e2025404d81190236011c2058093024628820cdc19b0952155219ec4730e22035c02383cd069a1f941d1830b27510c3e254945285ff32c46318ae307f2327a091c2790782048a169c3a7050e0e8a138c2710136011c04f8d030003011c108821700010a8604d8047013e01c40378559079d09c604d8047013e01b4038806f0a5a09c415082a9079e0c7418582d707560e8c37f834a84e3026c023809f00e201bc20582a104e20edc1c9863b07090aa640c8a3a8543026c023855884e3026c023833c84970bfc1388539054106ae0a9877301e206ac42e824b26721a642fe85bb05c50a4607880d305520c820f6c2910e9d05e61f783d88283174c0a041538ac611020a0cab907ea303209ec141027a002207ec1ed09a503d61f783e907ae2af204dc4af013501ae349869700d6146204dc30f01364e9c31b804b263a03d41f983d30cde12a42cc81950bfe03f40a940f58ade041c187809b274e18dc30085ff259a12a401880f502a6269c2e68105277a1344354802702f20b4c206855d0bb24cbc2388bfd20b10b4e7d8919505a6442a187c4a902a6269c18743b597062e641f585cc861f041418740f5896612a4082856f0b9e054c04d89a700fe12349d385ff0c6e1aa407a93a9076a19bc23345739c0216942b9448d82a6269c1874467975603d42468605178614742338fa106661fec2cd430f8d520c3c28e45d387de0fa456645d1895204120f6c69303d9173e2548105013610342b0855d0ade269c1e9807f02b516ee3c9873a8b6714e430844f38afa1482246cc15183a13cc60d41538966026c0a989a70b9a14740aa848d0bb24ef40be84711bd9054e4d381550a3a4ef42e685b3095200c404d807f0b9e4e9c30c863702fa054c2ec87a108e237b482f905d209241448308c1d13de27cc34386430e1e4a8a2d9c4a90136269c03f8155188603e41da85b30aba056a2dac031232a469484682bd18a916ce0aa851d0b9a310c9de846717862eac61b8333183a166e5048b4a82b72eac5e183330c0a00c41af85b5183a32ac9de815b16950e1604f807100de11cc20585f30b350c8e1c2832285531a6415445a59c02182c29b92328ab31f942cc44bb83e24ac2224c6a9164204121efc0f127510a5659a85a4845716cc11342218ba6316a0a3c2db0ab1026e110809b134e158425984a90976012c2b78095112e051c28e828b00f611cc02b81050456112416682d705b20c1c1ef8294828f15bc4d38473096608842b0809b00fe147402b807b028d0f7e3a683cc837306e41ef448d97622b8c1fa8c62844325c425d809b09663a2c2b78897134e11cc254851d0b9a318c65880570516041407c822b091a0ed416b8cab13e2376c8c28221230d12ee4d385ce891b11cc08286a9045511263028bc307ea2eaa195c1050d5106e62248bcf07c62ac204dc9a70ba2026a0a9d2bb028d026e4d3832b0a3a11cc1e9807f0ac2026c3f0814d02aa015c0a3c40702a60ccc246409b8a3a11cc0aa8057112e244c04a809b0ac206e43bf83d3278e1cf40a385bb2042054c25d89d88bb3316c5d685d3866632522e8c39b0b9f0c5428e45cd95c62b341998aa48b772f142b0855d0b42015c0a685c0865711cc2b881b906220c54145839b134e102c0aa92bb0096269c0aa80951226225c16d82d9048e00bc1db829d05460caa2d2cbe317f62acc1fc8bf6891b1234630433d8a5a0cf404f87b70fca379a1bcc60906f1167614a92868b371c642ccc33d0a5a1eda2cbccab066631822c8cc7716c22c144588cf286bf2f7c1af435580960d5216ec27b028a529416e802e8b1f269c51d43238e320c8a115c4412752158c11587188b03511439e4573a41e14e490341539696318c6558153196515c64d3851c8adf269c0aa456380e203e455545598546185a2a5cb4b1966112c631452d803a4cfa294cb4d13e219944d4451d80620f121afcc5b1926323c3098ada832f065c1af44c386e22252055c46b015509fe23984c2831709440c541b7808609fa04cc099036d144ea3c87c888eb17fc3dc44478a7625ea21ec03129350fc6239870a867f00c419f433b80620cea19cc03106710d4e3cb835285f30c2c17c425784ae) (q (ReplayFast.packedGroup 6 0x2db20f7c1ef070905ae0b582c905623c7a151c0f105450bae2a982ea878708047e743c18a6a416a1dfc3791df10ef640387c2876f0ccc59c43b593522eac28843a99d52138a1d1c68906fd0e5e7fa90f50a6243921c9cba717dd09be13785548723149c1c8920f0c4648321c8c61b0c3a48421c5c3551e7d0e167ba82af21f50da63cd836886ff188c353929525190db6314881c86d30d4c30b40718c4616ca037c06f00e10d961bf8fce86c31624267435f81664e5a1acd129014a3f3a18fc03f1dc90b8e17182c905623c9a160c0e904360b02129c2530b1904069cb8101063d07260e4800085070e2c14142f7809e05fa0b5cf55055e4372041c16b0105052e0a5808705ed0c9e1e5832686ab0bcc261434b88e611d219ec46b0c19082e234820a864f1d34193432986ee17a2191ceb909ed0c8640183c2818b00e4062431d8d5a1abc49040f787f603da187c18b221d0c362c9871906410b3e9a882ce85ff000430a42fb8396000217bd085145a298c2198a3885eb1c145458bc885d30754000409d813a0002173d3c705ae4fba171cf71055e43e2169cf69055e43ca077c6a501dd0b3e960831e856b0ac41648f2c8553335c3c7423f803e12d209bc411059d026604c93f280d3013c5ed8069026e109209acc35263204d41e8421f848a08fc10f42a7863e0fc418e87e50fc2164c09c90c48547164c190401b803605fc359813907a10a8605382ee831f063c37c8af708a1063e57b818f0df1040e07f8102853b303459c8437187d0906a36840a8037006c120429982220fb214ac50d001109be3ec826e852355f46ee8427084a1c0c76d40238f3240c200cc019004509be3ef87e505f509a61ff8000849f31846258b488237092c351409f813e159408d424785d20bdc95e8fd0831710848848b388237046c3704171853a4f2a0b6c04300723bfa0a9c805077e1b8a08dc09f023605b4507411b813e046c0a993350529054e0a9809f0522054c0498473119e027c0b68eed0cba05c45208a4b031609bc514855b09a905c60498473119e3bb42958a6514ee112c5184153823609a4197411b813e024c08d815302da093c0b88eed148505c604f8299012611cc14e81c7279605c41088a89256d05d612393ba82db0afc9dd4153813e0a640b6817502a50a760e381bd03750a6604f829585322062148c1730ff109e663283db181909a618592a8813f504c1348b37013d09c676f91b70f6646ba134c67d013f027c4b78b650acd027e04f86e0835706aca7e418b9482291c52c8a4c813f09c477682690622024c0c58a4314e2027c049940f05ae09e20c5c52b031509e65328a7714be1ed41de427184d2129c13890d11e8e468415785670a8615da138c271255250e4185848909e909c60498a4325520c2c244426f948228a42258a4c84d309a40498eed0062294a134c32f09120ca212bc03f2a250936344951284974a5423f42239f6e444417a91c483db0da469541e988fe088c1b241b98c4a2aec97f41ab9d5e24d2070c0e101b212c20cdc1bb01c906665a18c5b0866311a0c6c6bf0b01062e8c490cd1e8a460c8c88061022e2e7a0bdc16f010505e6028931c82b7189422e848082a71afc289409f9e9a0abc86a409b8136027c54e414b886a0db456b8433159504fe10e80e8827b4f3c12b411b89120a9c71d41198c3e18948d940f58c664d4204fc17907a9026e07a809b156e0f7455a409b87ea0f8c60040958d3a2ec2038c43918cd01be217844518a101b66288c6708662d3a024c0471f9608147c14047840e0804820402d848609ba00fc4ed268900062598001013611cc04a807100da1c4406b801f0232046c0238037005a027c037806d0126239c1da8048813f1dc41b08402805b026c239806d0e22046408d802d00de0ad2016c09b00da1de4016806f86161102016c09b08e601b43888119023600b2036c0f110b900b609e83a88003026c023852d005a00040bd402d934e007c04d8047013e01bc038813f005a054c0368a0b02f2052a0a9c01f027e11cc04d80470b3219bc36386c30e4d04fe00f855d095e01c409f809b008e027c68187710136011c04f806f08060f442918779134e0934125818c827f007c2c7855d095e026c023809f00e2340c4d3809b027e0c2c1aa413f81361de43ac83a9049a148c1c8818c80e3007c04d804700e2027c2b08119023609e403f81530e2200dc09e84af0aba12a409f81e90ac6041418583a30b3a024c0ad85b4827f026c0238071013e046c08c82790e2204f401b80df00fe1de409f84030ac60c2c1d4413f87a604fc01b8093078212e42dc858704960d7a0a9c09b008e01c404f81190236024c00f803101e2195c3798037027e04f4257815303d206e416981ab0b863a2c5fa41538136011c038809f0236046409e813f006e03c4379877905220a74201935f0751036e283818a803f12bc0f680950136007c06d840907e611cc13487110332012433581528093239c04d80df0232046c0498049027a3a2c5c38ba5162a110c73b4199803e036c20481ed07e6026c134809308e6025438880d701be046408d804700fe158c99c813f05ae1964745819b033109a60f680930062007c1f9809b0232046c06d84092616288407885632672195c37985fd0c0e182409e82e303d63f9439a8e8b06d62f320f6c01f01b6) (ReplayFast.packedGroup 6 0xa207bc43301ed06160518154823f060c036807d030e0c3c04e818505120a2c9a883cf096208f412480d7023d06161d583a5062a04e44d140f7830a060c03682ed13e203dc61f4185830601b461f8187030a297c152818a830b061461f407b830e060c036872d07f201ea0d5cb39035628c40c2c093030906c619889a88357061c0c1806d02a62ce40c5c33713e1061e14e8187166210bc59241878866110c603408584b6093c0c1806d098a200c3e38595169a177448b92d5100a27c43f68199010a09a44d48333187e2ce456681d9066a08249428a64810b060c03687c70b2a2d342ee891725aa245444d891912ae212c042818593e203de19989a8810b2d340c1806d0f8e16540cc818b13a630fc59c8acd03b2055c10480f7135214a44b888a311ae06c4a0287cf18ba061c0c2808525260aaca2c40f781ee26a2051c183281e01b2014cb2b0312016c5a68743034625bc59c8c3f08be27444e9818300da1fdc0d584f918be066488987170e1a261c014884b0b3e1e2c2e381d908be214c484892904124efc35886ad0d5e028c9fc41ab9656016c5a687f70312068c4b78b39049e0e640cc405b967230fc21b8c0d030601b42b0824f029a060c03687910b56060c036879118be2ce461f8437181a11cc33a855d0332013462e805b1655063e109815481cf1d64566897101cd060e0c18cf71671060e225848a82f3084c0e381bd033504fe15b808a822700c415d8c72818b18cc0c18b5d26b901061c1835c801b044c8bf818f23020314844811322fe0af43108031001a458409f8f4322e2558ca818041126a406c43681c906d60a02006c00d02f245c408b84a51e8500360629089022645fc15e800d22ad05e60629089022645fc15e803102f2455c2d8886711020ce40c7c6db22e105e60bc84af1e8505e60629089022645fc0188737081105460319302822712cc7a18113018a422415d80310c5a129c8b89161022e31d209fc621058606aa089c4ad22ad03160629147027e0ffc89a803108c62f2c1bd828f2035031609f80c51f5a044c0bc917e822703147d6813f07fe44d432e914708c60c2c028811328ee41f49a4850b084e063c06c82df04f1044e8c086d507fe44d42318c62818b0314089917081a311fc06888bc818b04fc0628f43273e45fc1ff9135058e03147a1914707fe44d404e846314810316019813f07fe44d48c0810f111e455c31280c522fe4cd40a8901a827f07b41538f43027e3eb41ff9135021e0b1452142cb84ee0a2c14482d906ae051a0f6c107080a45fc165915703da0a2c1ff938f074d10160f682e5020e0a9c7a19181027e3eb41ff9135095a455c31282ef00160b145cf42cba30218941538f43027e3eb41ff913505962f4400582ef0612451a153c3ff05f60e9a09fc3ff226a04fc10980011e860b140188093230245c45ba86d916f2037c18584252522451a0f6c09323020ffc89a91470062118c5f186d922e104fe02883ff027e0a2c18583a7054e0ffc1d3840503da3d0a202c079186507b68a3913508c60b14520811722e104fe1ff83a7228e03a409f82f90f8e12740f643ff880a11148c083ff116e45fc1748f43087300e406243ffa28e101421c8051263a45fc1ff8445a61a455a1ffd18105d20ffc7a14439a0360ba47a191811f5a0c24100888f22ae18944b288c3107610e2202c405111e455a21cc10f019d10161cd901b228e10147d6820123020c241b1862520362ef400880a7014a11f44829167220e08bc8bd84218afa4ac2202d171230210148bf92e1220e1a2401882e91e860e6c80d80350db210d42109156886b189408d4421880a12b48bf440585d23d0c1cd901b006a460430d840522ae45c4170840989424582202d18105d23d0c1cd83ffa03600d4062c6d50c3600c406285ef023503460528879106a24ec98f80d1087e09aa1fdd2290daa48aa15ac03111e10a3615a828c87e31e1c21f890687df2a44208887b1152116218fc47f12ca0c7a1dfc043007e3e32114c0fd004e08a2115c11714e5089631286d30f89075e23984fa832f075c131856682d3268447740e796ee379203ec7d9143901de03b940f01be055203bc0770c660c5203bc31509660fbc016821f281e01dc13190b7044a4d2ca26877f0cfe4d441bc864f00fa065c144840480ef503c07383f10ca201dc33f40e787de503c239931d003a05a411586510cfe1b040734169a81e0efc3b582270f7a1efc239801502d21a543e9422b84560fe640184730cea1f0a115c02d0456503c9db867f06f2193c292924e87e30fbc016822b281e4edc1f88ddd07da19fc327924e87e3503c1f893510ca601da1f8c227005a503c1f883a707f2090433f43f98efe0e9a1f8c7bf0f7a1cb40b4867e87df4bbca079335134205bc02a83ed26a2144a1f6c4730cea05321f5cf63055e439a1f4d49727fe09aa1f1cf411e6e1ec47a143dd8da6046a1edc6ef0022000c2978ae909010f668c3918b231a2c048c143d78afe12aa033c6f10256019a1c2c3851632024c58e833316110f56109800102410f461098001024906c612e8bc1036105060a08b99154a0fac5c142d58d120b5212dc3d118c2096c57043d184c213021e6c623110e2224442893b0bf6251c34f865f0e3908d63898b7704690f2e3da86a686ef0ddc6704385806228ac5844095812a))))) (q (q (q (ReplayFast.packedGroup 6 0x47e185869b0976142208dc16d02361a0434492cf1ffa07c418585088237188c1ee902c821b01641cd82e900624b847fe8689095a409c0b6902d02131b6421a40c187360ba477f8059073a011401886230d0e03041858ffd02120434813902d0db21a8c49b88c5234e13642519028821b0e6c17480591dfe03041858ffd01621a1c01888d51689042681986d505921b845d840c185d201641ce839b008a0e3c80686f104ea00c4343846d1dfe0144311930525ca409c819816d168a10d47f188b90d961e84490866101290296365815480b30ba402c408d88d6023202cc39b014a016481340a587363e040608ffd014a3bfc1ce80450062188c08782ee81830e6c7c08eff00b2409c084839d073601141c7900d0062188c1b1810f01820a8481540c1821e1bc4019848320620b3431184b70d36030408f8857205e046c1774059873a0e6c0228eff00b218e40188f810066043c086848520550436311851b0db240b2084c39b1f023bfc019839d008a0e3c80686f11b0a361c018862306c6120c18f88b91186221441d8349002204bc003813127ee0424086885a82e31c849b6878e82df3d3c1798f2e82073c247a08f79036e3d8a05ec0bd020613420acc12b0de24daa0a3c38902561bc45aa413584360bac0ef411f8f16047a08dc62907b500962d180248227203443f40ff83d60d4205fc0bf06c103f630d81e881d311cc18640d987ce0d9a068c27b028d020e35e880d09d613bc95680ff035e03f42a894e4804b0974012407f84da03ca026c14112e201342ce405380a61ffc3fa8cb280a7318c3f88c66808b011402984a720d9014e8378053208e011425484391e150116827906f00a6411c830807f0966020c8368feb0da6011203fc07f20de418406c8f0b013f1b64115407fa09e4184083809f096601fc090409f80a6027425a407fa0de014c823862509663c2c031807f02263faa03fc4b31e1641bc0299047065e1b6404f4053895a014c2578f0a80a70344836807f1f1a014c01884a1209e1cdc3478fea80ff41b483786d5021e030c03f80d9024229ca06cc6e1095a411c81b80d91f1a41bc31289a71e16043c01886cb063e230c45e883b110624ec06781c508960cea070c6392715036637080d91fd618cc02884ad01da41bc82389a71e161b2c04f40d981b2411c25686e081b341bc4d381ad1e15034608b9060808b01143108031057a0a0a04fc62505ca00e408d868920160c2c0d68fea81370efc06840838ae2020c2579046810700c4259906d0c3e41bc36a809b077e0c2c81b900b0106545a04dc4b320da41bc36a861f0062012c13b847f023622ec45e85ef0d021a24343892f127619a48059057038a0b1c15880c1000240947fc90370326073c3da9069062e0a52041c93724d6499a03cc0632976523a03ac11106b5008603680e908e601b403c8217042205dc0b78395009e00840ac82a2804301d401084c90a2501e6036930a80df45143d7914080db01e40aa401b80da4bbc03c801b00de08743e384030136060c17a406f80da378a00dd30d00da4bbc185801b013e0fcc0708083009e1f7c03e83c7084e378c10e821101b2060ca2094850f9a0f640378c2081c301b400d830b142e038409a409f803601b43a68083809e56cc18182de803701b4206874d089a18042ff92ef061611cc02795b302fa0bdca428303003608741088217093a00dc3e393950636094c3cf80d280db013c036931d02e605c203cc18702f6013c03c81790106027a0bcd30d0c7210aa041c08302f105ee0c3818b0dc218cc226800102f606120c5c30b06be4f2a0c3c1cd116e2cdcadf4185911e027a0c1c271232646343d79190823f0784a1540f7840a21c2079c0f907a1039e90192110a66411206dc6290e4103561e1904481471ec41f74085a462028c3018085173d028e03184a724290216918808521ee00e4312847f1176238c05182c52355028e0d186530c661a94253877f0cfe1b2c91285030baa159c15f8554810b01841578b9e80f7502c999406d84261b840aa405b8a020b1c1628f5480531bbc2eb4015835600a421980a3002a063c5664029802a2b1c1098a5f036230fa00ac01507a6068c0d580291656102c0c4805b086601b412788010732311a036c01503461334014c9a9005206ac219833114be024c19989f08053060c0368187005203cc00a80a3080214a45a680d503460f4c0d5825100f6093c06d8c5d09322f0c07387090109036e1338313090e06545e1407b802a0f4c0d5818300da13e40cc8c5f0aae31743a080da8053028c4f88187002a10045a680d513520f4c0d58a65010e096462e8557049e50140cc401580f62d3406a81ab00521c240cc9113002a2caa06ac7f7014627c200ac07b034625c44d481ab030601b40c3819902ae2d34398870904a211cc07b84330ff60ccca7489f11892201435c8757252606845b2801501aa0d343c8857514f209ba07bc07b034625c40d5818300da061c0cc81570e621c245a68251014627c429487f729d231749498b650af64d44811402980f62d340d582510346061c0c1806d061e11cc03e8185012627c43fb89a912e214a401480f7023e2d941e783c918ba067493d871100fe2d6208fc07b030a024c1878187030601b44d081a313e226a4014811f16a6511416582fe81ef03dc0d540298666) (ReplayFast.packedGroup 6 0x3494688bf128a14ec2938043037245b491f8c948373003421c83e31e7606d6369810a831345cc8ba84391e7905ee096923d04664abc944407389e6009c03940db8a76244445f8945117a24ec018811a81b314ec37880db0f46303c3f78885050a1d0c1ba8189036e09441bb81d901b211a40de8f55037206d420e884902f615aa0dec1b706ea0944442837703b20a14378812b04ea010c23481b9083a1a24490805d026618fc2c5405d80ba02a440741b98e8611840c4812b04ea010c234889f114222744ab823912863d2c583863f0d9a1a0c35b41b183b21eec9e1842d12d20e8402e8238835f14ec23e81270f6601142d686e90ad214920d6c6d30592045c21e894111060ce20d5d14d1e720b2408b881483430eb4929419d914a0dda0ccc88506ed062e1848687014e4be49ff849a830f0b2415a418585e6104405882d48217042c0dc40d98a760362040c8471076057c00b80810195060e8a282011f5505ee31f947c82f30c2408d4177888e019c37880350e423d8c7ad8f6112961a1c49d843c82db080c102816d1f6e3f047df89851f4505ce378938882db00ec01a80431de105461238201086226da04dc625013504ce313895d1e9504c677583091e8104be31186292389028e8f6911d01463f0a091cfc7040246f208dc7b10c46260208ac1e30b121a448534033806617dc1bf40fd840200ec09586f108224bdc0b340e1828e47d206cc62902561bc4a9d40c78662297a060cf591e9e06dc79b405986da031a022c61d00b1000e1cd82e900063c24022906b20be40d41c786e100620b246f6811716f2292407c93bd174a01ec8d840598f6614d40b8404786160792022c39b000601142569044808b0e6c001839d008a18a4253877f05d218cc32e838f04ee011c02c86cb012619cc7849019206a413482f8f8b12ca018c97088b911760da4804888511c6045c2088345131e08b42818a8314c101663bf86331f164b84167404785d2011431480c3063e230c417877f1e12413482f811102a2011c9a882af1fed011e3bf800781260bb410c4003873a0e6c0228623006201643d88007000600fc023824b0389011e023839b1bd9011e36c86cb073a0e6c022800706c601643d880e1000600fc06080310c4618cc7f1847f0d1222e445f8811128a1c743ac867f26a219448018ff12092048c35440338c461c849b689fc800703041cd800306c60e74022803100b20e3c7bf800702363df43d886230d5200cc0e2893f118225942e88ee480670e6c00186d91f0d001e003839b0006223c7c14007911e038406084b700060e741cd804500b21ec40188623071e0d8c1e9900f01fa410c81e86d3038a24dc49f8941127a221441c89450e3a011c2ca812f207212a4780803302222be408a835b000e07fc06c8180825f188c36981c5127a251438e875b0eba1c8449c892f126e23b444282751b1a362c235864315864a8c3418685125622b447c853f026621f42c293bf0a2e0ac42734047844e1f1c0238b4e81fb0e6c1748f01094e1974070839d008a01643d88031071e0d8c81c8063201e188c81e80fd0e3a044401986d9038a24dc49f8941110a20b441c88e9022a022c0038503055e2a0c0c04115822200cc417883b0112002c95340fd81fa252a070c39d073601141c786f101c2223c80740e18bee00c41ce839b008a188c02c87b1071e000c3788f7f0d4e24fc01f94d481830e6c001839d008a01643d880310c4603040708f8520a226e445e80fd92761b640e240e181820e6c1ce804500b21ec400180310c462b0449f88c105d20c7a060c39b073a011402c87b10006223c01886231f0640ec81e925d2a56136449f9039107252c42548f008007000c31c8f7a800703041ce839b008a01643d88031071e0d8c00192e101c240448078ffb15822eec49b40e18f62188c08d90011ffe2b0449f88c105d2259477e40058daa4b62001c0e10b2a03041ce839b008a01643d880310c460e3c1b18005022a000c135811b126e49ac4af9010800735f47fd900100063ffa002c051071e0c2c96f83b317e617fc7f28508800711a437882750f62188c3438ac1079a4a8c49b893d0c7e190446289450e421c74297875d0cc6197c07e8003000a49c4263890d08c210545b8857882371ec4311868904d624dc086d26b110a043208ad01720aa401c20881c2821b1bc446440e1873a03041cd805900620e3c44787c7008a1ec45f9830b176a03841998c6681c303848078ffb022a4042070c0450f621f1c659809314ee071449e8945176a188c1b186f10e3a1d64198839e818301441ce839b008a01643d8838f0172223c08f80c10f8e038408686d91966024c07281e7272d04361e0903c8183030405c857d0f9903ee96d80b900a203942dc80fb04da0f42060c38f023e02e42c184270182223c1ce839b008a01643d8803106c6043434483550822046c82c86d918a24d24626411b808a188c5fe887d0db25284443410d911e01143d88fff200640142978c9917d608949a4814d05160b3c8034105a0ce0b2478240e18f623262060c39d0736011402c87b100620e3c08f8ffb111e403c05c80450c4609ac49f88c1018208bc29a90150afa01cc08292da8183223c80780450c4611ea02cc031073a0e6c022838f00b20ba4060902b021a40cc08d80e1204d02ee31180bb0e41)) (q (ReplayFast.packedGroup 6 0x470a02fc0f9026900ee00682e900060e7401d8f791eae017c799841106ee222c460928d111e3d8a02fc2e900763d5c001838f073a0e6c02f888f0205017e0f9820101523bd201dc88f073a0ba401d8f590c4600343788d1b00060e3c1cd836307a63d3c06083e1251a0dd406d88b9118622fc45d82510f4e22144238945050a036432e8f0c80770034174800306c600ec02f86f10c461ec406d806f111e3bc4100830900520fbc29c8f2f1ebe10840c58f5a80df0d8c001805f001a1bc43d880db00760ba403781f3040a223c05b8f5e81b7010c29d8058816f02a4797816f028e3d6c2be80fa80df017c3d8803b001a0ba40018363036e223c03780711e5e05bc04dc411033901c6028838f06160be400b80a9076610a410d924501f21f841eb406f8f62188c00682e900060e3c1b18f5f0a720d5479792e1023e05da02fc03b0006003409582e9071e0e741cd836300be01c444780511eca010c312806f03e608147b9809b01523cd434489111fc622e445e87a124d624ec5098f670afa06242de40a980a20c2ca2b409b85ca0bcc07580b71e6901be7b2862502560d8c0d985371ee6244445c888506921ba40188911118622ac1b1806f08b207c43d0851f0aae16da037c36312222f4c59888c303ae22ac5ca8a5f0662115202fcef704020c244478f6501363cd43128871177a3dcc05384211ecd00ee001800d02560ba41c7839d07360d8c0ee806f00be3dbc0548ef7007608040b38843117e27f44478f6481530ba41ce8d3d1a7e000c006812b06c60f4c0388349111a230c47a948701523cd496f863915ce3d92054c12b0692221c43c888b108a0bcc344926905aa05940b381f7015209442a04071801a0ba41ce840f0822005c79a405f87360e74174806f001a000c1b186230f6200a402f406f911e3c0a02fc7b10c460e74174838f03ba0034001836306aa1c844a3894f110a23041bb928d081e017c4478ef080bf0ba400b888f1e5d011e2f78666805300ec1008066802f011c96f400d85d2000c1c7839d06c601bc00b80291e6e0f8c256800d1e72010c29d80db00b20cbc2fb82e51fc500a603784ad025200a402f838f22920e740068017226e01bc319800306c601c497091030d1200c408592d90db24532085c93724b2042c863877f26a101c601887b1006a188c7d2820115fe043c1f4818b229e01c4881914b08424542094c029071e0e740069137002e024c03782ed0f62453408b8a768217018c32582af053500a6001838f073a003400b806f06c60f4c014810b094e382c706853b006a188c24088b91022197489c80630922523435a85f10c9245bca9b80588217000c1c7839d001a14ec01a80170c46120445c88ed00520a5c45e893b117e2514408806f06c61ec439180590eb217dc2f8805f291a456c0bc8fa7065e0b940ad8ac107961b2c8ac915d0a3252ca02fc4a700dd00a603784a70b92150c1c7839d001a000c29d8035002e188c24088bf128a01bc1b183d300be00a43d88b2d040a0804391874102160d8c1c7839d001a000c29d80590dd2005c3118481117a24ec037916b1f5245a419794e505ca2b048b1410b8f6201643768623090222f449d88bf128a1974085811b0dae1b3c1729535065e3532014c05f0b920e3c1ce800d000614ec01a80170c46120445f894511722044037865d06c60f4c705913900c604a489f923d005215143d387a32a6a191c89e84df092504a61c7839d001a000c29d8035002e188c24088c3107611e41748363025205b47d19141227a17144ac913b08424402094c06f071e000c01a812d002d017e2a18003006a005c037865d071e0e74006836307a6017c1c7839d001a000c29d80170c460d8c0b181a30366049c01a84811186211c944806f0efe04a2096c32f25c20b948808689021244f2094d13f16864cbc29085670ef60de202fc6230a7606cc09481630902230c423928911561ec439180590e82519c2fb86ed11fa23ec44e8953065a1d9c0ad87fb05e6107c22b401780de19741c7839d001a0ba4001839b06c60f4c8a28f411c42388c01a84ad094e1dfc8aa915f0c5214ec24080631172204402f84950a86005c02881830295017e29d85f10c92191c8b780590fde1e94a9a4017871e0f4c1b18003073a0034037865d228a0ba47a08035095a4554253915f00c64b94172805f22f214ec3148481118622e4408926b08d21dfc319839b029607cc0c192e1220a09cc0bd8017024e04b48ba84f3026105ee05080b101ca459404994dd0cfd052e29d80350c5212044618847228a4a240d9816322ea049c0d18521265e159c0f884f906f2076c049814b1625017e29d86290902230c45588b910221ecc102805f0e4601640b1845b0be21bac3fd87cb092904c64af916481b714ec3d8813100663baa037c39d071e000c174817b0f8e0d8c00681ab00de223c0069151226e14e43d98c9880df188c03780db228501be29d80430c46120445f8945035e44f403781b4835f188c06d41aba2fa45147a091790c3a00d4102805f22ea223c0d7915482f70e3c0bd81ab111e45520d5c17b071e0e7400682e9111e454c0d591368313014496d80b9278203920bdc38f073a0034001853b0a4e010c23c82e906c612d494688b9118622fc4768847128a05ec0c4854f00e6007c0dc917d1e820aa486541b98dc2) (ReplayFast.packedGroup 6 0x7cc03b81b30a6e14c491392250afa52cc26785b7010601aa023c03b022e0e74023922880b32d1443b8184808f00ec1ce888f022e10e48fe4023947e024c5cb4007800e0e7402391e10046471c8f184390075011e018839d000e478c01191c70c4a000c01d8035001a04ac1b183d3094e472c0318047117222ec45e8811110a238c49d91d502121b6408b8503038a2f442f785f70d061a143f982af291a139c1a34047a5fe471a011c39d000e478c25080230c3612b48f04023873a001c8e5803b073a001c0018035095a478417091d4800f0d8c001800d0076223c011805900ba470c25383630006003401d8007111e008c02c91b900be011c01a812b0656018c23580c3044644441d0883115f246f202fc3630006003401d8007111e008c02c8047006a04ac13a91bb08da029c04088d92a9e017c8dc84d92379017e44783630006003401d802300b201bc02ec04706c6000c006803b000e223c097802300b21bc401a839d237a1b4c03a90d905c2021c8dc91c101b214cc93c91bf2222153c210801e808f223c1b18003001a00ec003812f004601643788035025609d402e805f02ae1c844a3894f110a20e414283ad008e470c25391b9237a11ac0318959101e444405384492375011e02e888f025e003437883630006017c0ab8721129624ec4a4892f129e23a441c803b000e008c02c81a5040607d48de86d3015a1a7c3ae804680bf0174447836300060ba4006803b000e04bc0118059040647040618035073a0e6c0ac815100be470c09791bd02221b4c8978075222212d486c84210a9e08fa02fc39b073a000c4478007018604bc1b1803b006a0174006815902a2008c02c8203238204ac13a84a7237211ac03191bd0222022489788252222203c21080a72375017644783630006003401d8007004601640618123000e00ec088836300060034447802300b2017c8e1805d0f42080c8e081f3006a04ac13a85c1094e17548dc846b00c602244128829101e0e8447280a7222213f44da91ba80bf01743d0888f06c6000c006803b000e04bc0118059040647040f980350b8217548de81110da6023c28190d911c20b8444291b903420a1202ec0230f4e223c1b18003001a00ec0038059040607d406181a500ba20c4470805f2386048c056ce4302221b4c4ac850309fe444491c84d709ba1aa48dd405f8006055c447812f06c6003402e8947181e238401d8007004601640d287a30f4e1e8410191c103ea07ec0f984a7237246f40888e431c8a17042ea855709fa323c27084df1f1d01764478363000600340978157071e0e741cd805d181e2524497805f07ca1dfc64b405f800600344428285075a204401187a30f4e0d8c01d888f025e0164378827507a6017c86c9253237211aca47864312421a0c273405f856e067a02ec003001a221414283ad24b2223c1b1803b000e04bc01180590f461e9c0fa81fb1c8a1bc401a812b04ea01748e1805f2372494c28790d880bf2044235954d0c862c1c49086830b150176001800d110a0a143a1888f06c600ec097802300b21e8c3d38e431c8a1bc413a83d30cba129c373953523721a0c04640598a760302011c88f000e00ec006800306c647144b091c50a7611a472b8e59025e1bc401a812b251a0d740d988b9035206948b78059110a1fbc0d88376800f00ec00180070046017425691de80bb00d430e84a123a60b848e44023800e3efc72b8e59001a1bc4001803b006a04ac13a8363238a04bc234853b0046477c0b8878f036e0dd48b787ef117207cc0d481a50eb6221405483770dea44640ec805d25f61a3431f820a8047001c8e28fbf1cb200ec006800306c6197497091190a7611a43788035025609d40db8375251a45bc02c81a911721fbc442805d050a0ddc0ec8132800f03ac011800700be223c006800306ea46f202fc47700760034001836302ae12b402f91bc800f1b6401d811706c6000c006803b004603ac23b80ad02ae017c25680eb0c66001a056c3630006003401d802303e603ac1ce808701f60f4c253888f03e6188c3788035025609d41ba8e431f6e02dc8dc8051065e1a242358063070e0b9404491bb104a20ac41480b9110a02b449088431276039414283770e8a191c0b286a10126084c079841709b61e842f2859081f700d47dd80a9065e44541728689021212b48e040878c4600d42ca85390f5e1f1c0ac8bb51966021c0498a7681d7223c01181f3000603ec29d80ea81f7008c0f9800d0076000c1b180c101d7470c8de80b70d1206b401d40c188ee017a05bcfb70152444202fc6230de200d402c928d22de1e9c3d188b9037a22ea011c0c100461a2402f8623001a1bc4001803b006a04ac13a82e906c62e6c075814f00ce14e444791c3016e4702075c00305d2003401d803500461a240608b9b00be188c378812b04ea1ebc25091c3237a470436980d90a6602de8df854f00e646ec00f80b721b10366001803b006a003409582e906c64e240b383ad107e494c49790d9084630e2060c4ad0c66017c003c03b073a1dfc25391bd022e1b648dc822d21b2001c9a840b788da02c4980405f801a06dc0014023801a000c0db8003007600d4006812b06c6008c0b3883d110a0ddc207888f1f6e005c888402380060e741cd85390a66223c0118fb7222246fc96f82f90152180402f406f894e))) (q (q (ReplayFast.packedGroup 6 0x222c444801f01c6039c01380450172017c42b91ed0d02190c23585fa808b000c01d8035001a04ac13a91f508da207c030806321ce01248f6402787360e7407380230006038c006802906ee222c465803b00260284022806f042a009c8f686432a9a0ca434084bd296647d2013c38f00be153c8fa85a1016210a4013406f81520a441648b0c808b01440f9815701520394148821305922a8200fc00300460034002802906ee22144a388871102222c422920d073a0e4402886f1000e00ec01a812b06c6007c0b38721014207cc22580e5020e0b24519833e8053001c006840f0822009e00b9128803f1bc401a812b107a251c0b387a90e4207cc1bb84530152221c8948879026d001600680230de2001c001803b006a04ac13a839d06c6223c1c88005004e0804014920d003e03f40b39129107a204402291ed08d6018c321954d170a248426b84bd0d5247d2022c003000e080401d803506c600340958167107e209c0118173075a494c8fd90e70222018409f401f800a0d8c001800d0076001c011888f073a0e440148027040200d409582750736038c073804500de47b402f854f23ea11b48fd801f0222439c06580612b3501be1b18391004e00a407180e7008a14cc9068e7b1cf2080401a812b04ea11ac0318079103e204c40d888b118e210c14283772a9a057c8fd87470322104c27081a92b2d01161ac80a7084247d2014c027040204ac29d81b2804f1bc401a812b1fb63f3c29d80450366120406d81fd11721eac9e18198800b001c01187b1073a223c1c8800d00060e6c1b18005004e0804184802907de062c22390ab0ae6449c21091f2804f1ec437880db1f99001600380230f620e744478391001a1bc401d800306c6001401380db1f3e0d942088689021a067449b92d90da6048a013c7b1006a04ac100830915fe00a41f784470a72448c89280270316447a013c6f104ea15f402f80a300de150c279851f004e183c269406f8c8611ac03c948f0142231c15984d280bf153c0394005800a001c0018201061200ec17486d5021e0b24370805d162a075c5bc4047926e4b62002c00700460e744478391001a1bc4001803b04ea0e6c1b183d3008e14e429d82471f9610847e2846d0d0e017c492893b0062001202fc6430c8a3f0c7cb80498a9e007a023c7b10de200d4095827500ce05643908171009206944a3894b1aae3554442893b050a0ddc20a843b008e3f242108fc508da1a1c96c89210da20c7432086452aad011e47686f104ea11bc11994870ad24ac47e2868725b22484368831d0c8a139a011c007000600ec006812b04ea0e741b180470046017c44792371fbe0804908839100e206cc4828531246a48c4210913124560bc414c405f80be000c003839d008e008c7ef820100de44c41788311070901be01d839d008e129c90c8063095a000c00380231fbe080401a800d025609d403782e5021e0cac90884691fbe488c053959b019d01be023839d00be000c00380231fbe0804018838480bf000c003839d008e008c7ef803b006a00340958275071e223c908846900be01bc253921900c601d40409223014e205c41a88d0810312ec99340759fbe44c424e841105e22f4a037c05f008e0e74011839b044e223c9088003000e3f7c100803b001a04ac13a838f06c648dc1c881b30a6248c4037807108420454898849d185a10441788a4e80e348442348fdf006a488c05380811186240a037c39d008e00ec011810f1fbd017e023839d0046223c9088003000e3f7c100803b05ca017c91b82992455017e1728047073a008c1cd8227111e48442348003000e3f7c100803b006a0034095827506c6129c90c806324560444155847d019e44c429888312462203c21080a72445008e028800705d20e3c01181f30152017c212823b04860914092819a80bf07cc00a4023873a011c4479211000e000c006812b06c611f402f801700461044898405f808e0e7402f888f2422000c298923100e20a42011cb31073a011c91580510076008c08b92e501be297a02fc39d008e001c001800d02560d8c91a820502c2223c908405781261464940819509a1008e1ce8047245600ec08b92371dce0b24011404785d20e3c02b86330efe011c04982130cfe4d445e38240808f011c521839d05d20034001812b007600d402380570efe017c0a982af0d9612b4319865d000e0e3c1b1827707a625fc53a8a7714de1d943da895b12a6246c46e88f9112201bc03a920b0a7a141434586e30bc629949ad8aea80eb00c413a92ff02120e3445c85ef0bee1a1c3418b0710222214274948d28d60d1a037c0570cba0f4c3bf804714ea1d944ad891b000e0e741748003007600d402f815314ee1ed43d684ad14de3ddc15f86cb006247f487992270bb610d42988a710d0e02142f285e30226486c05f80ee80bf18cc9a88a43013e0b4a02ec6e114910166049818680af0164018805705f20c2c04983c480af011c01d839d0dc2015c539809f07f5015e00382e9071e09dc5ba842507be015c00a4059808e001c01d8003073a223c1c880591fba10e47e84059840200c40678833107624bc461894112ca483c21e85ef15e1011e01d839d022e043c7ea810705f200ec08b839d225a011c253805125ca041c447803b022e001c001800d02560e741b191fd25da016490d80b901ca) (ReplayFast.packedGroup 6 0xc72740059c56007c0b58023004e3ca47798f07055a4bbc72781ef051a000c939866b000a0e2c798402782d638ac16382b11c9e3ba477d8003051e01b433581ef0126084c06f86d500d22c9a011c01f006238ac0118f291de60ab40288e4f03de0ff4001828d0cd61ec41d18f308047007c0188e2b058e187c1588ac91c9e3ba445e8003127619ac0f780c91e35007e0188e2b058a4c5416482af0072393c00190fb0cd6430c344810921dd006e3d892f9038a17dc332871a802f1bf42474013839a5212006c04f0042084c07c817f02fa085c01b40098c4a53bc4af4007967a0cc451b40058036084c06f8c348007004c00480050006005c01440038076018c0098009000a000c01a82e9095a47ec08b877f000e439c1f58d00800f001c3d080050c66008c9a880930431001e00b8027002600240158031000a008c003800d00060e6c06a801f25c20cbc89480d7028e47d4035939509a1009e0098009005600143198023000e000c01d800d05d20d8c01392e11f9e043c09082f507da00b49a883eb145100b603b8a3a8057004c00480050046001c01d800d00060e741cd83630126007c01392e11f9e043c176867d043100a625391ec804f44a4208819d05ca0bc41978364803f07cc06a805125c20cbc072912905ca02e407040138046001c001803b006a00341b1853b0c5254f2004c00d00461bc4003800306c61ec400b80db001a001c0018023003e251c442837708260a14230894f108a20441b180050c6600243658013007600d40958275004e129c3bf867f26a218f401486d91f8e048c87591e721c2062c0af849308d60ec40d48b0709c900a697086d92241009e00f894706c6000c00680070046001431980090d96004c01d8623006a01143788275063a11bc2538026803f0d8c001800d000e008c002863300121b2c009803b0c461ec401a80450cba1bc4095827507a62cb4390871d0a761d643fb888f0cfe14649a8863d0ca2009c0158029003e1a0c36786b121d60cf48f340298c4610543428328803f009c31186f104ea00a40c088890bf61a1c00f806304ea00a40c0888b1196207c249948d0142135c3a084d11cc654d2014c46116f9009e235846d003f009c88e40138f62188c37882f308221a241bb810d110e251c43c871d05aa1d64009867f0c7a0ca2004c023000e00341b1800905e61a24086804680130d8c001800d0046001c3d886f1002e036c0044017895a0012004c3630006003401d80230c46001c3d88035008a001432e86f102560f4c00b84a7001208041848aff0316067422f8415004e018c00f81a302be20f4420884510222214453893b129e0a1422d86a10e3a1fec2f786830e8654d42e485cb092d009e8f591e5084247a200fc00300460034002877f003e22141c08284803f008c00387b1126e0712004c00506c60e6c1ce8003001a001c011803b0c461ec497084a7006a011409583d31f96355c6aa8fc3003e018c0f98067048e00247e28687004e057c0d481a5005224dc01886a0805311ac378812b04ea221440780ab1242023414280af10b219241dc40278c461bc413a883d10822214046893b050a3e5c35083ad05ca4d7200fc007071e0e7400f80270b7d007e00f85b9004f07c400a401f877a1e4c00a401786c6000c006803b006a001c0118045073a449400b8f9f15fe062c891911f0afa00242dc85bf0bc6268403e8228801315f4002877f073a0e6c016821f022a0704004840b0bca065c2db837300ee0bb4062401786c6000c006803b006a001c0118045224a1ec400286f1025609d41ce832f05ca005c253877f003e01dc06f9121022e086200fd11d00c611ac3d88633006a448408b801f01160224157815721824d4404982ed1471007e19782e500a22094414880f1276028496c80e500ae499200bc6230e4202ec4a3868124ca23b40244005801a008c3788007000600ec01a8363000a007c31187b1111e011401380db0052005c033872103e6251c054888511da44941bb843b0daa02ec340926500934b3c05c88570ad208dc89140298f62188c37882f308221a241bb810d110e24dc4a388790d421c7416a865f00260ca200bc003002e055c0f9803b0046001c00f87b1004e0014028839d0daa0b2401480e5016a02cc0e08aa902d22ab2014c09304262aa200bc0170006008c4478363007600343788007003e1ec401380db006a01141ce8029224a012436a82c9162a05a458b4049802e223c001802306c600ec00686f1000e007c3d8802701b6001402480df0daa0b2402e81172241012600b888f0006008c2998363007600343788007003e1ec401380db224600140288049049201641604049800a014409a860101d900a63d882f30135005e00180230a66223c1b1803b001a1bc4003801f0f62009c06d8005071e0e6c05482f9002e0c2c96f809304ca51242f085fd012a50dc07c82b703be04d46ef90e2804f00a401340458f62188c29c820500cd00a60038023003e1ec400686f100060d8c06d4027911e001c011801f000a00340018363004e0ddc44388790f6200c40ce81f30152449c34482d0804f223c0028007001a103c2088017224d007e4478023001a000c00f8027089e0dda013c00d00461bc4003800306c6036c21f81b6803f0e741c88005001a008c378827500060e6c906802906ee)) (q (ReplayFast.packedGroup 6 0x3e408e801300a6084c0048019003600440058017001e1b2430280211755003e0038093000a027407c851d023a006c0058013001a006422583d52752003c97090a105763d4a00bc2550896084c2398a251f22245448f859d113622d43598016803715840044019801215840498005013a03e428e811d0026084c566825118c60f5406e80c3000e003402980110016006c61f8e030031006e1098acd01264f1c16b86c91786083c60680ff21ae0d4c31980e88033177c48b894d25aa245444d8015187e1e1c0ec885107e242ec20d820d24fa4c4c2b688cd24ee303a00bc2130126112c23283d30282167426585af0682106c487400d801a319a005c0110026002c2d3800c8027007c58840118b2e2eba006ccb306662ed2005c30118c1001e00480070016024c002851d001211cc9d4885d05b6194c33d8064801700240028473075e055435f86770ce21e1418c832505b60402004cbb300120032002c0051766002c006ca7506623192005c00517660026049800919610016005800d0126084c07c80010022001400b80130ac2007400d814902fa00642cb825b093e007c0108c5b18ce009448b92d5175230fc9e382d70fb61b1c36183271555008600f833307ea32cc2a5896d1929006e049801b003f0edc5a5401b8b82006c08281f9093e16a200ec21301262b8c1998acc8037024c0ab82208027002c00680130021005e1098001012600c453483928027024c0188392802315840068213154a000407c803116da04745888251176a024c5d785a7001e1b245d58bad144a055c48b92d517522e5420383d3028229542ce400f976a084c00080f900622db408e8b11175e169c0498bb10fe24ea49e282cd172a0c1c36c842c801b2cdc0aa400b801a23bc006800b02aa00c41e293a9059a084c00080f910064fcc08e804d002a003c0088bb1154a2c445ca87ff04a2076423288af1136107420c8783034e05345c583431705004600793f30426000407c811d002a016c1998b4b189a0044001813a8023076419993a9059a307406987830f22107465388a110aa057464a400fa7e6084c00080f9023a005442e93a91732016c007872d0e4a1cac0688402801f4fcc07c811d002a016c3e380f9023a034c14987910b71003635f8007001732c45d9800986663192003c6c70d861f841904005800a00040ea8005095e00140038001001e0ab400481cb1fe90026003800511ce003400782ad21ca18940048f99007e11fc4618847117249ac0058363009600040d18b9121ea00441458097000a012c000847303460d2c466817521860b748648323025608040af4011834603c43e8851321fa049c020400f800e00247d9919b023200fc23f88c310760c8c00380050002072c81182fd0751002e003800b001b46cc15690fa8017239c002948107220024003800100160ab48728f9921fa00fc23f88bd1276084c86e837d147a262a005c8e7000a52041c88009000e0004109919b1f6646d401f847f117a24ec19180a51315002600288e70096001c0188001042611cc0d1802100160ab48cd902323660464021800d221a0c8c04b800f001252048d191b5012214ec1c49510801f0d8c811919b008611cc0d18097172200248d491a3017202440c98127028a050c07b83a70572157ca7291ac801b000410982f88017001c47380050002084c0108ff521ca010c87d90d3009600c423981a3012e07440df81bb075200bc36c8127086a010434490fd21860c2c1434007800a00040ea800500022a4c00382b1058e00c41098f9321aa008436a8fed095e433c02184350d120be485f400785620b1c00280010016001c0ea90cd04023fb2005c2fb0009001e00680c305620b1c00280010426002c86a86d5012e003c3708006801f098c13f400d800a00040258a9280170ba4002c00b058e393c15880230c3e004c0068005007e00c4715816b03de1b544fe82572af222e445f88bd049a17dc79188ed128a24ec78d801b038a0a343da92ef07fa0b8c77d801d0f3a3c943e085148017004c0068005004638ac79482ad1c9e3cac0b58f29007e030c01889fd1172230c92c88471076005c14692ef07fa3c1c9a9801d0936033c0058011066a059c12b836f0bde3cfc14f83ad001d005e4fe88bd127622fc4a288c3107622e492c8003007e00c408d801713164be41b88f07066a17bc79f92f1019a18040058bd7075a0a7a009c00d0046001471582c51c9e0b24157810f00263fd4018816b040243ec2a389fc802f0e243d880328027000c01f803104ee015497792f121f60a342ff89fd118622fc45e883b128a24ec06781d303e643b40b58179040e0dc417190c90a1a04e405e803c801b008c715800d058a0b241578e4f0006005c7fa805525de0a34297801321e9005e23c81490a760e5c00b828c801b008c715800d1e520ab4727801f1e0e14ec298828d002e3db200fc00300aa4bbc146852f00263db2006c0231c560b1c1588e4f0006003477d805525de0a3429780131e49003629d8531051a005c7924005804638ac002801f001a0b1c15880271c9e3ba429d805107fa0a32006c01f004600147158f291de60ab40288e4f00060ff4146800d0a763c1a00fc01f004738ac01182c505920abc727802921c9008e7158023058e0ac47278f210053000c98640239c563d84794930d055a) (q (ReplayFast.packedGroup 4 0x554005800f96ea0b9a006c0070a39002e07c811d00290026003807f02a9000e00381550426000414980070a3a055407c8213000204740028759081a102c00583bb00f600540088013000600241e99465001a1b645718231192900367a882bb2139002e0028759000e0554109840d0006147407c8001023a00245ee800b0b820d3a004c007031e00c45b683d3000e00143ac8001154a05542068b9901f2047400980090022101c04c890f1fe62eb2004c00700020a4c0aa4007a56e0024002800707ee0032003c8050fb2319c003800d81260ebca09800d0009001e049941315d60ebc36580050eb200c41e9827d12e2283c9b18305069a001c0c68289027a42cc59c400d801a024c5758a6504be20146338aed046a1974370400d81262bac40287d7066229dc5df8a31151e001c2788aec8013002440287d901260ebca0980050eb22e645d78bb5001e09f44b883050019003e5d78805176a2e643eb8407151e00365ca84f1175900264028093282600143ac8a0f001220140498aeb001e09841988a77001a296a007ca6518ce30c412f800d9c2a2bb2004c759141e290c5d78bb51716097c70a8bac800f031c61f4005800a0024003867d02a9001e04e8293001a024c28e8007013a03e408e85c0801b024c28e83d501ae0374003800d013a) (ReplayFast.packedGroup 2 0x3818f000e147400580010006001c002875902aa25c407c811d07aa00348c48009061646442a486d917610026002875912e2001c0aa800b0002002400193950882003c02d80f50a91003e4b883b4801b0004003800f02a9002e0008007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33667 : (runProg 6 (evenMask 217) (s33667,get4 s33667 0) p33667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s33667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3274 63),Z7074,(R u1 Z3 1)⟩,⟨Z688,Z4632,Z7756,Z688⟩,⟨Z1424,(R Z5510 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2527 113),Z6340,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z146,Z3547,(R Z7200 u118 118),Z146⟩,⟨Z886,Z4881,Z886,Z886⟩,⟨(R Z1736 u36 36),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6568,Z2700,Z2700⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3722,(R Z7412 u94 94),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1092 24),Z5049,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2055 u36 36),Z5922,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2952 113),Z6738,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4016 u38 38) u102 102),(R Z7632 u118 118),(R Z510 u106 106)⟩,⟨Z1303,(R (R Z5224 u84 84) u96 96),Z1303,Z1303⟩,⟨Z2328,Z6120,Z2328,Z2328⟩,⟨Z3119,(R Z6890 u94 94),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3326,Z7112,(R u65 Z24 65)⟩,⟨Z719,(R Z4740 u96 96),Z7814,Z719⟩,⟨Z1490,(R (R Z5558 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R Z6441 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3595,(R Z7244 u94 94),Z194⟩,⟨(R u87 Z960 87),(R Z4925 u84 84),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5805 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2775,Z6608,Z2775,Z2775⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3765,(R Z7446 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5103,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2131 u106 106),Z5992,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,Z6769,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),(R Z4189 u84 84),(R Z7653 u104 104),(R u79 Z557 79)⟩,⟨Z1334,(R (R Z5263 u84 84) u96 96),Z1334,Z1334⟩,⟨Z2358,Z6156,Z2358,Z2358⟩,⟨Z3177,(R Z6944 u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,Z7133,(R u1 Z43 1)⟩,⟨(R u79 Z746 79),(R (R Z4773 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1511,(R Z5659 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2596 49),Z6492,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,Z7297,(R u65 Z239 65)⟩,⟨Z985,(R Z4984 u106 106),Z985,Z985⟩,⟨(R Z1892 u38 38),Z5824,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3817,(R Z7584 u94 94),(R u65 Z449 65)⟩,⟨Z1235,(R (R Z5157 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2159 u44 44),Z6028,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6816 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4401,(R Z7693 u94 94),(R u108 Z601 108)⟩,⟨Z1375,(R Z5298 u84 84),Z1375,Z1375⟩,⟨(R (R Z2400 u102 102) u106 106),Z6204,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3224 u118 118),(R Z6991 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7157 u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z768 15),Z4847,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2654,Z6536,Z2654,Z2654⟩⟩,⟨⟨Z290,Z3689,(R Z7355 u104 104),Z290⟩,⟨(R u87 Z1063 87),(R (R Z5025 u38 38) u102 102),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1984,(R Z5849 u106 106),Z1984,Z1984⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6711 u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z481,Z3868,Z7604,Z481⟩,⟨Z1287,Z5187,Z1287,Z1287⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6072,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3092 u44 44),Z6845,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4592 u38 38) u102 102),(R Z7731 u94 94),(R u15 Z634 15)⟩,⟨Z1401,(R Z5369 u96 96),Z1401,Z1401⟩,⟨(R Z2479 u44 44),Z6260,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7042 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3295 127),(R Z7080 u118 118),(R u1 Z7 1)⟩,⟨Z693,(R Z4657 u106 106),(R Z7764 u118 118),Z693⟩,⟨(R Z1444 u84 84),Z5529,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2531 113),Z6404,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3559,Z7226,(R Z163 u36 36)⟩,⟨Z907,Z4891,Z907,Z907⟩,⟨Z1782,(R (R Z5793 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z354,Z3737,(R Z7423 u94 94),Z354⟩,⟨Z1096,(R Z5057 u84 84),Z1096,Z1096⟩,⟨Z2086,Z5956,Z2086,Z2086⟩,⟨Z2965,(R Z6746 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4086 u38 38) u102 102),(R (R Z7636 u94 94) u104 104),(R u15 Z518 15)⟩,⟨Z1307,(R (R Z5236 u84 84) u96 96),Z1307,Z1307⟩,⟨Z2339,(R Z6128 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3138 63),Z6895,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R Z7119 u94 94),(R u65 Z30 65)⟩,⟨(R Z723 u94 94),(R Z4751 u84 84),(R Z7831 u104 104),(R Z723 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5574,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3602,Z7251,(R u1 Z206 1)⟩,⟨Z973,(R Z4934 u84 84),Z973,Z973⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5810 u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2779 u38 38),Z6620,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3773,(R Z7451 u118 118),(R u1 Z411 1)⟩,⟨(R u24 Z1195 24),Z5114,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2141,Z6000,Z2141,Z2141⟩,⟨Z2998,Z6776,Z2998,Z2998⟩⟩,⟨⟨Z576,(R Z4208 u84 84),Z7675,Z576⟩,⟨(R Z1339 u94 94),(R (R Z5267 u84 84) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2367,(R Z6164 u118 118),Z2367,Z2367⟩,⟨Z3189,(R Z6964 u104 104),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R Z7138 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z751 79),(R Z4781 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1515,(R (R Z5674 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2608 49),(R Z6500 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z268,Z3645,Z7329,Z268⟩,⟨(R u24 Z989 24),Z4997,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6669,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z459,Z3843,Z7588,Z459⟩,⟨Z1260,(R (R Z5161 u38 38) u102 102),Z1260,Z1260⟩,⟨(R Z2210 u44 44),Z6036,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),Z6825,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z605,(R (R Z4480 u38 38) u102 102),(R (R Z7703 u94 94) u118 118),Z605⟩,⟨(R Z1388 u95 95),(R Z5311 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6219,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6995,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z7169,(R u1 Z103 1)⟩,⟨(R u79 Z789 79),(R Z4856 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5726 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6543 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z297 u102 102),Z3694,Z7361,(R Z297 u102 102)⟩,⟨(R u24 Z1078 24),Z5030,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2003,Z5855,Z2003,Z2003⟩,⟨Z2912,Z6715,Z2912,Z2912⟩⟩,⟨⟨Z485,Z3878,(R Z7612 u104 104),Z485⟩,⟨Z1291,(R Z5196 u84 84),Z1291,Z1291⟩,⟨Z2295,Z6088,Z2295,Z2295⟩,⟨(R Z3097 u44 44),(R Z6868 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4604 u38 38) u102 102),Z7735,(R u79 Z648 79)⟩,⟨Z1405,(R (R Z5382 u38 38) u102 102),Z1405,Z1405⟩,⟨(R Z2504 u104 104),Z6280,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3260 127),(R Z7051 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z7099,(R u1 Z12 1)⟩,⟨Z702,(R Z4672 u106 106),(R Z7768 u118 118),Z702⟩,⟨Z1452,(R Z5539 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2537 113),Z6411,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3572,Z7235,(R Z167 u36 36)⟩,⟨(R Z912 u84 84),Z4901,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1787 u36 36),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),Z6591,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z366,Z3746,(R Z7434 u94 94),Z366⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z5064 u38 38) u84 84) u102 102),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2104,Z5964,Z2104,Z2104⟩,⟨Z2976,(R Z6753 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z4120,(R (R Z7641 u94 94) u118 118),(R u15 Z531 15)⟩,⟨Z1317,(R Z5245 u84 84),Z1317,Z1317⟩,⟨Z2345,Z6135,Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z6915 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7124 u94 94),Z35⟩,⟨(R u15 Z731 15),(R (R Z4759 u38 38) u102 102),(R Z7842 u118 118),(R u15 Z731 15)⟩,⟨Z1502,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1502,Z1502⟩,⟨(R u113 Z2570 113),Z6460,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R Z7270 u118 118),(R u1 Z213 1)⟩,⟨(R u24 Z977 24),(R Z4941 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1860 100),(R (R Z5814 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),Z6628,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3795,(R Z7488 u118 118),(R u1 Z423 1)⟩,⟨(R u24 Z1199 24),(R (R Z5129 u38 38) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2145,Z6015,Z2145,Z2145⟩,⟨Z3009,Z6790,Z3009,Z3009⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4225 u84 84) u106 106),Z7684,(R Z588 u44 44)⟩,⟨Z1355,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1355,Z1355⟩,⟨Z2378,Z6176,Z2378,Z2378⟩,⟨Z3195,(R Z6975 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R Z7145 u104 104),(R u65 Z67 65)⟩,⟨(R u15 Z759 15),(R Z4788 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1519,(R (R Z5679 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2623 113),(R Z6512 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3663,(R Z7336 u104 104),(R Z272 u38 38)⟩,⟨(R Z1045 u23 23),(R Z5007 u96 96),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R Z1920 u102 102),(R Z5839 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,Z6692,Z2870,Z2870⟩⟩,⟨⟨Z469,Z3854,Z7593,Z469⟩,⟨Z1267,Z5166,Z1267,Z1267⟩,⟨(R u108 Z2218 108),Z6056,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),(R (R Z6832 u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4517 u38 38) u96 96) u102 102),(R (R Z7715 u94 94) u104 104),(R u108 Z609 108)⟩,⟨(R Z1393 u95 95),(R Z5352 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6228 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),Z7000,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,Z7176,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4872 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5738 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6555,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z315 15),Z3701,(R (R Z7381 u104 104) u118 118),(R u15 Z315 15)⟩,⟨Z1084,(R Z5038 u106 106),Z1084,Z1084⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6721,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z496,Z3882,(R Z7617 u104 104),Z496⟩,⟨Z1295,(R (R Z5201 u84 84) u106 106),Z1295,Z1295⟩,⟨Z2304,(R Z6096 u118 118),Z2304,Z2304⟩,⟨(R u108 Z3107 108),Z6878,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4610 u38 38) u102 102),Z7744,(R u79 Z660 79)⟩,⟨Z1409,(R (R Z5388 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u49 Z2515 49),Z6300,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7061 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R Z7105 u118 118),(R u65 Z19 65)⟩,⟨Z710,Z4700,(R Z7796 u118 118),Z710⟩,⟨Z1468,(R (R Z5554 u38 38) u102 102),Z1468,Z1468⟩,⟨Z2541,(R Z6424 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z178,Z3585,(R Z7239 u94 94),Z178⟩,⟨Z917,Z4920,Z917,Z917⟩,⟨(R u100 Z1796 100),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),Z6599,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,Z3760,(R (R Z7442 u94 94) u118 118),Z380⟩,⟨(R u87 Z1168 87),(R Z5077 u96 96),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2121,Z5984,Z2121,Z2121⟩,⟨Z2981,Z6763,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),(R Z4164 u106 106),Z7648,(R u79 Z550 79)⟩,⟨Z1324,(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),Z1324,Z1324⟩,⟨Z2351,(R Z6144 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6929,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,Z7128,(R u1 Z39 1)⟩,⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1507,(R Z5625 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2577 113),Z6480,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R Z7288 u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z981 24),(R (R Z4970 u38 38) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1885,(R Z5819 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R Z7579 u94 94),(R u65 Z440 65)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2155,(R Z6023 u118 118),Z2155,Z2155⟩,⟨(R Z3015 u106 106),Z6808,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z593,(R Z4272 u96 96),(R Z7688 u94 94),Z593⟩,⟨Z1366,(R Z5289 u84 84),Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),Z6195,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3200,(R (R Z6985 u94 94) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7152 u104 104),(R u65 Z71 65)⟩,⟨(R u15 Z763 15),Z4823,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1525,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1525,Z1525⟩,⟨(R u113 Z2635 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z281,Z3670,(R Z7343 u94 94),Z281⟩,⟨(R u87 Z1052 87),(R (R Z5021 u38 38) u102 102),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1978,(R Z5843 u106 106),Z1978,Z1978⟩,⟨(R u24 Z2875 24),(R Z6703 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z474,Z3861,Z7597,Z474⟩,⟨Z1282,(R Z5174 u106 106),Z1282,Z1282⟩,⟨(R u108 Z2274 108),Z6064,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,(R Z6838 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4532 u96 96),(R (R Z7721 u94 94) u118 118),(R u15 Z621 15)⟩,⟨Z1397,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1397,Z1397⟩,⟨Z2469,Z6244,Z2469,Z2469⟩,⟨(R u127 Z3249 127),Z7026,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,Z7185,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,(R Z5749 u96 96),Z1712,Z1712⟩,⟨(R u100 Z2685 100),(R Z6561 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3713,Z7392,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1088 24),Z5043,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2050,Z5882,Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z6731,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z506,(R (R Z3938 u38 38) u102 102),(R Z7628 u118 118),Z506⟩,⟨Z1299,(R Z5205 u84 84),Z1299,Z1299⟩,⟨Z2318,Z6104,Z2318,Z2318⟩,⟨(R u108 Z3113 108),(R Z6883 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z678,(R (R Z4617 u38 38) u102 102),(R Z7751 u104 104),Z678⟩,⟨Z1413,Z5409,Z1413,Z1413⟩,⟨(R u49 Z2520 49),Z6312,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3270 63),Z7067,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),(R Z7075 u104 104),(R u1 Z4 1)⟩,⟨Z689,Z4636,(R Z7757 u118 118),Z689⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5514 u106 106),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6344 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z149,Z3551,Z7215,Z149⟩,⟨Z887,(R Z4884 u106 106),Z887,Z887⟩,⟨(R Z1737 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2701 49),Z6571,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3724,Z7413,(R u79 Z344 79)⟩,⟨Z1093,Z5050,Z1093,Z1093⟩,⟨(R (R Z2056 u36 36) u38 38),Z5930,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),Z6742,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4038,(R Z7633 u94 94),(R Z511 u106 106)⟩,⟨Z1304,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1304,Z1304⟩,⟨Z2329,Z6124,Z2329,Z2329⟩,⟨Z3124,Z6891,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,Z7115,(R u65 Z25 65)⟩,⟨(R Z720 u94 94),Z4743,(R Z7817 u118 118),(R Z720 u94 94)⟩,⟨Z1493,(R Z5559 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R Z6443 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R Z7245 u94 94),(R u1 Z195 1)⟩,⟨(R u87 Z961 87),(R (R Z4926 u84 84) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u100 Z1847 100),(R (R Z5806 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2776 u38 38),Z6615,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3767,Z7447,(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5104 u96 96),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2133 u106 106),Z5995,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2991,Z6771,Z2991,Z2991⟩⟩,⟨⟨Z565,(R Z4190 u84 84),Z7664,Z565⟩,⟨(R Z1335 u94 94),(R (R Z5264 u84 84) u96 96),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2360,Z6159,Z2360,Z2360⟩,⟨Z3182,(R Z6960 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z7134,(R u1 Z44 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1512,(R Z5660 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2597 49),(R Z6493 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3641,Z7304,Z247⟩,⟨Z986,Z4989,Z986,Z986⟩,⟨(R Z1893 u38 38),Z5826,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6664,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3820,(R Z7585 u94 94),(R u65 Z450 65)⟩,⟨Z1236,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1236,Z1236⟩,⟨Z2189,Z6031,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6817,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z602,(R (R Z4436 u38 38) u102 102),(R Z7694 u94 94),Z602⟩,⟨Z1376,(R Z5300 u84 84),Z1376,Z1376⟩,⟨Z2401,(R Z6208 u104 104),Z2401,Z2401⟩,⟨(R (R Z3225 u94 94) u118 118),Z6992,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7159,(R u1 Z92 1)⟩,⟨(R u79 Z785 79),Z4848,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u24 Z1617 24),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2656,Z6537,Z2656,Z2656⟩⟩,⟨⟨Z294,Z3690,Z7356,Z294⟩,⟨Z1074,(R (R Z5026 u38 38) u102 102),Z1074,Z1074⟩,⟨Z1989,(R Z5851 u106 106),Z1989,Z1989⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6712 u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z482,Z3873,(R Z7605 u104 104),Z482⟩,⟨Z1288,Z5189,Z1288,Z1288⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6079,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3094 u44 44),(R Z6846 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4593 u38 38) u102 102) u106 106),(R (R Z7732 u94 94) u118 118),(R u79 Z645 79)⟩,⟨Z1402,(R Z5370 u96 96),Z1402,Z1402⟩,⟨(R u108 Z2492 108),Z6264,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3255 127),Z7043,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3296 127),Z7081,(R u1 Z8 1)⟩,⟨Z694,(R Z4658 u106 106),Z7765,Z694⟩,⟨(R (R Z1445 u84 84) u96 96),Z5531,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6405 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3560,(R Z7227 u94 94),(R Z164 u36 36)⟩,⟨Z908,Z4894,Z908,Z908⟩,⟨Z1783,(R (R Z5794 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2712 49),Z6580,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z360,Z3739,(R Z7427 u104 104),Z360⟩,⟨Z1108,(R Z5059 u84 84),Z1108,Z1108⟩,⟨Z2089,Z5959,Z2089,Z2089⟩,⟨Z2966,Z6747,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4088 u38 38) u102 102),(R Z7637 u94 94),(R u15 Z519 15)⟩,⟨Z1308,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1308,Z1308⟩,⟨Z2342,Z6129,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6899 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R Z7120 u94 94),(R u65 Z31 65)⟩,⟨(R u15 Z727 15),Z4752,(R (R Z7832 u104 104) u118 118),(R u15 Z727 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5578,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2550 49),(R Z6451 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3604,Z7253,(R u1 Z207 1)⟩,⟨Z974,(R Z4935 u84 84),Z974,Z974⟩,⟨(R u100 Z1854 100),(R (R Z5811 u38 38) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2806,(R Z6623 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R (R Z7472 u104 104) u118 118),(R u1 Z414 1)⟩,⟨(R u24 Z1196 24),(R (R Z5118 u38 38) u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2142,(R Z6004 u104 104),Z2142,Z2142⟩,⟨Z3002,(R Z6777 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z577,(R (R Z4210 u84 84) u96 96),Z7677,Z577⟩,⟨(R Z1340 u94 94),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2369 u38 38),Z6167,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3190,(R Z6969 u118 118),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7139,(R u65 Z64 65)⟩,⟨(R u79 Z753 79),(R Z4782 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1516,(R (R Z5676 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6504 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3649,(R Z7330 u118 118),(R Z269 u38 38)⟩,⟨Z990,Z5001,Z990,Z990⟩,⟨Z1912,Z5834,Z1912,Z1912⟩,⟨Z2859,Z6671,Z2859,Z2859⟩⟩,⟨⟨Z460,Z3845,Z7589,Z460⟩,⟨Z1262,(R (R Z5162 u38 38) u102 102),Z1262,Z1262⟩,⟨(R Z2212 u44 44),Z6040,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z6826,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4484,(R Z7704 u94 94),(R u108 Z606 108)⟩,⟨(R Z1389 u95 95),(R Z5329 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6220,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z6997,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R Z7170 u118 118),(R u1 Z104 1)⟩,⟨(R u79 Z791 79),(R Z4858 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5728 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6544 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z298 u102 102),Z3696,(R Z7363 u104 104),(R Z298 u102 102)⟩,⟨(R u24 Z1079 24),Z5031,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2024 u104 104),Z5856,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),Z6718,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z486,Z3879,(R Z7614 u104 104),Z486⟩,⟨Z1292,(R (R Z5197 u84 84) u96 96),Z1292,Z1292⟩,⟨Z2300,Z6091,Z2300,Z2300⟩,⟨Z3099,Z6870,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4606 u38 38) u102 102),Z7737,(R u79 Z656 79)⟩,⟨Z1406,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z6284,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7052,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z7101,(R u1 Z14 1)⟩,⟨Z704,Z4684,Z7783,Z704⟩,⟨Z1453,(R Z5541 u96 96),Z1453,Z1453⟩,⟨(R u113 Z2538 113),Z6412,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z172,Z3575,(R Z7236 u118 118),Z172⟩,⟨(R Z913 u84 84),Z4902,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1788 u36 36),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6592,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3756,(R (R Z7437 u94 94) u104 104),(R u24 Z369 24)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5066 u84 84) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2107,Z5968,Z2107,Z2107⟩,⟨Z2977,Z6760,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z539 79),(R Z4121 u84 84),(R Z7642 u94 94),(R u79 Z539 79)⟩,⟨Z1318,(R (R Z5247 u84 84) u96 96),Z1318,Z1318⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6920,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R Z7125 u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z734 15),(R Z4761 u106 106),Z7850,(R u15 Z734 15)⟩,⟨Z1503,(R Z5606 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2571 113),Z6464,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R Z7275 u104 104),(R u65 Z221 65)⟩,⟨Z978,Z4949,Z978,Z978⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2820 63),(R Z6632 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3799,(R Z7567 u94 94),(R u1 Z426 1)⟩,⟨(R u24 Z1200 24),Z5134,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2146,Z6016,Z2146,Z2146⟩,⟨(R Z3012 u106 106),(R Z6791 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4242 u84 84),(R Z7685 u118 118),(R Z589 u44 44)⟩,⟨Z1362,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1362,Z1362⟩,⟨Z2384,Z6184,Z2384,Z2384⟩,⟨Z3196,Z6979,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,Z7146,(R u65 Z68 65)⟩,⟨(R u15 Z760 15),(R (R Z4790 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1520,Z5693,Z1520,Z1520⟩,⟨(R u113 Z2624 113),(R Z6520 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3665,Z7340,(R Z273 u38 38)⟩,⟨(R Z1046 u23 23),(R Z5009 u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1922 u102 102),(R Z5840 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,(R Z6695 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z470,Z3858,Z7594,Z470⟩,⟨Z1268,Z5168,Z1268,Z1268⟩,⟨(R u108 Z2219 108),(R Z6060 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),(R Z6835 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R (R Z4519 u38 38) u96 96) u102 102),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u108 Z610 108)⟩,⟨Z1394,(R (R Z5354 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6231,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7177 u94 94),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4873 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5740 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z6556,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3703,(R Z7382 u104 104),(R u15 Z318 15)⟩,⟨Z1085,(R Z5039 u106 106),Z1085,Z1085⟩,⟨Z2038,Z5870,Z2038,Z2038⟩,⟨(R u49 Z2929 49),Z6728,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z497,Z3883,Z7620,Z497⟩,⟨Z1296,(R Z5202 u84 84),Z1296,Z1296⟩,⟨Z2312,Z6099,Z2312,Z2312⟩,⟨(R u108 Z3109 108),Z6880,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z671,(R (R Z4611 u38 38) u102 102),Z7745,Z671⟩,⟨Z1410,(R (R Z5389 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2516 49),Z6304,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),Z7062,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z7106,(R u65 Z20 65)⟩,⟨Z712,Z4708,(R Z7802 u104 104),Z712⟩,⟨Z1470,(R (R Z5555 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6428,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3589,(R Z7240 u94 94),(R u100 Z180 100)⟩,⟨(R Z940 u23 23),(R Z4921 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u100 Z1797 100),(R (R Z5802 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),Z6600,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z390,Z3762,(R Z7443 u94 94),Z390⟩,⟨(R u87 Z1174 87),(R (R Z5079 u38 38) u102 102),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2122,(R Z5987 u94 94),Z2122,Z2122⟩,⟨Z2986,Z6764,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4172,Z7649,(R u79 Z551 79)⟩,⟨Z1328,(R (R Z5260 u84 84) u96 96),Z1328,Z1328⟩,⟨Z2352,Z6147,Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R Z6930 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7129,(R u1 Z40 1)⟩,⟨(R u79 Z742 79),(R Z4768 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1508,Z5638,Z1508,Z1508⟩,⟨(R Z2593 u118 118),Z6484,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R Z7290 u118 118),(R u65 Z232 65)⟩,⟨(R u24 Z982 24),(R Z4972 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1886,(R Z5820 u106 106),Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6652 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R Z7580 u94 94),(R u65 Z441 65)⟩,⟨(R u24 (R Z1206 u23 23) 24),(R Z5144 u96 96),(R u24 (R Z1206 u23 23) 24),(R u24 (R Z1206 u23 23) 24)⟩,⟨Z2156,(R Z6024 u118 118),Z2156,Z2156⟩,⟨(R Z3016 u106 106),(R Z6811 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z594,Z4372,(R Z7689 u94 94),Z594⟩,⟨Z1369,(R (R Z5292 u84 84) u106 106),Z1369,Z1369⟩,⟨(R Z2397 u106 106),Z6196,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3201,(R Z6988 u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7154 u104 104),Z88⟩,⟨(R u15 Z764 15),(R (R Z4829 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1526,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1526,Z1526⟩,⟨(R u113 Z2636 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3680,(R (R Z7346 u94 94) u104 104),Z284⟩,⟨(R u87 Z1053 87),(R (R (R Z5022 u38 38) u102 102) u106 106),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1980,(R Z5845 u106 106),Z1980,Z1980⟩,⟨(R u24 Z2878 24),(R Z6704 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z475,Z3863,Z7599,Z475⟩,⟨Z1283,(R Z5177 u106 106),Z1283,Z1283⟩,⟨(R u108 Z2275 108),Z6067,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3073,Z6840,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u96 96),(R Z7722 u94 94),(R u15 Z622 15)⟩,⟨Z1398,(R Z5365 u96 96),Z1398,Z1398⟩,⟨(R Z2475 u44 44),Z6248,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7034 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R Z7186 u118 118),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4877,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5750 u96 96),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),(R Z6563 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3716,(R Z7395 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1089 24),Z5044,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5886,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),Z6732,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3986,Z7629,(R Z507 u106 106)⟩,⟨Z1300,(R Z5206 u84 84),Z1300,Z1300⟩,⟨Z2319,Z6108,Z2319,Z2319⟩,⟨Z3115,Z6884,Z3115,Z3115⟩⟩,⟨⟨Z682,(R (R Z4620 u38 38) u102 102),(R (R Z7752 u104 104) u118 118),Z682⟩,⟨Z1414,Z5415,Z1414,Z1414⟩,⟨(R u49 Z2524 49),Z6316,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),Z7069,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),Z7076,(R u1 Z5 1)⟩,⟨Z690,Z4637,Z7758,Z690⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5521 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2529 113),Z6347,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z155,Z3553,(R Z7216 u94 94),Z155⟩,⟨Z888,(R Z4885 u106 106),Z888,Z888⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5791 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2705 49),Z6572,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3733,(R Z7421 u118 118),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1094,Z5051,Z1094,Z1094⟩,⟨Z2083,Z5942,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4056 u84 84),(R Z7634 u94 94),(R u15 Z513 15)⟩,⟨Z1305,(R (R Z5228 u84 84) u106 106),Z1305,Z1305⟩,⟨Z2330,(R Z6125 u94 94),Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z6893,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,Z7117,(R u65 Z27 65)⟩,⟨(R Z721 u94 94),(R Z4744 u106 106),(R Z7822 u104 104),(R Z721 u94 94)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5563,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2547 49),(R Z6444 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3598,(R (R Z7246 u94 94) u118 118),(R u1 Z200 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4928 u38 38) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1848 100),(R (R Z5807 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2777 u38 38),Z6616,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3769,Z7449,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1193 24),(R (R Z5106 u38 38) u102 102),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2134 u106 106),Z5996,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2992,Z6773,Z2992,Z2992⟩⟩,⟨⟨Z567,(R Z4191 u84 84),(R Z7670 u104 104),Z567⟩,⟨(R Z1336 u94 94),(R (R Z5265 u84 84) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2361,Z6160,Z2361,Z2361⟩,⟨Z3184,Z6961,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R Z7135 u118 118),(R u1 Z45 1)⟩,⟨(R u79 Z748 79),(R (R Z4777 u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1513,(R Z5662 u96 96),Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R Z6495 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z249,Z3642,(R Z7305 u118 118),Z249⟩,⟨(R u24 Z987 24),(R Z4991 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1894 u38 38),Z5827,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6667 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R (R Z7586 u94 94) u118 118),(R u65 Z452 65)⟩,⟨Z1257,(R (R Z5159 u38 38) u102 102),Z1257,Z1257⟩,⟨Z2203,Z6032,Z2203,Z2203⟩,⟨(R u63 Z3036 63),(R Z6818 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z603,Z4440,(R (R Z7695 u94 94) u118 118),Z603⟩,⟨Z1381,(R Z5307 u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6211,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6993,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,Z7162,(R u1 Z100 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1629,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1629,Z1629⟩,⟨Z2665,Z6539,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u102 102),Z3691,Z7359,(R Z295 u102 102)⟩,⟨Z1076,(R (R Z5027 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2001,Z5853,Z2001,Z2001⟩,⟨(R (R Z2910 u88 88) u104 104),Z6713,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z483,Z3874,(R Z7610 u118 118),Z483⟩,⟨Z1289,(R Z5194 u84 84),Z1289,Z1289⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6080,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3095 u44 44),Z6847,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4596 u38 38) u102 102) u106 106),Z7733,(R u79 Z646 79)⟩,⟨Z1403,(R Z5371 u96 96),Z1403,Z1403⟩,⟨(R u108 Z2493 108),(R Z6268 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),Z7047,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3298 127),(R Z7096 u94 94),(R u1 Z9 1)⟩,⟨Z695,(R Z4660 u106 106),(R Z7766 u118 118),Z695⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R (R Z5533 u38 38) u96 96) u102 102),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6407 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3561,(R Z7231 u104 104),(R Z165 u36 36)⟩,⟨Z910,Z4895,Z910,Z910⟩,⟨Z1785,(R (R Z5795 u38 38) u102 102),Z1785,Z1785⟩,⟨(R u49 Z2713 49),Z6587,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z364,Z3741,Z7431,Z364⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5061 u84 84),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2095,Z5960,Z2095,Z2095⟩,⟨Z2968,Z6748,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z525 15),Z4092,(R Z7639 u94 94),(R u15 Z525 15)⟩,⟨Z1309,(R Z5241 u84 84),Z1309,Z1309⟩,⟨Z2343,Z6131,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R (R Z7121 u94 94) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z728 15),Z4756,Z7839,(R u15 Z728 15)⟩,⟨(R Z1499 u95 95),Z5585,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2551 49),(R Z6452 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3613,(R Z7255 u118 118),(R u1 Z211 1)⟩,⟨(R u24 Z975 24),(R Z4936 u84 84),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5812 u38 38) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2808 63),(R Z6624 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,(R Z7473 u104 104),(R u1 Z415 1)⟩,⟨(R u24 Z1197 24),(R Z5120 u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2143,Z6007,Z2143,Z2143⟩,⟨Z3004,Z6778,Z3004,Z3004⟩⟩,⟨⟨Z579,(R (R Z4212 u84 84) u96 96),Z7682,Z579⟩,⟨Z1341,(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),Z1341,Z1341⟩,⟨(R Z2373 u38 38),Z6168,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3192,Z6970,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R Z7143 u118 118),(R u65 Z65 65)⟩,⟨(R u79 Z755 79),(R Z4783 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1517,(R (R Z5677 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u113 Z2621 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3651,(R Z7332 u94 94),(R Z270 u38 38)⟩,⟨Z1023,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1023,Z1023⟩,⟨(R Z1918 u102 102),Z5835,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,Z6672,Z2860,Z2860⟩⟩,⟨⟨Z462,Z3847,(R Z7590 u104 104),Z462⟩,⟨Z1264,(R (R Z5163 u38 38) u102 102),Z1264,Z1264⟩,⟨(R Z2214 u44 44),Z6049,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6827 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4492,(R (R Z7710 u94 94) u118 118),(R u108 Z607 108)⟩,⟨(R Z1390 u95 95),Z5337,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6224,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),Z6998,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z7171,(R u65 Z115 65)⟩,⟨(R u79 Z793 79),(R (R Z4868 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5729 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6547,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z299 u102 102),Z3697,Z7374,(R Z299 u102 102)⟩,⟨(R u24 Z1080 24),Z5032,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2027 u104 104),Z5864,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),Z6719,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z488,Z3880,(R Z7615 u104 104),Z488⟩,⟨Z1293,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1293,Z1293⟩,⟨Z2302,Z6092,Z2302,Z2302⟩,⟨(R u108 Z3100 108),Z6871,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4608 u38 38) u102 102),(R Z7739 u118 118),(R u79 Z657 79)⟩,⟨Z1407,(R (R Z5386 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2510 49),(R Z6288 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,Z7056,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3320,Z7103,(R u1 Z15 1)⟩,⟨Z706,Z4692,Z7786,Z706⟩,⟨Z1454,(R (R Z5551 u38 38) u102 102),Z1454,Z1454⟩,⟨(R u113 Z2539 113),Z6416,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3578,Z7237,(R u100 Z174 100)⟩,⟨(R Z914 u84 84),Z4909,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1789 u36 36),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6595 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z371,Z3758,(R Z7440 u94 94),Z371⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5070 u84 84),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2108,Z5972,Z2108,Z2108⟩,⟨Z2978,Z6761,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),(R Z4124 u84 84),(R Z7645 u104 104),(R u79 Z543 79)⟩,⟨Z1322,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1322,Z1322⟩,⟨Z2348,Z6139,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z6921 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R (R Z7126 u94 94) u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z735 15),Z4763,(R Z7851 u118 118),(R u15 Z735 15)⟩,⟨Z1504,(R (R Z5622 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z6468 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R (R Z7276 u104 104) u118 118),(R u65 Z225 65)⟩,⟨Z979,Z4966,Z979,Z979⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5817 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2823 63),(R Z6640 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,Z7577,(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),Z5135,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2153,Z6019,Z2153,Z2153⟩,⟨Z3013,Z6792,Z3013,Z3013⟩⟩,⟨⟨(R Z590 u44 44),(R Z4244 u84 84),Z7686,(R Z590 u44 44)⟩,⟨Z1363,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1363,Z1363⟩,⟨Z2390,Z6188,Z2390,Z2390⟩,⟨Z3197,(R Z6980 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7149,(R u65 Z69 65)⟩,⟨(R u15 Z761 15),Z4796,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1521,Z5704,Z1521,Z1521⟩,⟨(R u113 Z2633 113),(R Z6524 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3666,(R Z7341 u118 118),Z275⟩,⟨Z1048,(R Z5010 u96 96),Z1048,Z1048⟩,⟨Z1923,(R Z5841 u106 106),Z1923,Z1923⟩,⟨(R u24 Z2872 24),(R Z6696 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z471,Z3859,(R Z7595 u118 118),Z471⟩,⟨Z1274,(R Z5172 u106 106),Z1274,Z1274⟩,⟨Z2241,Z6061,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z6836 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z7717 u94 94) u104 104),(R u108 Z611 108)⟩,⟨Z1395,Z5360,Z1395,Z1395⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z7021 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R Z7181 u104 104),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4874 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5744 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6559,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3706,Z7385,(R u79 Z328 79)⟩,⟨Z1086,(R Z5041 u106 106),Z1086,Z1086⟩,⟨Z2039,Z5872,Z2039,Z2039⟩,⟨(R u49 Z2930 49),(R Z6729 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z499,Z3885,(R Z7621 u118 118),Z499⟩,⟨Z1297,(R Z5203 u84 84),Z1297,Z1297⟩,⟨Z2313,Z6100,Z2313,Z2313⟩,⟨(R u108 Z3111 108),(R Z6881 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z676,(R (R Z4612 u38 38) u102 102),(R Z7746 u118 118),Z676⟩,⟨Z1411,(R Z5400 u106 106),Z1411,Z1411⟩,⟨(R u49 Z2517 49),(R Z6308 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3268 63),Z7065,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R Z7107 u94 94),(R u65 Z21 65)⟩,⟨Z715,Z4720,Z7804,Z715⟩,⟨Z1471,(R (R Z5556 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6436,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3591,(R (R Z7241 u94 94) u104 104),(R u100 Z185 100)⟩,⟨Z941,(R Z4923 u84 84),Z941,Z941⟩,⟨Z1808,(R (R Z5803 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2768,(R Z6604 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z400 u88 88),Z3763,Z7444,(R Z400 u88 88)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5085,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2125,(R Z5988 u94 94),Z2125,Z2125⟩,⟨Z2987,Z6767,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R Z7650 u118 118),(R u79 Z555 79)⟩,⟨Z1329,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1329,Z1329⟩,⟨Z2354,Z6148,Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z6935 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R Z7130 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z743 79),(R Z4770 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1509,Z5643,Z1509,Z1509⟩,⟨Z2594,(R Z6487 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R Z7292 u118 118),(R u65 Z233 65)⟩,⟨(R u24 Z983 24),(R Z4980 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1887,(R Z5822 u106 106),Z1887,Z1887⟩,⟨(R u127 Z2840 127),Z6659,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3814,(R (R Z7581 u94 94) u104 104),(R u65 Z446 65)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R Z5145 u96 96),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R Z2157 u44 44),Z6025,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3017 u106 106),Z6812,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4388 u38 38) u102 102),(R (R Z7690 u94 94) u104 104),(R u108 Z595 108)⟩,⟨Z1370,(R (R Z5294 u84 84) u106 106),Z1370,Z1370⟩,⟨(R Z2398 u102 102),Z6199,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3209,(R Z6989 u94 94),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R Z7155 u104 104),(R u1 Z89 1)⟩,⟨(R u15 Z765 15),(R Z4838 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z6532 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z285,Z3686,(R Z7350 u94 94),Z285⟩,⟨Z1057,(R (R Z5023 u38 38) u102 102),Z1057,Z1057⟩,⟨Z1981,(R Z5846 u106 106),Z1981,Z1981⟩,⟨(R (R Z2906 u104 104) u118 118),Z6707,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z478,Z3864,Z7601,Z478⟩,⟨Z1285,Z5178,Z1285,Z1285⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6068,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3082,Z6842,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z630 15),(R Z4544 u96 96),(R Z7729 u94 94),(R u15 Z630 15)⟩,⟨Z1399,(R (R Z5366 u96 96) u106 106),Z1399,Z1399⟩,⟨(R Z2477 u44 44),(R Z6252 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),Z7035,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3524,Z7187,Z139⟩,⟨(R u113 (R u65 Z857 65) 113),Z4878,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5751 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2690 100),(R Z6564 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3718,Z7396,(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1090 24),Z5047,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5890,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z6733,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4006 u96 96),(R Z7630 u118 118),(R Z508 u106 106)⟩,⟨Z1301,(R Z5207 u84 84),Z1301,Z1301⟩,⟨Z2326,Z6111,Z2326,Z2326⟩,⟨(R u108 Z3116 108),Z6886,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z683,(R Z4621 u106 106),(R Z7753 u104 104),Z683⟩,⟨Z1418,Z5416,Z1418,Z1418⟩,⟨(R u113 Z2525 113),Z6336,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7071 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3293 127),Z7079,(R u1 Z6 1)⟩,⟨Z691,Z4648,Z7763,Z691⟩,⟨(R Z1443 u96 96),(R (R Z5523 u38 38) u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2530 113),Z6348,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z158,Z3557,(R Z7225 u118 118),Z158⟩,⟨Z889,(R Z4886 u106 106),Z889,Z889⟩,⟨Z1765,(R (R Z5792 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6576 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3735,Z7422,Z353⟩,⟨Z1095,Z5053,Z1095,Z1095⟩,⟨Z2084,Z5955,Z2084,Z2084⟩,⟨Z2961,Z6745,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z517 15),(R Z4080 u96 96),(R Z7635 u94 94),(R u15 Z517 15)⟩,⟨Z1306,(R Z5232 u84 84),Z1306,Z1306⟩,⟨Z2331,(R Z6127 u94 94),Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R Z6894 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R Z7118 u94 94),(R u65 Z28 65)⟩,⟨(R Z722 u94 94),Z4748,(R Z7829 u104 104),(R Z722 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5572,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),Z6447,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3601,(R Z7247 u94 94),(R u1 Z201 1)⟩,⟨(R u24 Z971 24),(R (R Z4930 u84 84) u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5808 u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2778 u38 38),Z6619,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z406,Z3771,Z7450,Z406⟩,⟨(R u24 Z1194 24),Z5112,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨Z2995,Z6775,Z2995,Z2995⟩⟩,⟨⟨Z568,(R Z4192 u84 84),(R (R Z7671 u104 104) u118 118),Z568⟩,⟨(R Z1337 u94 94),(R (R Z5266 u84 84) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2364,(R Z6163 u118 118),Z2364,Z2364⟩,⟨Z3188,Z6962,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z7136,(R u65 Z62 65)⟩,⟨(R u79 Z750 79),(R Z4780 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1514,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2606 49),(R Z6496 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z261,Z3644,Z7322,Z261⟩,⟨(R u24 Z988 24),(R (R Z4993 u38 38) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1896 u38 38),Z5828,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6668 u118 118),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z455,Z3842,(R Z7587 u94 94),Z455⟩,⟨Z1259,(R (R Z5160 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2204,Z6035,Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R Z6822 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4468,(R Z7696 u94 94),(R u108 Z604 108)⟩,⟨Z1382,(R Z5310 u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6212,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6994 u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z7167,(R u1 Z101 1)⟩,⟨(R u79 Z788 79),(R (R Z4852 u96 96) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1659,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6540,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z296 u102 102),Z3692,(R Z7360 u118 118),(R Z296 u102 102)⟩,⟨(R u24 Z1077 24),(R Z5029 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2002,Z5854,Z2002,Z2002⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6714,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z484,Z3875,Z7611,Z484⟩,⟨Z1290,(R Z5195 u84 84),Z1290,Z1290⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6087,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3096 u44 44),Z6862,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4600 u38 38) u102 102),(R Z7734 u104 104),(R u79 Z647 79)⟩,⟨Z1404,(R Z5372 u96 96),Z1404,Z1404⟩,⟨(R u108 Z2499 108),Z6272,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3258 127),Z7049,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z7097,(R u1 Z10 1)⟩,⟨Z697,(R Z4664 u106 106),Z7767,Z697⟩,⟨Z1447,(R (R Z5535 u96 96) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z6408 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3569,Z7234,(R Z166 u36 36)⟩,⟨(R Z911 u84 84),Z4899,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1786 u36 36),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2717 49),Z6588,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3745,(R Z7432 u118 118),(R u24 Z365 24)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5062 u84 84) u96 96),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2096,Z5963,Z2096,Z2096⟩,⟨Z2975,Z6752,Z2975,Z2975⟩⟩,⟨⟨(R u15 Z530 15),Z4116,(R Z7640 u94 94),(R u15 Z530 15)⟩,⟨Z1316,(R Z5244 u84 84),Z1316,Z1316⟩,⟨Z2344,Z6132,Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z6906 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R Z7122 u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z730 15),(R Z4757 u96 96),Z7841,(R u15 Z730 15)⟩,⟨Z1501,(R (R Z5589 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2569 113),Z6456,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3614,(R Z7263 u118 118),(R u1 Z212 1)⟩,⟨(R u24 Z976 24),Z4939,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5813 u38 38) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2811 63),Z6627,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R Z7486 u118 118),(R u1 Z420 1)⟩,⟨(R u24 Z1198 24),(R Z5127 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨Z3006,Z6783,Z3006,Z3006⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z7683 u118 118),(R Z587 u44 44)⟩,⟨Z1343,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1343,Z1343⟩,⟨Z2377,Z6172,Z2377,Z2377⟩,⟨Z3194,(R Z6971 u94 94),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,Z7144,(R u65 Z66 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4787,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1518,(R (R Z5678 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2622 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3661,Z7333,(R Z271 u38 38)⟩,⟨(R Z1044 u23 23),(R (R Z5005 u96 96) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1919 u102 102),(R Z5838 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2862,Z6691,Z2862,Z2862⟩⟩,⟨⟨Z463,Z3848,Z7591,Z463⟩,⟨Z1265,(R (R Z5164 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u108 Z2217 108),Z6052,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),(R Z6829 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z608,Z4512,(R (R Z7712 u94 94) u104 104),Z608⟩,⟨(R Z1392 u95 95),(R Z5341 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6227 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6999 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7172 u118 118),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5735 u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6548,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3699,(R Z7380 u104 104),(R u15 Z309 15)⟩,⟨Z1082,(R Z5037 u106 106),Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z5867,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6720 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z491,Z3881,(R (R Z7616 u104 104) u118 118),Z491⟩,⟨Z1294,(R Z5200 u84 84),Z1294,Z1294⟩,⟨Z2303,(R Z6095 u118 118),Z2303,Z2303⟩,⟨Z3106,Z6873,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4609 u38 38) u102 102),Z7740,(R u79 Z658 79)⟩,⟨Z1408,(R (R Z5387 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u49 Z2514 49),Z6292,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7058,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z7104,(R u1 Z18 1)⟩,⟨Z708,Z4696,Z7793,Z708⟩,⟨Z1465,(R (R Z5553 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2540 113),Z6420,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3579,(R Z7238 u94 94),(R u100 Z176 100)⟩,⟨Z915,(R Z4910 u96 96),Z915,Z915⟩,⟨Z1791,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z6596 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3759,(R Z7441 u94 94),(R u24 Z372 24)⟩,⟨(R u87 Z1167 87),(R Z5072 u84 84),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2109,Z5980,Z2109,Z2109⟩,⟨Z2979,(R Z6762 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4156 u38 38) u102 102),Z7646,(R u79 Z544 79)⟩,⟨Z1323,(R Z5255 u84 84),Z1323,Z1323⟩,⟨Z2349,Z6140,Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z6922,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R Z7127 u94 94),(R u1 Z38 1)⟩,⟨(R u15 Z737 15),Z4765,(R Z7852 u118 118),(R u15 Z737 15)⟩,⟨Z1506,(R (R Z5623 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2576 113),Z6472,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7279,(R u65 Z226 65)⟩,⟨Z980,(R Z4968 u96 96),Z980,Z980⟩,⟨Z1871,(R Z5818 u106 106),Z1871,Z1871⟩,⟨(R Z2829 u23 23),(R Z6644 u104 104),(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R Z7578 u94 94),(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),Z5137,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2154,Z6020,Z2154,Z2154⟩,⟨(R Z3014 u106 106),(R Z6807 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4248 u84 84),(R Z7687 u118 118),(R Z591 u44 44)⟩,⟨Z1364,(R (R Z5285 u84 84) u106 106),Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6192 u94 94),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3198,(R Z6982 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7151,(R u65 Z70 65)⟩,⟨(R u15 Z762 15),(R Z4815 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1523,Z5706,Z1523,Z1523⟩,⟨(R u113 Z2634 113),(R (R Z6525 u94 94) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z276,Z3668,Z7342,Z276⟩,⟨(R u87 Z1051 87),(R Z5011 u96 96),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1977,(R Z5842 u106 106),Z1977,Z1977⟩,⟨Z2873,Z6700,Z2873,Z2873⟩⟩,⟨⟨Z472,Z3860,Z7596,Z472⟩,⟨Z1277,(R Z5173 u106 106),Z1277,Z1277⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6063,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z612,(R Z4530 u96 96),(R Z7719 u94 94),Z612⟩,⟨Z1396,Z5361,Z1396,Z1396⟩,⟨Z2468,Z6236,Z2468,Z2468⟩,⟨(R u127 Z3248 127),Z7023,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z7184,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4875 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6560,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z331 79),Z3710,Z7387,(R u79 Z331 79)⟩,⟨(R u24 Z1087 24),Z5042,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2040,Z5874,Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6730,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z502,Z3886,Z7622,Z502⟩,⟨Z1298,(R Z5204 u84 84),Z1298,Z1298⟩,⟨Z2314,Z6103,Z2314,Z2314⟩,⟨Z3112,Z6882,Z3112,Z3112⟩⟩,⟨⟨Z677,(R (R Z4616 u38 38) u102 102),Z7747,Z677⟩,⟨Z1412,Z5405,Z1412,Z1412⟩,⟨(R u49 Z2518 49),Z6311,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R Z7066 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7108,(R u65 Z23 65)⟩,⟨(R Z718 u94 94),(R Z4734 u84 84),Z7807,(R Z718 u94 94)⟩,⟨Z1473,(R (R Z5557 u38 38) u102 102),Z1473,Z1473⟩,⟨(R u49 Z2544 49),Z6440,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3593,(R Z7242 u94 94),(R Z188 u84 84)⟩,⟨(R Z943 u23 23),(R Z4924 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1817,(R (R Z5804 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6607,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z401 u104 104),Z3764,Z7445,(R Z401 u104 104)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5087,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R Z2130 u106 106),Z5991,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2989,(R Z6768 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),Z4188,Z7651,(R u79 Z556 79)⟩,⟨Z1330,(R (R Z5262 u84 84) u96 96),Z1330,Z1330⟩,⟨Z2355,Z6155,Z2355,Z2355⟩,⟨Z3175,Z6936,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,Z7131,(R u1 Z42 1)⟩,⟨(R u79 Z744 79),(R Z4772 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1510,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2595 49),(R Z6488 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,Z7295,(R u65 Z238 65)⟩,⟨Z984,(R (R Z4982 u38 38) u102 102),Z984,Z984⟩,⟨Z1891,Z5823,Z1891,Z1891⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6660,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R Z7582 u94 94),(R u65 Z447 65)⟩,⟨(R u24 Z1208 24),(R Z5147 u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2158 u44 44),Z6027,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z600 108),Z4400,(R Z7691 u94 94),(R u108 Z600 108)⟩,⟨Z1371,(R (R Z5295 u84 84) u106 106),Z1371,Z1371⟩,⟨(R (R Z2399 u102 102) u106 106),Z6200,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3215,(R (R Z6990 u94 94) u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R (R Z7156 u104 104) u118 118),(R u1 Z90 1)⟩,⟨(R u15 Z767 15),(R (R Z4840 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,Z6535,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3688,(R (R Z7351 u94 94) u118 118),Z287⟩,⟨Z1058,(R (R Z5024 u38 38) u102 102),Z1058,Z1058⟩,⟨Z1983,(R Z5847 u106 106),Z1983,Z1983⟩,⟨(R (R Z2907 u88 88) u118 118),Z6708,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z480,Z3866,(R Z7603 u118 118),Z480⟩,⟨Z1286,Z5186,Z1286,Z1286⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6071,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3086,Z6844,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z633 15),(R Z4548 u96 96),(R (R Z7730 u94 94) u118 118),(R u15 Z633 15)⟩,⟨Z1400,(R Z5367 u96 96),Z1400,Z1400⟩,⟨Z2478,Z6256,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z7036 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z141,Z3546,(R Z7191 u94 94),Z141⟩,⟨Z885,Z4879,Z885,Z885⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5752 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2695 u84 84),Z6567,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3719,(R Z7397 u118 118),(R u79 Z341 79)⟩,⟨(R u24 Z1091 24),Z5048,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5918,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z6737 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4015 u38 38) u102 102),Z7631,(R Z509 u106 106)⟩,⟨Z1302,(R Z5222 u84 84),Z1302,Z1302⟩,⟨Z2327,Z6112,Z2327,Z2327⟩,⟨(R u108 Z3117 108),Z6888,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z685,Z4628,Z7755,Z685⟩,⟨Z1423,Z5417,Z1423,Z1423⟩,⟨(R u113 Z2526 113),Z6339,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7072,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33667 ok33667)

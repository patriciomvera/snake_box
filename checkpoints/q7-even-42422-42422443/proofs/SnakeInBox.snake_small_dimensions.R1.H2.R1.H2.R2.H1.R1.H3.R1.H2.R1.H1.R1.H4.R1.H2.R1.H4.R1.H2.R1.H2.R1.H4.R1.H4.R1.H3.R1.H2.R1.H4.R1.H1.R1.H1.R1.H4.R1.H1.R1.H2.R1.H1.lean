import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1098959680723648524) (lf 90117)) (node (lf 1826967) (lf 1008885487811166224) (lf 9003056051943247773766) (lf 1826967)) (node (lf 139100906021045) (lf 131955220676686) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693605) (lf 990896932388569124) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 3506497) (lf 6936804515414115024916) (lf 84122371432581)) (node (lf 57727112241189) (lf 112160387104792) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256455500754599946) (lf 119860458373184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 1004411580903374904) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161191059) (lf 3375481) (lf 7453331372673524531236) (lf 14161191059)) (node (lf 33538661834789) (lf 981870486714056732) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 9298276029010826690656) (lf 14161584277) (lf 14161584277)) (node (lf 8121147507) (lf 122609640243282) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094446217) (lf 1135009371618508858) (lf 8560118010396182773810) (lf 101715094446217)) (node (lf 31339772813337) (lf 131955086458920) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218715) (lf 122608163454988) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 747672312182259720) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3375385) (lf 891813885987192844) (lf 1597575)) (node (lf 10805813393) (lf 8043744265628499492880) (lf 10805813393) (lf 10805813393)) (node (lf 1564847) (lf 837765192497971246) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1004403883113906214) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3260753) (lf 7305793440084505690132) (lf 13624270987)) (node (lf 1053944579064422562) (lf 9150512885654113337368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758972100) (lf 1117024657037197376) (lf 13758972100) (lf 13758972100)) (node (lf 70926084186217) (lf 1004423675799896124) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516071190675) (lf 3408255) (lf 8560199067492894195748) (lf 99516071190675)) (node (lf 103916265447603) (lf 8043744272225569259548) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856248672278) (lf 738665109907603464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 134155384815724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 684626312492679184) (lf 1098976173398786098) (lf 12550643867)) (node (lf 66524816023577) (lf 13691633710) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053652125) (lf 134153237331980) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056887) (lf 7231952413996934955016) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 120953527566348) (lf 11074084997)) (node (lf 55528894308389) (lf 10200875032) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369609413) (lf 8855364995867386429492) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 105014501408806) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301723143) (lf 3195229) (lf 9003056024455457079316) (lf 5301723143)) (node (lf 131403384938639) (lf 112160655343644) (lf 131403384938639) (lf 131403384938639)) (node (lf 794703) (lf 1135026966556016730) (lf 794703) (lf 794703)) (node (lf 16443662515) (lf 1044942878508122180) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 981874339434151964) (lf 7231952430489609371686) (lf 1237015)) (node (lf 103915996881045) (lf 1671208) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950489) (lf 882780300131205128) (lf 16711950489) (lf 16711950489)) (node (lf 141303956283577) (lf 6124985639985762959368) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569869) (lf 79169132494864) (lf 9002902921859335503928) (lf 51131384569869)) (node (lf 32439015923739) (lf 12214337590) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 1004413777510744084) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 7305793433487435923464) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 8560036929110215540756) (lf 11208302727)) (node (lf 56627600613383) (lf 123155503644696) (lf 56627600613383) (lf 56627600613383)) (node (lf 1035945575395639430) (lf 8265123229802647207990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960523) (lf 1004403883919212594) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957193) (lf 3342691) (lf 7231925407792333471780) (lf 1140957193)) (node (lf 92487031319405306755432466) (lf 136349911810076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470404365078690807826) (lf 9298167932724164952142) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641320629) (lf 108858899685446) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7896026202252887867526) (lf 1335360) (lf 1044926380263669798) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 927841584031383592) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 1098983321566609416) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 6789140484234552836104) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 138548129792016) (lf 8560199080687033729084) (lf 270359)) (node (lf 9224227824150620029082) (lf 13825065024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1004396186398179364) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 9002956938666584981512) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 882795691481792524) (lf 155659)) (node (lf 1318945) (lf 963882480107700240) (lf 8560280157574954451026) (lf 1318945)) (node (lf 138551150198964) (lf 131955757547606) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443580645) (lf 1044957720103157796) (lf 16443580645) (lf 16443580645))) (node (node (lf 83572078723204) (lf 3227973) (lf 8117396136133673811988) (lf 83572078723204)) (node (lf 31338833158153) (lf 1116976278525181976) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509478091) (lf 138552156323904) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449927727) (lf 990893079467360312) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3473785) (lf 846766897147379748) (lf 14161240211)) (node (lf 64324987412517) (lf 1134992876326354972) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810581) (lf 122606687084582) (lf 1810581) (lf 1810581)) (node (lf 7986798679) (lf 1044957723861254236) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780617) (lf 123158993854560) (lf 8560136024794692288562) (lf 10805780617)) (node (lf 66524816023607) (lf 1008919572671741992) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 122608700391436) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 7231889363602151653384) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1044938474622779404) (lf 1089541)) (node (lf 15100813457) (lf 8265123208911926280208) (lf 15100813457) (lf 15100813457)) (node (lf 11806492703664705601568) (lf 918834391621746740) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 882786898073387028) (lf 9887580933094851559428)) (node (lf 1433647) (lf 8265123213309972791320) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 981897982155374670) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1098983325056270396) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925139) (lf 3539327) (lf 945846088949710884) (lf 12147925139)) (node (lf 103915996995749) (lf 9150566931048665137180) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430036119) (lf 860278797419986952) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 765686706262343688) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 8117414170323392626744) (lf 12550627467)) (node (lf 136901614297241) (lf 100067638165556) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 860278798225293332) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 8117396129536604045320) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 6125057704176870785044) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 112160386908184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1004403883382341674) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745239183) (lf 3318163) (lf 7231871364596804927524) (lf 11745239183)) (node (lf 1966254) (lf 1116978477548240924) (lf 1966254) (lf 1966254)) (node (lf 6510206993) (lf 1117024662674407536) (lf 6510206993) (lf 6510206993)) (node (lf 16846315699) (lf 107759388057668) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 1335336) (lf 8560118003799113007142) (lf 5838659603)) (node (lf 6936804533563976614036) (lf 15033172008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133398278171) (lf 1004413776705437704) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018089) (lf 6936642379230459625480) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 1008885487810969616) (lf 8560280143281303289912) (lf 121506572230805)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 1004423673115541524) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8560172030501967134728) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 7231889370199221420052) (lf 11208417415)) (node (lf 56628540137479) (lf 6715425574329711493144) (lf 56628540137479) (lf 56628540137479)) (node (lf 4765294601) (lf 1116994970222854202) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 1004410480989077554) (lf 16040943787) (lf 16040943787))) (node (node (lf 87970662170760) (lf 3309933) (lf 801730900873592868) (lf 87970662170760)) (node (lf 133603213615283) (lf 8043591149838238384156) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698602707) (lf 8265123247394833252438) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 1004418179181199434) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450345598996) (lf 1671363) (lf 6936804527508742930474) (lf 10330428900450345598996)) (node (lf 135802102669479) (lf 102258876825640) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 81370235961356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 7453223270889304653832) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 7600869285471334072336) (lf 1044938474891575356) (lf 86441664369572614215221262)) (node (lf 35738222026805) (lf 16107044928) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 860290893927120932) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 1044909887589253128) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1098968476816801804) (lf 1106053)) (node (lf 6509830173) (lf 1117004867438575632) (lf 1098993765584830546) (lf 6509830173)) (node (lf 138551150149788) (lf 136354072559706) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443547813) (lf 1098983323445657636) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3162439) (lf 7231970434992514236436) (lf 1006739467)) (node (lf 10920940896786378440712) (lf 981896879154085912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 1117005965339246656) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1099000916973879352) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004497941) (lf 3219847) (lf 882795694166409252) (lf 29139004497941)) (node (lf 64325524332597) (lf 1008918477186793500) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482309) (lf 122610311200831) (lf 16443482309) (lf 16443482309)) (node (lf 16712130791) (lf 1098999268176199772) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 882803390747803698) (lf 1269787)) (node (lf 35737953542185) (lf 1117015860944044072) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 120959097602060) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 9002776794681489833992) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 945863679390810124) (lf 4630585349)) (node (lf 352291) (lf 85772107743256) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1008905279020466228) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 909832139229970470) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094170578948) (lf 3359063) (lf 8117477200926966628372) (lf 1206980094170578948)) (node (lf 11142328850567594852366) (lf 9150593950447406153752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 1135020369486250062) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 909834889686761540) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190661) (lf 927831143100301328) (lf 1044925280752042020) (lf 99516071190661)) (node (lf 134702322573477) (lf 9150666010240467468316) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040023) (lf 828737102455177224) (lf 2040023) (lf 2040023)) (node (lf 13872528070710125199416) (lf 882780298318807048) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1286173) (lf 702640711002193936) (lf 7305793459875714990136) (lf 1286173)) (node (lf 1116994424628740248) (lf 113261777895476) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827035) (lf 1004400583371014164) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 7231970428395444469768) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 7231862348601457147924) (lf 4764803079)) (node (lf 125355399856260) (lf 1134990677302902808) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834057990151) (lf 1080963973643763766) (lf 47834057990151) (lf 47834057990151)) (node (lf 136355080093924) (lf 1004410480452206634) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11745222791) (lf 3490145) (lf 8560036937906308562980) (lf 11745222791)) (node (lf 1966224) (lf 102265050841116) (lf 1966224) (lf 1966224)) (node (lf 925713) (lf 8265105228598277226574) (lf 925713) (lf 925713)) (node (lf 68727597867061) (lf 1099000917779185732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 131952334995496) (lf 8560136018197622521894) (lf 10268893319)) (node (lf 9002857884217955877012) (lf 819754091852234792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608357357961242) (lf 990866691188293640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 7748299118475156291592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730837) (lf 100065222246416) (lf 9003056044246666379320) (lf 121508719730837)) (node (lf 138001394393259) (lf 12482773050) (lf 138001394393259) (lf 138001394393259)) (node (lf 876611) (lf 81371108990996) (lf 876611) (lf 876611)) (node (lf 2105473) (lf 8117459179931387346952) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3440955) (lf 6936777493816350752788) (lf 13745036271623)) (node (lf 127005875364007) (lf 819738699360550936) (lf 127005875364007) (lf 127005875364007)) (node (lf 860229) (lf 8043744288718243676218) (lf 860229) (lf 860229)) (node (lf 1126030764498567338) (lf 1044957721042681906) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422724115) (lf 3482023) (lf 7305739405685070168100) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 7600878299267658596380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 8855446079352376918102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 111057922941002) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84122774184073) (lf 15033720928) (lf 828755797172748330) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 123151745286184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 122606552645644) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 738665112927502344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 8264961079325340647440) (lf 891820485607211076) (lf 1564833)) (node (lf 68723570860085) (lf 14362968150) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 1004410480049553444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 801722100888010764) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 882803388063301644) (lf 1597573)) (node (lf 4362346513) (lf 8265069165716397735952) (lf 4362346513) (lf 4362346513)) (node (lf 516151) (lf 138553498501216) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1004396186532397094) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3244363) (lf 8117414150532183326740) (lf 5033287691)) (node (lf 10994736874783047434250) (lf 1135019266484961304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058123378647646346) (lf 1135026961187029056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 1004411581171810364) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 8117459195324550135844) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 8043708243428550230044) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269451923604) (lf 666607515869544456) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880247) (lf 127558314983528) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127819) (lf 5756068777307456864272) (lf 9002920932959310135346) (lf 6107127819)) (node (lf 66524279119913) (lf 98967723868206) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 127558314950668) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8560090965708674318344) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 1098986069003108364) (lf 2483200005)) (node (lf 1400995) (lf 8043483061248158040088) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1135019268364009524) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 990896932522786854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3391835) (lf 9002956945263654748180) (lf 3154255887)) (node (lf 16040452267) (lf 9298275989428408090648) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 1117010369023246422) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 1008895936929988632) (lf 6936741474914936373286) (lf 10537312389)) (node (lf 134702859493557) (lf 12080021544) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711868569) (lf 860290892048072712) (lf 16711868569) (lf 16711868569)) (node (lf 136905775456441) (lf 1044909887320064008) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477261) (lf 9297861653864642740240) (lf 9002893914660080746552) (lf 33537319477261)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 882786897200971796) (lf 8657838173) (lf 8657838173)) (node (lf 2105535) (lf 8117414143935113560072) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 738671709997269012) (lf 4765048839)) (node (lf 30239724216359) (lf 10201071640) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 1080976072969682998) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 1044957720505810986) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3195235) (lf 7305676355290286866468) (lf 1187857)) (node (lf 63225878454323) (lf 117658213859356) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026216531) (lf 8265123242996786741326) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798452) (lf 990900776048754758) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642899) (lf 12080144436) (lf 8560181054193896308774) (lf 14429642899)) (node (lf 65424767508531) (lf 963869282075574312) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139083) (lf 1044957718224109576) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 990895282853224602) (lf 119856431841296) (lf 882808888305942588) (lf 990895282853224602)) (node (lf 138001260109979) (lf 131953878499386) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 8560199052099731406856) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2751602697) (lf 3350935) (lf 7748434233061047418900) (lf 2751602697)) (node (lf 1035927981061849222) (lf 9150404799263056248856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1477237857080344584) (lf 9298239979323086733370) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1639378441600868458) (lf 1004406083345154104) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 828752498637864996) (lf 82814444134824463330082835)) (node (lf 33538930286643) (lf 8855274910680699322396) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728661) (lf 9298167939321234718810) (lf 1728661) (lf 1728661)) (node (lf 16980549813) (lf 1004423677276291154) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393367) (lf 927840484519739427) (lf 990885383758381098) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 113263388508200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927516) (lf 122607492284428) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889492573) (lf 7231871349203642138632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1564827) (lf 9297996761853464100880) (lf 8560280149878373056580) (lf 1564827)) (node (lf 68723839311901) (lf 16644669560) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1004413778584485924) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 909808493555515404) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 747687700647411724) (lf 155653)) (node (lf 1564815) (lf 1116971880478670864) (lf 8117513259410799607882) (lf 1564815)) (node (lf 139100906021021) (lf 136353267253326) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 990882084351082532) (lf 7852564549) (lf 7852564549))) (node (node (lf 684626317392527492) (lf 3522881) (lf 7231952420594004721684) (lf 684626317392527492)) (node (lf 31338833174537) (lf 927825091357048856) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328513094792527882) (lf 123158993305664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 1004413779926663224) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 3408249) (lf 7748479277853414228004) (lf 12013723795)) (node (lf 33538661834773) (lf 1008892084880932892) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 9298276037806919712880) (lf 16443400341) (lf 16443400341)) (node (lf 8121147495) (lf 1098993765584724050) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876937) (lf 138549404860480) (lf 828760195219259442) (lf 10268876937)) (node (lf 66524279136309) (lf 136353133035560) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 107756703440908) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 9002758780282980319240) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204363) (lf 3424537) (lf 990893079265738764) (lf 1204363)) (node (lf 15100813469) (lf 8265105194513416765456) (lf 15100813469) (lf 15100813469)) (node (lf 11806208975238779568160) (lf 1135002771931004974) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 860290894061338662) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476885643) (lf 3293521) (lf 7453367392674450538516) (lf 11476885643)) (node (lf 1053937981793255562) (lf 9298086838244058185752) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14765629642) (lf 1135039055815114816) (lf 14765629642) (lf 14765629642)) (node (lf 7584194665) (lf 1044957721713770556) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876947) (lf 3441023) (lf 909817291930681380) (lf 10268876947)) (node (lf 101716973740197) (lf 8265105201110486532124) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 860277697908342792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 666607512983797768) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 918817896531165200) (lf 7231970454783723536440) (lf 14698127515)) (node (lf 66524279021593) (lf 123156980039726) (lf 66524279021593) (lf 66524279021593)) (node (lf 9298167940976811278492) (lf 134148203995148) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056879) (lf 7305739390291907379208) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 127550597431308) (lf 13221568645)) (node (lf 10773132748219717271556) (lf 810731499300388888) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758931077) (lf 8265105214304626065460) (lf 13758931077) (lf 13758931077)) (node (lf 7584161833) (lf 122606687453222) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301985295) (lf 3244381) (lf 1098959680724369428) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 927827290380107804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925775) (lf 1080987069562355808) (lf 925775) (lf 925775)) (node (lf 16577880275) (lf 1044942872669577284) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 1008892084880695324) (lf 7305739406784581795878) (lf 1677910035)) (node (lf 134702859460773) (lf 13825065000) (lf 134702859460773) (lf 134702859460773)) (node (lf 136354475983000) (lf 1004410478170505224) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114409) (lf 6272559592575707807752) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127663781805736280084) (lf 112159850037264) (lf 8560199078488010473528) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 13691699254) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 945837291984273428) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 7453367386077380771848) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 9002758786880050085908) (lf 13355786375)) (node (lf 30239724199943) (lf 131951596797976) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 1004406082942500914) (lf 8255266891) (lf 8255266891))) (node (node (lf 2214731789) (lf 3178861) (lf 7305712384087305895972) (lf 2214731789)) (node (lf 102816619602099) (lf 138548935098396) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512451469747699730) (lf 9150666037728258162766) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549875) (lf 122608834936902) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 1671203) (lf 9003056034351061729318) (lf 1253401)) (node (lf 101717107957911) (lf 1008906378532012072) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 1098953083654496264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 6936714436824497684488) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 6715425569931664982032) (lf 8560280145480326545468) (lf 778273)) (node (lf 9224227824150619963546) (lf 14362001472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 1004400584444756004) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 8560280116893024223240) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 548875) (lf 3178765) (lf 945846087204503564) (lf 548875)) (node (lf 2214830105) (lf 981896878617214992) (lf 990907373990936658) (lf 2214830105)) (node (lf 1135011022429913244) (lf 138552827412566) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 105014367191076) (lf 15638241477) (lf 15638241477))) (node (node (lf 83572548509830) (lf 3260741) (lf 8560117993903508357140) (lf 83572548509830)) (node (lf 57728185999397) (lf 1134990677303099416) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813212455051) (lf 963883575726948416) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 1044940129259290680) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3506553) (lf 9002857874867945439268) (lf 14161436819)) (node (lf 64324987412501) (lf 927853683893977116) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007237) (lf 105014501302310) (lf 2007237) (lf 2007237)) (node (lf 7986798647) (lf 120959097733212) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 123158994116704) (lf 9002857882564526833714) (lf 12416458905)) (node (lf 31339772715033) (lf 1080977167783411752) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766861) (lf 122608834625548) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067245757) (lf 8117333079141820743688) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 872488965) (lf 3440925) (lf 103361341259788) (lf 872488965)) (node (lf 1008894837687255184) (lf 8855446040869469945872) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11806492703664705568800) (lf 8264961099116549947444) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3277139) (lf 9002893894868871446548) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 9150566928849641881624) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214727) (lf 1008919579919646798) (lf 5302214727) (lf 5302214727)) (node (lf 17248952553) (lf 1099000917242314812) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321931657349) (lf 1335363) (lf 8560280132286187012132) (lf 86321931657349)) (node (lf 103915996995733) (lf 8855446047466539712540) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 1004393985495842824) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 801715503818178568) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111115) (lf 85771570872336) (lf 8560136028093227171896) (lf 14698111115)) (node (lf 136901614280857) (lf 102266661453876) (lf 136901614280857) (lf 136901614280857)) (node (lf 778327) (lf 1004393986301149204) (lf 778327) (lf 778327)) (node (lf 974943) (lf 8560117987306438590472) (lf 974943) (lf 974943)))) (node (node (node (lf 882795696851320965) (lf 3162411) (lf 6567779561946705330196) (lf 882795696851320965)) (node (lf 10773348927598900822020) (lf 927825091356852248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839118407) (lf 837769590544482358) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621465828) (lf 1004406082405629994) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892722831) (lf 3375457) (lf 7305658340891777351716) (lf 13892722831)) (node (lf 16107552912) (lf 1134992876326158364) (lf 16107552912) (lf 16107552912)) (node (lf 7583948817) (lf 1135039061183922288) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 122608700719172) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 548904) (lf 828753598149492774) (lf 5838659591)) (node (lf 9002857885867424759972) (lf 16107044904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 67626072694859) (lf 945830694914506760) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185273) (lf 7231790284410349322248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730843) (lf 1080943082922639376) (lf 990893080339775544) (lf 121508719730843)) (node (lf 103916399648923) (lf 131953610063926) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 1044916484390510612) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 882780301003620360) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 8117333085738890510356) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 810731500105793560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860231) (lf 1135009369000771642) (lf 860231) (lf 860231)) (node (lf 16846250187) (lf 1004411580500721714) (lf 16846250187) (lf 16846250187))) (node (node (lf 1204243) (lf 3342701) (lf 9002812838871671652388) (lf 1204243)) (node (lf 133603213631667) (lf 8264952078723155656732) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1004423676739420234) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428896601853558792) (lf 13825761358) (lf 7231952432688632627242) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 1135009369000722472) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 122605478772748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 7748371176069194350600) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 8264952072126085890064) (lf 9003056046445689634876) (lf 1319067)) (node (lf 35738222026781) (lf 16643981376) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1004406082002976804) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 9003056017858387312648) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 828753594659684364) (lf 1138821)) (node (lf 2214797329) (lf 1135019265948090384) (lf 1044956067077619804) (lf 2214797329)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1098968476817285156) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3424585) (lf 7305757411287486660628) (lf 2885787659)) (node (lf 10920940896786378424328) (lf 1008918476918358040) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8634058124478226456770) (lf 1135020364117164096) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 882810542942093372) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465157) (lf 3375485) (lf 9002893903664964468772) (lf 29139004465157)) (node (lf 31339638464533) (lf 1080976071224852508) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 127558314950719) (lf 14832672917) (lf 14832672917)) (node (lf 16712130775) (lf 1098999263142862940) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 9002893911361545863218) (lf 3959660571)) (node (lf 35737953542169) (lf 1117024657037197352) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 122610311200780) (lf 15101304989) (lf 15101304989)) (node (lf 139104664395965) (lf 6789203534629336137736) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 990899676335603724) (lf 1409392645)) (node (lf 417827) (lf 6862891440528599253016) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1116991671687970868) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1004413778718703654) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206980094371930116) (lf 3424599) (lf 9002920916466635718676) (lf 1206980094371930116)) (node (lf 11142328850567594819598) (lf 9298167903037351002136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 981902380201885782) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 909834883244310596) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876933) (lf 1008895936393117712) (lf 9003056033251550101540) (lf 10268876933)) (node (lf 134702322573461) (lf 9298239962830412316700) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761433) (lf 860288693024784392) (lf 1761433) (lf 1761433)) (node (lf 136905775554793) (lf 909801896485683208) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 918820095554453520) (lf 8117450199120411656248) (lf 15944730714125)) (node (lf 1116994424628740248) (lf 117659824472116) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827031) (lf 1004403881905946644) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 7305757404690416893960) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 7305649324896429572116) (lf 2617368583)) (node (lf 1026919682161262724) (lf 98966247473176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687883271) (lf 1116992771199598646) (lf 56630687883271) (lf 56630687883271)) (node (lf 136355549880550) (lf 1004418177033715754) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13892706439) (lf 3514795) (lf 747687705345048612) (lf 13892706439)) (node (lf 1466419) (lf 10469507100) (lf 1466419) (lf 1466419)) (node (lf 7584096273) (lf 8855401038958056620110) (lf 7584096273) (lf 7584096273)) (node (lf 13724936103172250681444) (lf 1004413780866187334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282175639) (lf 11678277678) (lf 9002857875967457067046) (lf 12282175639)) (node (lf 9002857885867424645268) (lf 98960341893160) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608357357895706) (lf 1004423672310235144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 8117233999950018412552) (lf 2056315) (lf 2056315))) (node (node (lf 846764701413228692) (lf 9664200720) (lf 1098979471933669432) (lf 846764701413228692)) (node (lf 138001394393243) (lf 13691732026) (lf 138001394393243) (lf 138001394393243)) (node (lf 106994141370981130044981282) (lf 122605479493652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8560181037701221892104) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677795335) (lf 3506491) (lf 7231925398996240449556) (lf 1677795335)) (node (lf 819750800901554310) (lf 918834389742698520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565257) (lf 8265123232001670463546) (lf 565257) (lf 565257)) (node (lf 13429788193594314408036) (lf 122607492759602) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570207763) (lf 3539313) (lf 7453313358275015016484) (lf 5570207763)) (node (lf 8929061900174174208146) (lf 8264961085922410414108) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810643) (lf 9298239994716249522262) (lf 1810643) (lf 1810643)) (node (lf 16712114357) (lf 122609103372362) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893333) (lf 16107462768) (lf 8560136020396645777450) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 131948912050216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 105014500835340) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 9002749773083725561864) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1826977) (lf 9150404794865009737744) (lf 9002902928456405270596) (lf 1826977)) (node (lf 68723570860061) (lf 14631403610) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 891817740586237988) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281824) (lf 828743699054886924) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1098976173398310924) (lf 1138823)) (node (lf 6509830161) (lf 8855364976076177129488) (lf 6509830161) (lf 6509830161)) (node (lf 516143) (lf 136355548954736) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 860285396503117862) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885902347) (lf 3260747) (lf 8560136008302017871892) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 7896134288639582126104) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058124478159274122) (lf 1080987063388209216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1004413780195098684) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836931262867980292) (lf 3506557) (lf 8560181053094384680996) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 8265069172313467502620) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 860268901815189512) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1099005860212703327) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 684626310882066448) (lf 8560235103986494619698) (lf 6107389979)) (node (lf 66524279119897) (lf 100067235512366) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353229) (lf 12818677772) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606779068) (lf 801715507710803976) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 1044950569250865164) (lf 4630683653)) (node (lf 1466531) (lf 8264843990133075312664) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7896134304032744914996) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1004423674323501094) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3440987) (lf 990873289130475540) (lf 3154239499)) (node (lf 11745419407) (lf 10469310492) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 1135024767532761174) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 1004418178778546244) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 10940022812) (lf 6936777503711955402790) (lf 12147990677)) (node (lf 101716973625493) (lf 12214255656) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040033) (lf 846751503112175624) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 74774038544392) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537050976269) (lf 9664004112) (lf 8117459206319666413624) (lf 33537050976269)) (node (lf 33539064487979) (lf 136351522422836) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321697) (lf 1004410478975811604) (lf 6510321697) (lf 6510321697)) (node (lf 2056439) (lf 8560136001704948105224) (lf 2056439) (lf 2056439)))) (node (node (node (lf 79187223900077411688054791) (lf 3522863) (lf 9002749779680795328532) (lf 79187223900077411688054791)) (node (lf 25841275035655) (lf 13691453464) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575865442498) (lf 1117004869988712502) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255283307) (lf 122606955888682) (lf 8255283307) (lf 8255283307))) (node (node (lf 9346855575561) (lf 3228003) (lf 765702103854563364) (lf 9346855575561)) (node (lf 32439284424723) (lf 119857237147676) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 9298140911126400680014) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566708) (lf 1004423676470984774) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12282159239) (lf 12215148598) (lf 8560199068592405823526) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 1008905279020367912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 74774039224328) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 6125057697579801018376) (lf 16980599027) (lf 16980599027))) (node (node (lf 990895282651873428) (lf 123154966773776) (lf 9002893916859104002108) (lf 990895282651873428)) (node (lf 138001260044443) (lf 136351925076026) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 860278799299035172) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 9002920909869565952008) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2751668233) (lf 3375425) (lf 8560090972305744085012) (lf 2751668233)) (node (lf 8486322024707295297670) (lf 9297978751853001097240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 882810542673657912) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10134659219) (lf 3309941) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 31339638579237) (lf 9150422815860589019164) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482323) (lf 9298276025712291807322) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 1044950569250971730) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954912905) (lf 963869282075574307) (lf 6936804531906789441586) (lf 88520954912905)) (node (lf 1515577) (lf 117661435084840) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067548) (lf 105015708942348) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889492541) (lf 7748380183268449107976) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1826971) (lf 112159850233872) (lf 1044942872938086468) (lf 1826971)) (node (lf 68723570810909) (lf 16913105020) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 945860936114782244) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 945837291111350284) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3408135) (lf 828752495148040204) (lf 90119)) (node (lf 1826959) (lf 1134986279256588304) (lf 990902975944425546) (lf 1826959)) (node (lf 139100905971869) (lf 138552290541646) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852564517) (lf 1004423674189283364) (lf 7852564517) (lf 7852564517))) (node (node (lf 684626317392527492) (lf 3547567) (lf 7305739396888977145876) (lf 684626317392527492)) (node (lf 57728185999399) (lf 1008889885857677336) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519691862294538) (lf 131955086458944) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 945857083193573432) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3424633) (lf 8117414159328276348964) (lf 14161207443)) (node (lf 64325524299827) (lf 1080949679992602652) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810629) (lf 122604673818632) (lf 1810629) (lf 1810629)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 138546787147840) (lf 9002839868166017318962) (lf 12416393365)) (node (lf 35737953558569) (lf 138552156323880) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853197) (lf 107764957872140) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658419772) (lf 6789167505832317108232) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335435) (lf 3490073) (lf 1044936275599491084) (lf 1335435)) (node (lf 10805780625) (lf 9150548910053085855760) (lf 10805780625) (lf 10805780625)) (node (lf 11806492703664705601592) (lf 1008918478394753070) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 1004406082137194534) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3162451) (lf 8117450179329202356244) (lf 13624369291)) (node (lf 1053944578863022218) (lf 8043744270026546003992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 1135043453861691456) (lf 120960038027460) (lf 120960038027460)) (node (lf 8657969261) (lf 105015977803836) (lf 8657969261) (lf 8657969261))) (node (node (lf 99516339626131) (lf 3473791) (lf 8117513238520078680100) (lf 99516339626131)) (node (lf 101716973740181) (lf 9298122869240100470812) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134471) (lf 738665112055087112) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 738665108095467528) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 7895891089861657165840) (lf 7305757431078695960632) (lf 12550627475)) (node (lf 101717107974297) (lf 136351119769646) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 134155384815628) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 7453313342881852227592) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 1099005860212703244) (lf 11074183301)) (node (lf 10773348927599102173218) (lf 819738698689347608) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15369543813) (lf 8265123228703135580212) (lf 15369543813) (lf 15369543813)) (node (lf 8121032745) (lf 1098983323579875366) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956875) (lf 3277149) (lf 6789149506826970382372) (lf 9731956875)) (node (lf 16174669969) (lf 963856087935942684) (lf 16174669969) (lf 16174669969)) (node (lf 647185) (lf 1117015866581385312) (lf 647185) (lf 647185)) (node (lf 16577880243) (lf 1044957722250641476) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 1008895937198424092) (lf 7453313359374526644262) (lf 3691192343)) (node (lf 134702859460757) (lf 14362001448) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 891817738707189768) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 6567707497755597504520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280076) (lf 927820693310341136) (lf 909828287046959160) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 113261912113206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 7748515291257270468616) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 6789167512429386874900) (lf 11208351879)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 581701) (lf 1008908577555349562) (lf 581701) (lf 581701)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956873) (lf 3244397) (lf 8117369123332002562084) (lf 9731956873)) (node (lf 100617462112403) (lf 810733699129049116) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668770955282) (lf 9298239990318203011150) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104664576181) (lf 1098987168514957382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13745439023113) (lf 1671331) (lf 6789203553321033809962) (lf 13745439023113)) (node (lf 135802102669491) (lf 1116992771199516712) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 1099000913752653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 7231862342004387381256) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 810727102059282448) (lf 990895279363031100) (lf 221207)) (node (lf 9224227823600260169882) (lf 14630469696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 860288694903832612) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 990866692060708872) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 1044925280483049484) (lf 286739)) (node (lf 2214830097) (lf 1008918476381487120) (lf 1044950569519480914) (lf 2214830097)) (node (lf 138551150198940) (lf 123159932829786) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638241445) (lf 90167202013220) (lf 15638241445) (lf 15638241445))) (node (node (lf 83572548509828) (lf 3293509) (lf 828743702544842772) (lf 83572548509828)) (node (lf 57727112224777) (lf 927853683625541656) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314784459) (lf 1008919572671742016) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 1044957721445335096) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7305793448880598712356) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 963882480913006620) (lf 33538930286629) (lf 33538930286629)) (node (lf 1613973) (lf 107764958093380) (lf 1613973) (lf 1613973)) (node (lf 7986667575) (lf 120953527591004) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393353) (lf 131955086876784) (lf 7305793456577180106802) (lf 12416393353)) (node (lf 66524279136297) (lf 1008926169741606952) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733389981) (lf 115461539381260) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067049149) (lf 8560054936911655288840) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1098981670956531724) (lf 1409359877)) (node (lf 303139) (lf 9150593946049359642640) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9150404814656219037748) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 891817740720455718) (lf 15638257831) (lf 15638257831))) (node (node (lf 1206973497100812292) (lf 3293523) (lf 8560181044298291658772) (lf 1206973497100812292)) (node (lf 61026049810471) (lf 9298140881439586730008) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 1080977173957705806) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541480) (lf 891820484734795844) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339658901) (lf 10939924496) (lf 990882085223497764) (lf 99516339658901)) (node (lf 134702859460787) (lf 9150593952646429409308) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798001593970114710) (lf 1004396184519131144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 828737101985054728) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 6641530507245635469328) (lf 846777892263657528) (lf 14698373275)) (node (lf 101717040857240) (lf 12080119860) (lf 101717040857240) (lf 101717040857240)) (node (lf 778319) (lf 860280997248581652) (lf 778319) (lf 778319)) (node (lf 909407) (lf 828737105475076104) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3244331) (lf 6789140490831622602772) (lf 1105927)) (node (lf 98967120789636) (lf 1080947480969150488) (lf 98967120789636) (lf 98967120789636)) (node (lf 6912925767) (lf 112162400370742) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465828) (lf 882810541734133802) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222795) (lf 3408225) (lf 7453232293481722200100) (lf 11745222795)) (node (lf 16107552912) (lf 98966515908636) (lf 16107552912) (lf 16107552912)) (node (lf 925793) (lf 1135043459230433400) (lf 925793) (lf 925793)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 13691543592) (lf 9002839861568947552294) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 16643981352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 50033349713947) (lf 1004418174752014344) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018041) (lf 7305577260705321746440) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682645) (lf 1116971880478474256) (lf 9003002001051137835064) (lf 121506840682645)) (node (lf 138001394393267) (lf 136351656640566) (lf 138001394393267) (lf 138001394393267)) (node (lf 843811) (lf 1044957719029415956) (lf 843811) (lf 843811)) (node (lf 1827007) (lf 9002893888271801679880) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 9002776801278559600660) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 918833290231054360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581641) (lf 7896134307331279798330) (lf 581641) (lf 581641)) (node (lf 16846250155) (lf 1004418177570586674) (lf 16846250155) (lf 16846250155))) (node (node (lf 1543675923) (lf 3285391) (lf 6936804524210208047140) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 9297969746852769595420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309248211) (lf 9150566962934502342742) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028021) (lf 1044946171204460618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330428900450345598984) (lf 14362632278) (lf 7748461266753439596586) (lf 10330428900450345598984)) (node (lf 135801968418983) (lf 13690732584) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 105014366601228) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 8117306057544056471560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 9297969740255699828752) (lf 1098981670956924988) (lf 1319063)) (node (lf 68723839311931) (lf 16912449600) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 882810541331480612) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 1098953083654602760) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3424531) (lf 1044926379994693644) (lf 1204357)) (node (lf 4362346521) (lf 7896134284241535614992) (lf 1098999263142969436) (lf 4362346521)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 1099005867796758692) (lf 1099000915631702052) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5033271307) (lf 3162443) (lf 7453331363877431509012) (lf 5033271307)) (node (lf 1400875) (lf 1080976070956417048) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 981902372551442496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 882808887433527356) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 7453376408669798318116) (lf 10182728842672787832836)) (node (lf 64325255864357) (lf 1117004868243882012) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482261) (lf 74773166129160) (lf 16443482261) (lf 16443482261)) (node (lf 16712130743) (lf 1099000919389798492) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 1008926174237950042) (lf 891810590002561074) (lf 6107144219)) (node (lf 66524816023605) (lf 1135039055815114792) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218701) (lf 127556167467020) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 6936777487219280986120) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 1044942872669356044) (lf 2483134469)) (node (lf 1351843) (lf 702645109048705048) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 963882482523619380) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 945860936248999974) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3490135) (lf 8560235087493820203028) (lf 1171471)) (node (lf 11745452199) (lf 9150666008041444212760) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717199) (lf 1008923977966157910) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896979) (lf 1004413780731969604) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147957909) (lf 10939990040) (lf 1098968476817391652) (lf 12147957909)) (node (lf 103916265447589) (lf 9298275991627431346204) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950551) (lf 1004403881100640264) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 945830694041518088) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237069845) (lf 7600761199080276983824) (lf 8560172056890246201400) (lf 51129237069845)) (node (lf 136351858475160) (lf 119858847760436) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827023) (lf 1004406080929234964) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 7453331357280361742344) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 7748371182666264117268) (lf 4764852231)) (node (lf 1026919682161262724) (lf 100065759117336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768159698950) (lf 1135007169977516086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 990896932791222314) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 13892968591) (lf 3539297) (lf 9002758795676143108132) (lf 13892968591)) (node (lf 32439284441139) (lf 13691486236) (lf 32439284441139) (lf 32439284441139)) (node (lf 1513271053890732048) (lf 9150548944137946316878) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 112434676557187077582389300) (lf 945864779774967878) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429659287) (lf 11677491246) (lf 7453367402570055188518) (lf 14429659287)) (node (lf 1499191) (lf 112162266054696) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1044940126038065160) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 8559955857719852957704) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084564) (lf 13691387920) (lf 7305793462074738245692) (lf 990879889489084564)) (node (lf 102816351084699) (lf 113262180548666) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 891787500258377736) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 7305712375291212873748) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 8264961083723387158552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7046995977) (lf 9298140900131284402234) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314408036) (lf 1099000916571226162) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570256915) (lf 3178869) (lf 8117396144929766834212) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 918836589034422300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728709) (lf 8855446081551400173658) (lf 1728709) (lf 1728709)) (node (lf 16980549861) (lf 1099000918181838922) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094462601) (lf 16644333688) (lf 8560172049193664806954) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 136347495432232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 122606686879756) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 6789149491433807593480) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 837748699823554576) (lf 909834884116725828) (lf 1269911)) (node (lf 35738221977629) (lf 15034056800) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 891802892548751396) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 846758097832804364) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 846777889042399244) (lf 1204359)) (node (lf 6510092321) (lf 9150512881256066826256) (lf 6510092321) (lf 6510092321)) (node (lf 1564859) (lf 138554572243056) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1004400584578973734) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3293515) (lf 846758101054357524) (lf 5033517067)) (node (lf 102816082649227) (lf 8265069170114444247064) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 1117015860944044096) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 1004418178241675324) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 891802893421166628) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 8855364982673246896156) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 666607518017028104) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 1099005867393450088) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 83572547584016) (lf 9003001997752602951730) (lf 10537361555)) (node (lf 35737953443865) (lf 102266258800686) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832738461) (lf 7248535564) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054572732) (lf 9002812823478508863496) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 115455969345548) (lf 4630814725)) (node (lf 1351717) (lf 9150287705672744402968) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8043708256622689763380) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 1044940128051331110) (lf 8121032805) (lf 8121032805))) (node (node (lf 5301723147) (lf 3490139) (lf 9003001981259928535060) (lf 5301723147)) (node (lf 16040452263) (lf 837755296490520604) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 1008926176989413466) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 990899676537126980) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147925125) (lf 837759151358033948) (lf 9002812839971183280166) (lf 12147925125)) (node (lf 134702591025317) (lf 12482723880) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843353) (lf 1004406080123928584) (lf 1843353) (lf 1843353)) (node (lf 141303956283625) (lf 1098953083653816328) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 810727101253877776) (lf 8560181064089500958776) (lf 51129237020685)) (node (lf 67624059232307) (lf 138550545711156) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695200) (lf 891794096455729172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 846751503984590856) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 6789149498030877360148) (lf 9597689991)) (node (lf 56628003282983) (lf 113259898847256) (lf 56628003282983) (lf 56628003282983)) (node (lf 963883583311200390) (lf 8265069186607118663734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 1098983323848310826) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973581) (lf 3260771) (lf 6789203550022498926628) (lf 1140973581)) (node (lf 63225878470707) (lf 123155772080156) (lf 63225878470707) (lf 63225878470707)) (node (lf 63227757748243) (lf 8855446074954330406990) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 1044943972181205062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 12214362166) (lf 8560280133385698639910) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 100059853537320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 122604674187272) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 6272631650169745866760) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282853224596) (lf 131951059927056) (lf 8560181066288524214332) (lf 990895282853224596)) (node (lf 7010609527555859234970) (lf 138550948364346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1004393987374891044) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 8117513223126915891208) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 801722104780570644) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 837753097870065688) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607051) (lf 113263388508224) (lf 58829979607051) (lf 58829979607051)) (node (lf 1639378441600868452) (lf 882806688410271800) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10403094675) (lf 3342709) (lf 7231970443788607258660) (lf 10403094675)) (node (lf 31339638579221) (lf 9297996768450533867548) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832787605) (lf 9150666047623862812768) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 1044957723190165586) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101715631349909) (lf 1008906383028650038) (lf 7231952437086679138354) (lf 101715631349909)) (node (lf 35737953558581) (lf 119860458373160) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 122607894986764) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 8117315064743311228936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 927820693310537744) (lf 9003056050843736145988) (lf 1237135)) (node (lf 11658900734477227950108) (lf 117661569302606) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7852630117) (lf 945846088077295652) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 1044916484389896204) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3457287) (lf 846766893925957644) (lf 155655)) (node (lf 8191210140627507527822) (lf 927853683088670736) (lf 9003002010946742485066) (lf 8191210140627507527822)) (node (lf 103916332548252) (lf 123159664394326) (lf 103916332548252) (lf 103916332548252)) (node (lf 6778560549) (lf 1044940127917113380) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174032212100) (lf 3178821) (lf 7453313349478921994260) (lf 79174032212100)) (node (lf 57727112241161) (lf 1080947480969347096) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 136353133035584) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 1004418177973239864) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3449251) (lf 8560136017098110894116) (lf 12013756563)) (node (lf 29140480991253) (lf 1116978477548437532) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007261) (lf 12818571276) (lf 2007261) (lf 2007261)) (node (lf 8121147447) (lf 1044956066809110620) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349897) (lf 113263389204558) (lf 7231970451485188653106) (lf 101715631349897)) (node (lf 35737953558553) (lf 963883575726948392) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 107758515421196) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 6936741458422261956616) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 882808885621522444) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 9298122862643030704144) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268288241696) (lf 819754092523339828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 882810541465698342) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3195219) (lf 8560172037099036901396) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 9298122867041077215256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14765629636) (lf 963883583645859918) (lf 14765629636) (lf 14765629636)) (node (lf 13577380161132323242088) (lf 122608163848252) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312403) (lf 3506559) (lf 8560235096289913225252) (lf 10537312403)) (node (lf 134702591025331) (lf 8265123215508996046876) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650887) (lf 1004392885984198664) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 747672307484426248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 7748479288848530505784) (lf 14698111123)) (node (lf 136901614297269) (lf 138550143057966) (lf 136901614297269) (lf 136901614297269)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 7748461248061741924360) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 134148204101644) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 83567179005976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026932878448541828) (lf 8855446060660679245876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 1099000915765919782) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956871) (lf 3293533) (lf 6936723459416915230756) (lf 9731956871)) (node (lf 1425552) (lf 1080949679992406044) (lf 1425552) (lf 1425552)) (node (lf 7584096335) (lf 1135030265090900064) (lf 7584096335) (lf 7584096335)) (node (lf 16846315731) (lf 107764958199876) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 8117396146029278461990) (lf 5838675991)) (node (lf 134702322458773) (lf 14630469672) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398278219) (lf 1004411577682149384) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 6789068426640514777096) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 963849490866176016) (lf 945857084065988664) (lf 103914386186389)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 990873288258060308) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 8117450172732132589576) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 6936741465019331723284) (lf 13355835527)) (node (lf 56628003266567) (lf 138548666662936) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047012421) (lf 1080966172667019322) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 882803389875388466) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715081) (lf 3260781) (lf 8560090981101837107236) (lf 10805715081)) (node (lf 133602945179827) (lf 918833290499489820) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 9298276019115222040654) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662517) (lf 1099000917913403462) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759285257) (lf 1671235) (lf 9002812842170206535722) (lf 31337759285257)) (node (lf 101717107859607) (lf 1135007169977434152) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 105013292728332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 7305649318299359805448) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 918833289694183440) (lf 9003002003250161090620) (lf 778263)) (node (lf 1548349) (lf 15033172032) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1004403882979688484) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 9003001974662858768392) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 90167201529868) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1080976070419546128) (lf 9003056058540317540434) (lf 4362346525)) (node (lf 1135011022429913244) (lf 131956025983066) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443547845) (lf 122606553235492) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3342661) (lf 9002839851673342902292) (lf 1138699)) (node (lf 57728185999369) (lf 963882480644571160) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410282221707) (lf 1080977167783411776) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 122607895412792) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3187075) (lf 8560172045895129923620) (lf 1220629)) (node (lf 33538930286613) (lf 981896879422521372) (lf 33538930286613) (lf 33538930286613)) (node (lf 2007189) (lf 122608834625599) (lf 2007189) (lf 2007189)) (node (lf 16712130803) (lf 122610311331932) (lf 16712130803) (lf 16712130803))) (node (node (lf 6789122479188201341064) (lf 138552156323875) (lf 8560172053591711318066) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 1080987063388209192) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305037) (lf 122609640030220) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719037) (lf 765686710691774472) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 909834881834975244) (lf 2483101701)) (node (lf 319523) (lf 9298167898639304491024) (lf 319523) (lf 319523)) (node (lf 581699) (lf 112162266153012) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206980094371930122) (lf 3342675) (lf 9002902902068126203924) (lf 1206980094371930122)) (node (lf 11142328850567594852390) (lf 8855446045267516456984) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 43435743043599) (lf 1117005970976735310) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 1004411581708681284) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 112161125957648) (lf 9003001990056021557284) (lf 10537345173)) (node (lf 99517816152213) (lf 9298167905236374257692) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843415) (lf 1004400582565707784) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259417144) (lf 846751500762972168) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 6862891436130552741904) (lf 9002857885863061717048) (lf 8043618171440365453450)) (node (lf 136351858475188) (lf 13691682868) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843423) (lf 1004396185324437524) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 9002839845076273135624) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 6936714443421567451156) (lf 2617319431)) (node (lf 125356406513826) (lf 1116976278524985368) (lf 125356406513826) (lf 125356406513826)) (node (lf 5839052807) (lf 1008906378532094006) (lf 5839052807) (lf 5839052807)) (node (lf 131957033582820) (lf 882798991828877354) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892706443) (lf 3440993) (lf 8117315080136474017828) (lf 13892706443)) (node (lf 16107552912) (lf 100066027552796) (lf 16107552912) (lf 16107552912)) (node (lf 794641) (lf 8043744299713359953998) (lf 794641) (lf 794641)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 123156241842216) (lf 7231970444888118886438) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 16912449576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 67626072694811) (lf 990866690986729480) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712016057) (lf 7453151213295266594824) (lf 16712016057) (lf 16712016057))) (node (node (lf 121508719763613) (lf 98965710602256) (lf 1044936275868319800) (lf 121508719763613)) (node (lf 103916399583387) (lf 138550679928886) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 105013293449236) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 7453376393276635529224) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3391803) (lf 6789203541226405904404) (lf 1122313)) (node (lf 100617059360903) (lf 9150395792063801491480) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047012361) (lf 8265069188806141919290) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3457393) (lf 7231952429390097743908) (lf 1812111379)) (node (lf 8929061901273753084066) (lf 918834390011133980) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698569875) (lf 9298140915524447191126) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 1044957722653294666) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345582600) (lf 14631067738) (lf 8560118005998136262698) (lf 10330428900450345582600)) (node (lf 135801968320663) (lf 113254932676648) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 90166329114636) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 8560027915313891016712) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 819734301314039824) (lf 8560181070686570725444) (lf 1319055)) (node (lf 33539064504349) (lf 13826097230) (lf 33539064504349) (lf 33539064504349)) (node (lf 1597603) (lf 882795693293994020) (lf 1597603) (lf 1597603)) (node (lf 17249018081) (lf 738671705165299724) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 882798990016725004) (lf 1335429)) (node (lf 6509830169) (lf 8043708236831480463376) (lf 1099005860212736104) (lf 6509830169)) (node (lf 516155) (lf 136354475212896) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 860280998456541222) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3195211) (lf 7748479269057321205780) (lf 2885804043)) (node (lf 58827831894059) (lf 1117004867975446552) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 1008926169741606976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 1004410481660166204) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931263069331474) (lf 3416479) (lf 7748524313849688014884) (lf 10182836931263069331474)) (node (lf 64325255864341) (lf 1135019266753396764) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 122604673400840) (lf 16443285653) (lf 16443285653)) (node (lf 16577880279) (lf 127550597431391) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 1008926176385433690) (lf 9002902918560800620594) (lf 3959644179)) (node (lf 31339638497305) (lf 1135043453861691432) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890863261) (lf 127550328922124) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606975676) (lf 7231925392399170682888) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 107759387836428) (lf 4630618117)) (node (lf 1368227) (lf 918820096091324440) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1008918478797406260) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 3359067) (lf 945837292856688660) (lf 1140973575)) (node (lf 11745452175) (lf 9298239960631389061144) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 1080981572004216918) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 945863686705791044) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516339626117) (lf 13087473688) (lf 6789167522324991524902) (lf 99516339626117)) (node (lf 103916265447573) (lf 11677319208) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255833) (lf 846751500964691976) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 990866690986311688) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888187405) (lf 8264843985735028801552) (lf 882806689282687032) (lf 18143888187405)) (node (lf 136351858458776) (lf 123157382692916) (lf 136351858458776) (lf 136351858458776)) (node (lf 1843297) (lf 882810540257738772) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 7748479262460251439112) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764917767) (lf 3440943) (lf 8560027921910960783380) (lf 4764917767)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1008918478931623990) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1004423674591936554) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 6789167521225479897124) (lf 7600842263877932630150)) (node (lf 32439150206995) (lf 113260167282716) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 9298122896727891165262) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 1004418178912763974) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159251) (lf 12080930868) (lf 8560172046994641551398) (lf 12282159251)) (node (lf 31339772796967) (lf 927840484519739432) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1044909887320743944) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 666607518889443336) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 113259361976336) (lf 8560172059089269456956) (lf 8117414157133615939732)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 8117477194329896861704) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1677860873) (lf 3178813) (lf 7453286327881157722132) (lf 1677860873)) (node (lf 1035923583015338118) (lf 8855256894083166552088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860169) (lf 9298167921729048674362) (lf 860169) (lf 860169)) (node (lf 1639371844329750628) (lf 860290895269298232) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5570453523) (lf 3228021) (lf 8560118002699601379364) (lf 5570453523)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 2007251) (lf 9150593986731289870426) (lf 2007251) (lf 2007251)) (node (lf 139104664461493) (lf 990907373118521426) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893321) (lf 16912769148) (lf 882798992701292586) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 138546787123240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 105015306240012) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558077) (lf 6936723444023752441864) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269903) (lf 7896044212248988041232) (lf 8560235113882099269700) (lf 1269903)) (node (lf 68723839311925) (lf 16107798640) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 1004411579561197604) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 882786895388639244) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 882806686598234124) (lf 1335431)) (node (lf 10805813401) (lf 9298086833846011674640) (lf 10805813401) (lf 10805813401)) (node (lf 1564855) (lf 138555109113976) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 860288695038050342) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3211601) (lf 9002857866071852417044) (lf 11476787339)) (node (lf 837765199679471754) (lf 8855364980474223640600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027460) (lf 1135030259721961536) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974385) (lf 990896933999181884) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 3383707) (lf 9002902910864219226148) (lf 86321931657363)) (node (lf 64324987297813) (lf 9298086840443081441308) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1004384089891045384) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 134153237332076) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 6641512492847125954576) (lf 9003056040948131495986) (lf 10537361547)) (node (lf 66524816023593) (lf 11677466670) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 14966161420) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609204125884) (lf 6936804508817045258248) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 1044956066809085964) (lf 10000343173)) (node (lf 29139809902597) (lf 9297861658262689251352) (lf 29139809902597) (lf 29139809902597)) (node (lf 1459221259480481796) (lf 8265069185507607035956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121098345) (lf 1044957720237375526) (lf 8121098345) (lf 8121098345))) (node (node (lf 3154239495) (lf 3539291) (lf 1044916484659019796) (lf 3154239495)) (node (lf 131403384971407) (lf 85766202261532) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 1080983771027472474) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1004423676336767044) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 89620667170844) (lf 6936804525309719674918) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 524328) (lf 134702591025301) (lf 134702591025301)) (node (lf 2039961) (lf 882810539452432392) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 6051198663690790535176) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569877) (lf 819734300642836496) (lf 891813888537444408) (lf 51131384569877)) (node (lf 33539064422427) (lf 102266795671606) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248821469) (lf 1004411578487455764) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 9002857859474782650376) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 6936723450620822208532) (lf 10134560903)) (node (lf 30239321546759) (lf 119856968712216) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035941177349128326) (lf 8043744286519220420662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 1099000916034355242) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973577) (lf 3309923) (lf 6936777502612443775012) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 131951865233436) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668972421186) (lf 9150593980134220103758) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114419) (lf 1044957722384859206) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429905047) (lf 12483584058) (lf 990883184735125542) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 112162400288808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1098953083654234120) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 6567779555349635563528) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 136349106503696) (lf 9002902924058358759484) (lf 270363)) (node (lf 9224227824150620029098) (lf 1671232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 860280998322323492) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 945830695786921992) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 84122371432583) (lf 3440961) (lf 9002812830075578630164) (lf 84122371432583)) (node (lf 22542605918217) (lf 9297996766251510611992) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063694914) (lf 117661435084864) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1004410481391730744) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3252619) (lf 7305757420083579682852) (lf 12013707411)) (node (lf 64325255864371) (lf 112160655540252) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 9298240000213807661152) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 115455969452114) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 102265520652346) (lf 8117396152626348228658) (lf 10805780629)) (node (lf 31339772813353) (lf 123158993305640) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977997) (lf 105015977410572) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727329366077) (lf 8560036922513145774088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564823) (lf 963849490866372624) (lf 1098986069003436100) (lf 1564823)) (node (lf 103916399665309) (lf 123159127523406) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693637) (lf 1004418176631062564) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 81371108376588) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p36505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0a2f1c5ef0bc54b3e30892cea5ef08d497b41dd8476077293ac41f24e919e611b8678a6ab233c411c90710454d4e31b8276906320c40f453518bc21bf242ec85d121e23d436b4849920e212245ac86911a622d2433c90710cd094e139827500221754129534f911a23ea9a6c2b7013e0a8a9a5c81d11f518d631a862d0ea10b063e782c1040d4d26036863708c54d1e11d87610eb60bd2068c0d1019a009a2edc0190bb609429a2c5a70fca16f29a1c2350c5a490c0088278a683083c1f5819303854cfe0d580c5040d4c9610e9324a67b08940c7533b8ec20f7a99cc62d0ca14cde347868d0be14cd620f815306e14cce4678905920e2412998d3312666291c1c48a44a6670e841c78b5ca6630e8c1c6839f14e14cbe7dd8f3903763d52995d32b265e06fc0e08f22a65f3d4c0dd8f36a65b18b4326532b9e923cbc0de8fb8a5d3184c97453298f661eec3ca4a7996ca29e25edcbdb15c14c9e3f492af262e17c2992c5a70fca16f495a8428a64710e433785f097b72fac1f58bda8bc7178c010827887c310741f0532183d607d40c74c538cbe024c2e9829911c2214643c885096cb314c1ce838716c9314e5ba838b18a54c7e0f98201031d29e653c8a4f070a2a2298ed31726314c6e00e8082a633018413c53178c6a18c43e742df84660b7a98ac21f031d4c4e3b083e0a55f1fa4957480991922022988c03f03060222987c37702a6056c044530d886e18ac22f530b846e18b413a530981720aca982c2210806168498243e3883a0f8a983c41d0ec20f8a982c1a103b14c0e33780a705494c06616922ca5ff1a6c34b85f0a45b08c4049829a9867197c118809325c20a6c616d249101529be9168a6f1866309c1d08c2c98670e1c1c78c3294df48b45378a69071229aa97ec7d50f0d4bee01b843ea5f308c404e829a887f17fc21f47f78bfe197c2168231012600dc3fb488d9192223297bc6130092094a97ac0f300720c7c93692f3a4ca046240ec8c910394bc635586a90f9d4bbe1d186d6a5db10b40de9273254e4bae447881f90f2207a974c04904a14b9e2ef85e10ed94b962eb85d90ed948de31b9236897716bc06584baa5c71f6421352cf846a0d1c96752a18bfa00bc95052e181264a3a96fc5fd0efe19ea96ec6010cbe08c4049928505324b6e924883aa5b34afc3f387cea5af10dc2da85b308c54b5639c874b0f9d4b4e487885ca5a308d419d92cf808a094a966c2252597032c07452c9a5920a2414190c8a593450413f90eea2234444302860123fd444688885fd22254b1e08584f086bb10641ae52b3882a4aca13bc23700da0af413b52c586c248da961c4d3098e281a429c91f10a54b060f8820301d120a648b8828a57f1d743ad85f0a57b15c45f952bb846e09da91bc237246d4ae630487450c994ade0ca85528f3f16d406a879ea56b2204468c8d311a14ace10e842aa5631d640cd83c4a55f1a343e752ad8b6210743b587cea557011c22352a98dd61e620eec6cb02160bc20edc1db03d60772944c5d3251219ea953c30b01e2046a952c39d07163132951c5fb04914a86116929f8636092a94ec7610f9d4a6e3f48794a533239441e52978ebe1e5294ac8b1123e2082949c28d048d4a463be867aa51f00ac946c0e101594a2e2e9928991c6243c46b52878efa1b62942c22d006a092a941c65d0ced4a06216843ea4ff197c33b527d8cf649ee44488e591fe239293cc69f059549de18d884b8efe1b623fec7fd11f21b623fbc29b10961fdc443843ea4eb1c7c0af8374912b17742ec832907920bca0bdc895121e221a0b8c17b02e2081a939c603007610fa938c6c90ed60bca937c0f3023549b6302831f049549ae10881e90b7a20bc48f88caa4d310cc35880f309c9499e08d9265907e206e476881a8e7b2254487880a8e671ccc39e87cea4c706f40595261828e1c1492fc16d24bb1cbc92dc82511a6242a92cc419028a1c1c1af872f10ca247c48052578ebe159a046c60d049d022e0468011011519f639b87490f9d19e6316836700d209e22e3c67d0b8e19e207ec65d0cf503ee07e80fb040d1e7e34e84ba8f3b1e743d8879ea45708ec199922aa4ab054c1d2818ea4a716d425d5251856a0b2a927c90f112949361a3924b8c220952448c7f711214926487884aa48f055410348ab8ffa22aa126c23506760932922c89911fe22a2921c60d04a1490644a890f11c5211e4888846a47f183430991fa913b08d4126480190022272128c23504a121164878844a47b217c426c8ff1099095611a8254a4771834309903482b305640ae8026a473056c0ab802682a305440a78026a46f01b413c52358b62121c25d4429882a10a2919c09f056e0a9a918c32501fe0bc2917d22f072a0df41c88b64a45f48bc629837f16e948be1c1839916b948b6916922f07360e0c538522fa45a314c1c08a88a45b0e541be839314f148ae07f86c105e148a60f681f503b148960cf81a30931488e2fb87270da548860f781f703b1091e116824685f30be4910922522160bec8c542f9a4460c4417c830d21d5489e3dc87b103420f82912c2ff062a437a910d2212447488c182831b21b9488e87d830123094886876917b061246ba90fc4cd098632aa90ec06500d2081a90dd21b243a00ac0178feea43b486c79f80351e45486e016803300723c9290cc21d084d) (ReplayFast.packedGroup 6 0x121ca005405829a1c349535403834e081aa00c7b10f6a4ffe2b493fd83ee494a9fdc0ad27f3204c44753f784464f0a9fac06326214fce01f92af004d4fc6411887f08554fbe0d683e0a7db08a49b0c7eb26c14fae308824ea7d316542e153e783b61e7428b84a6917322e4466538d84461fc49c653e58446165c9e153e3885207144168880a7c3166c25353df8c1a19429e2c19327894f760ce819f004d4f161f993c4a7b705140b653d9840e0dac161530783424c1a9ebc67b27ab204c47553d38a7a022a9e8c7170f9d1b1636287ce85631a2c15853cf808a09522c0c75f0b021e6a9e6c7f51076092a9c7c3f9271d49ae1f9926aa7971f0c16153c9808a063a9e3c193278b1d5c1e353c38fe2170a923c5b3248d4f062148789277f23e443e53bd8256047c01353bba692121c06980cf0aca13bc01348db91b622cc291535b8fd64d6a9c0c1a327014ee609c81d4a76f1fac2ca9364a76b07dc92b53b39086223a9d8c1fd031d4ebe213882502d94eb691c8376a7571dac2b553a98e1a4e9e0a68522a4d71d5c0c984170aea1f5c10885a711962334436882911f20f1c1e281c3038a1e243c3926b0126197c35980f10cee238c92492d3106e0a6416f870b0d1223629d2c15306e94e8e3718794a743066c2a9539f82a60dda9cec62d27314e6e243849ea733018495d53638fe24d8a9cbc6930d594e5631692baa72706340455391828e05b29c7c7d908514e362c985c2a71718dc230538983aa0684204538783aa4e160fb80e8a70706542b987550aa54e062438568a6ff18049bed285253219ea9bdc4870f3d4de611493778b1e170a9bac1ad0ed615a29b9c7e308514d6e2cc935aa6e31f94214536f808209529b6c6f50f294dae28584a6a6d3032c9a453678c121942479c88311e54d9611485c2a6c708a49b0c5910b854d7e02092b6a6bb087c09781d4a6b7088c2e14825904a22029acd2af010d4cfe2c981d4a64f1a2c159531d9156222a987c7550aa14c2644088d126894bd64468832a5db214441a52e3808a4ade3068254a55f017402f8206a5531ffc41952a783d22372951c69109794a4634886aca50f010444e52778fae49b62ba85bca4d71e1c2fe8788a4c708dc99342c188420b02629c23118a549662d3926aa433107c9874a79846e4c72494c03324c5249e2fe9286924b181493b49238bfa4a42490c38f24b1247e2d8933e923b1d74957491788364c2248ad33114f1244620a92e2921f08b497a443f885a10fa483c03b25d923fe2d492b691e300e493648d3845a4a8a464c03b254d22f63f392a8848708b4121442b882a10aa158c41b05610a6e118829a853308c414c435f88320d7a136c22f04d909ae117826a8567106c15944838862120a1adc41906b50abe20d82ae849308b41244245845a0912125c22d04950b8611982e0910b105490c4427882a109a212c4150849108e20a842289c710cc2714455885e115226fc43309bd139e21984e689c310cc27045538b52154a40ac8851029220e442888290eb221443a486b910a21aa42dc88510b507a646981e8905b234c416487991a622f2412c8d31049003e43c800e908721e4421481390f2204a431c87910c51ffe46487fe918f232446348a39192228a408c8c9102122b646488ac900723c440148ef91e223ba07cc90701f122ce48388b29127241c44948f9922e245245cc917117121be48b886e91b3247c46c4805923e201245bc91f116d22c648f88b090db247c4364865923e2192476c8ed11f1231647688c4918723fc461489991fe2262406c8ff1019227e488889e906f243c41b47f5921e1fd2452c90f11491ebe49287ae91c324a43d748df92421eba46ec9270f5d236e49187ae91b324743d745d391ba174a46bc8db0ba520e646c85d2906f235c2e9483591c2174a419c8df0ba507a641b81e8905f20d40f44815907207a2403c83303d1201641781e881f3205407c405b900a016a401c80700b5003e401800e8fff1ffc00747fb8ff6003a3fcc7f9001d1fd63fa800ea6af129c24c529f845a17f494f43c5882e0f121e3c417078d15462d485508a4316ac29045238b56148a240c43109011216218848488ff10c423f44e5886613922dec5a70b794d3611c934ca68b08749a2533b883a4cea92bc5b124ad4c6611b9318a64708e49915313883a4c4a962c63725894ace3f292b2a5f3199497c52c78d964b1a939c42d24e54a163009284a4e308ec93852b1882e4ac2046c23501194aae21a92aa849b011412642c388420b0a127c235049d12fe2da84be853f08e414f42a384720a8a150c2390541111e21a84468ac716c42b1449b8872126a24ac4390929124e21c8492a46308ec91844b98b6a12e225bc5b5096d12f62da84bc86e7107c1b94377883e0dda1bcc41f06f10f9620e83e487bf10741ef43dd883a0f7213cc23704f109d611b827484f708dc13d42a584720a92919c23924650bb611d82ec85e308ec17844f1887613c2139c23704e5118621b84608a5b16cc2964371883e0dc21bac41f06e90bd611d82f485df08ec17742f384760bca153c239054d118e21b846288bf10dc22f445b886e116a22ec43708b9125e21c8496893310e424c53498d2248d22b5c5b10ad5159e2d885668acb16c42b245698b6215a2912c4392449170e2d785c2a60710dc9a445ef8472)) (q (ReplayFast.packedGroup 6 0x2d641968e1b0d7213dc71a477b8d0e39141a38ddb16b20bdc157803904962104446881d107622943b9811b0a0e0abc3b983471bb600e471c85732502139471384ff1c691a1e1a38ddb16b20bdc1578039049620fc4768841103a1dcc20f82cf0d0e2f02167c6b3059e386a3b9c0f301e238d41ac8e1a8d0f2d6417b86d7068e376c01c81190d0e0e3c70f4687868e376c01c8b5905ee107c36b81190e46058c1da4359883a107c085c10b0d960bd21a2c043088d0b3e20e841f0d5e1ac417a810b1c690abe6d48e41068e376c5ac82af068a39143028359059e35ca1accb59068a391420e876f0efa10340e88e38855f0abc70d841d083e03fc17a86af068e376c5ac83331c8a18141928e2305ee39043bf83590ffa20fa1acce41068e376c72286051c462d6417b92a1048a524c69442cf9c620d1c6ed8b5905ee4df2157ce23068e376c5ac82f71a161074209841f084239043008d73006a4a1441d883d24922394718867b291a19dc96f87730ef6385c34f8e45059e0cfc06c8e1f0d0e312c6108359055d38c632f8e311c2d2d9693280ac8d0f0d1c6ed8b5905ee18049428e31108220f440888e501660fcc33d42af8d0e0abc470c85b11c12186150829f0bae004c12843479ae62d641a383411b5200cc1948e1b06863914a4b8e1f05ee2d9443092ef167d2d965ac83431c8a180ca4c43479ae6525c70f8b59083a07c40fc841f1c462d941a38da903a606ec5678ad115a60e241f68bdb0dda2b8a5b2cd731c46525c70f81f103f2107c5b28da903a606ec5678ad3070a2aea5b2ce45292e387c5ac87b90f8e01149218e3d0ea21c9c20e8bdb16ca04b45324b65883e2d92a4bcb59066a0cf4191833b1c46391470d8da91ae6525ca4cd2e91c4d525e0dd842d1192206c44592fb1c81218635980f1292e0b7c43092d3103a23d408c83a10dad525e1c4838729294bbe35980f1292e0b7c43092d3103a23d49778118a92f0e2c1c6949582324d2c36b54939c46387c72287c10f72107c72087970efe31541c581831515524636082eea91f024c0584e31883a108432b865d054e029c718548d8776522e32f922ca4cb203441e48d38232499446954898072521e08c9265049152162858750a9071494a40c62b08c151be35c80f709c551aea378248a8d323b436b4b59a8d6386ca348b58a8f3092ca37c6d728db23b441f546ba8d6376c20f842116b20c1c17d8da91c3e0eb40c092c1058d2d6620f8b59175151ae9f594811c364bdc713947916b2107c722946d1b5251ac01d946f184e1acc16f886125a6207447a81190dae058c1d083ad1c3d520620e841f28ff0bbc17685d928fb005412a546fa8d20c2c70d546d9c8a107420f9411008a51bc70d825505fe183470f946d075d51e6a3e8e450c0a180ca3c547da8fe51f46ed547f8be6093aa3ec6070a16389aa3dc6011c8151e66ed92f71c4d51ce35986d6a8e31ab4164546b883a107c07580f105da386a5acc41f28f20eb41bd94731bb651c4a35874f031a14e471e8d29051a11bc5ac870d029a513445ac8b50a4551e6a358e1f28ea14fca385475a8ea0e141c58a6aa8eb290c1c38b52a8e751c4a3581ff03e251d496786111b5209540208d290e8e51cc70f5475a8e2107ca3a94778a7e0eb2a3ad46b28de36a4a3881ff0f7207c43e38e1f0ea2183412a80411a5251ce0c7816714860e145355471a8d6107c5dd83af1c3e0e241c68b52a8df391420f804504aa183471e946d17760ebc3938e1ea8db1ee420f87c728da1d42a35d4691c36107420f946b1bb60bec18383090602387c6d48e451c460eb41d7812f0dd6102aa35d4691c36107ca358e4506160bfc6d48e1f28db06141d6546ba8d2386c20f92cf1b520bf470f8747075d492e020924aa8d3107420f82ef05da50442ec86c1002a36a412a8e45063e376aa33c41f084251960308272a8c70fdc4884417882e1d5c46c546190ca21eaa2fd3b3048d288e51184cf09822852511ca23098a3342362c6c90d8951763f89364a8b71b8c37a92fea8b30284250545784420762a2ac1ad0ed6159a0cfc0c5018e009a0cec19f033a514e040807f004d4fa611387eb27d151460c987570789513e38e8378a89b1c340a6835ea897051c3828520a89313dc2964ce3899a338a58ec4cd09822c72a23c86d278d51161c781450e0e0d7a9d0c90103260fcc3ab93a0a887478c81481bd21355106a1f8c130ae22b8aa1fc56f0aea2b6a5cbc63f172d50f60af852ca87715bc51f5391842e05b25e3c217272104260a28147178d04160848105040d50e609d81d2a86f06841ff81d2a86b08541fb87d90726109aa19c41d0342081a2c1c5830b8550c60d083e2a7b7167422184a6a77301dc9ed41278b3a4ee4093802699c71304671542f8d3a035425e542da69e1b4aa15c86f10f950a666484cd19894c1e2019306a6e308749b853a190da0f1a516c7592741287650e8a2d098a337a50ec4cf09822872a13c37d13e550960fb934d07c5194e32985d50ca9508e2eb80132843126c252541f829a1c340f4886906b950760918133004d506e45584e4a82b50540d382eca83301dc0b6541583ba505417754178cda0a92a0ac6c90acd049e0ce812703a9504e0a381e8a82303fc176486b90d62382a07c4e90f76159aa06c43b08721592a05c1a103ad502600e813ea80f) (q (ReplayFast.packedGroup 6 0x3e441dc948a8d6b010c01480471eb203cc0248f731fda1ad4a74454b8086152c7f64d5fa5aa1942489c09501e606f42a3811b102e493c45284850fab173c272454b812a010c0238f5901e601247b9844500520054008860129ae152c05886b5837a14147f346858c9e19542f0862705e60f3496a454b8cba180404a822d1abe358c219880b1026204492788eb1082531424286770cf652fc2a3854b0d3e1f5434292fd1fd6193c489861711b21ad44194c23812a197461154f185e60ee41e4948b1f2153be17994ed8bce0a92417c803105d53ae1e485eea9d3499c94254e78d6203cc0de854724de13944528816a9cb03cc7b48f6d012a06f42a384e5115e22a44098899118602ac24094e3899215e2976c5fd05ee0c2c7af82f307720f247ae823125d916e62dc8922925312a4255845f1ecd16e63be81bd0bfa1ac407988e311d2239c452881d1022231c47684e324de0454494857b0da60c5c07185b924c1538630286510e461b4c47b88e50b8e1a7c32754df88c23d32a6ec7c30d594a2e94594c696b3181418d8b590495536e18e81bb24dd53663af8562a97f17ec1258247060e0c4c1408f9d1f5e3e0c1b094bf0bc209e2a6bc3190376499c12554d5863e08b40de926f103620fc47854d38cde1262a68c0e10165533e04a80aca99b062c0bc8206a99721ac1af54c98cba531e3518676a98b025432e8482a9870c8417983b90792522c7a152ed8cbe4bb4a4554ad863a52b40dd88fb103a49baa60c36104f11fe642387f8a97f0bdc18982f106c23ebaa5ec81f02314bce9799284a9771eec3d994b98dee1e5aa5bc71f287952d601e824a9d8300d40178f309aef03dc18082e11d82092a6aac0bb083e0a0413f83ad075e06043a28d549acf35b46c284131aee359c18389858c0e00f44c2824aa967109ca58cc750e5526164c28840a95f1814359824905be3b06969883a9a7f02ec13e828104fe39ec7608d071a7d4f8e10793e2854f03dc35c84e484cb02ec117841d0842099413188350fea195c04782a6a94f0024170547f87da2eb263ac88312192bf663a8c770ae22bf2998c8ed11cd218e1708863106921de96988769b371f7c215409787f22f72029c22f012e014c0074d958a8e13926bfc1830115104e2098d7f1ad936363fa88169aff107420f947f294e0ca46cd93311b2a0d646c28d6705ee36346bf94ad11f6223493954a79b42107420f86c106620bbaa51c84504d54cc620e841f065e50426cacd950c0636126cac4131b2a36842ff841d083e1b0417783311c1536561698ded1c5a0cc476644138826181c3008ec69af74a0493d86768827529c6b384131b0a528c05d803d04fa0c4c1248841107e23b440e8359083e36546c680f30232058c6bd8da10d624cc436b4d7b82c6107c3a1891488273614a5394a30825341e20f818d0e9e0ed2209cd67017600f41ac822f1a0e36346bd94af1b420c7c20988f0a95f107420f86c1064e0bba209c6b101e610cc05d822f082620ec420883f114a207447684e309ca49bc08c86d70db21c140a387550ae6065410587d30e5e4984485804f10f207a43fa80990aa552b6358884aa94f529c6c254ab84ca0a5c41b54a98cbe19d2a53c41f083a504419282f7017600f4a5388fd1086092413e8d7aa94f107c20e941106560bdc72286af245636846bf86d90f0214246c854a58e4e1b5aa51c4711b09528632f8922a93f151c2424687a53219da05dc7cb0f7202ec343549d816215cc07e549b8956120aa4cc09310822044947549791d2524e4088e26a91b150c35887230dad51ee04980951c9a388c75854758cca4bb497c5471871e0e845e052ef80220942950c421058d391620e841f1c8303fc17a4e3da4b605a271cc6f30ea12d46a3a8b509c6b1d443938bba9c630bbc17685e1003a09ea716c41d083e3b34a488e649c4f024c0564e23883a108470fc66f014e0a9a694cd2909c5312e32f88368177312c05d4e1b8022111a70bca971bb7316c1c3838f190d36a607986b109c535ce2d680c303d1234e078830711a534a645688409a171ffc4204c6b8a0a170a625c41f08424c2a610c0390626059c46940bb817636a4610850d1c4d308e41d8841107a493c40888e5090602b42658676984302ec6d4846508e638b49fa8d2896b3210440880b08ee714941a3c06308c10b3e04a928e855f025405840bb8ee6308c41d92d3107e23b45ac82f7068e376c01c8841103a046c08c82af0176308472240bb8176083c5ac82f7059e1b6436b83f90fb20e8471184271c3e21fc19088671c36511416f42af868e376c1578e390c0e181471385111c89308e1a38ddb00722d6417b947b04950abe1a38ddb045a308472288f11842391416783471bb618143b9803916b20bdc420883f103a23b41574c21868e376c01c8b5905ee142c7138607184221041254c21868e376c3038039130b223494042af82361b643b782ae8ef70fcc5e84687884251c205dc3471bb651ec05d42af836210740df840d1c4502ee1a38ddb055e00e45ac82f7049621043438e450ef620745ac82f7068e376c01c877302360464105822d1a161074209841f08421bcc37c8ca5130a31ac62a8c23288a064c0a2886903d202fc05d87fe8ef71a1c72283471bb62d6417b82af0072092c420881d0ee6046c3bd8c211c4606fc2838e389843) (ReplayFast.packedGroup 6 0x10cc478890f1076210441f88a5103a23b427284e324de1b6436b85a9028e06dc0d981bd0fa61d5438287891232246c45988790a46154c04a87ff00aa07a42828d4e81eb0ee415240b784ce152c302805b0d62110c0218049008e00a400980b71ac203d205bc2670a96181402d86b10886010c0238029002602dc7a3831501eb03d412540b78026011c021805b04ce152c30286b1088611140148017002a004421a80b7048e03d641d88a509ca151424c8f4f0a8e173205bcd1f1a3602dc2f886c9298209847a040b79a323474302822d0d6210cc2f0861701ea12647a780950caa0bdc190824b1e9220ec420883f114a1fd441b881111da139427186610cc61b6436b854d02961ddc3828b59015a23740dc80b703d1195630b85e11a3e346c11682f305e20ee41b2836128ea3d047a1828107ae3d5431392d50f9e1aac32a40f58d62151427288af114a214447a80f51ead099e2a58605045a016c3588443088a010c0238029002a004c008843301ee03cc7a282671076238c125824705ee0c6c18a8f491e8e1a1424b849924e23d5c38485e10c2e530c179884d0792235c32f8f428e13347c68d87091eaa0a04a608f408e13193c328869125a91c0e3a786508d0b181412583151e8e0c6c17b82471e9e3d5c7a48d1f1a36197433b869f0d0a190c7aa42678026011c021805b01e603dc7a280070a96110c00a9249108a493c452826705ee0c6c18a8f491e8e3d5ca6185e10e1212647a7865d0e051c2635884450086011c00a801109ae151426f851b08c23d342828f5328aa1df417694e106aa0d847aa8f410c3a0a0413642678d6218140148047008603cc125883f11da181436c8f570efa173207ac92529863d2202dc54b088a010c02480470052005432b80f500b603dc0798f451e7e3d3c133883b249e1c0e35a85cd8a0a3d4a133c6051a3e346c2f385df04ce0bdc18d831505e60bc47a48f47079a0d847a0824704c30a047aa86510c9e1aa496a405b8a9603d42f386570d62010c024804700520054008843300b63cfc7a7822d0c0a02542e6883b04ce0bdc6b0831b062a0bcc1788f491e8e0ee41e483611e863d04916824728ea213c13087fe8b9b177c32b8433114a20dc3fa84e30a36114ca6f4267a50a3d5a02dc54b01ea177c32b86b100860124008805b1ed202542e688a9113224a4241405b8a96016c18582330cae1ac401484330c0a535c133928529d24bcc41d883f036e4b4c452883711da0b8416f84e509c61b6436b8759029a0e3c2d4877502da1c24a23882084cf00a42a5804329aa14147f2405b90061c0c302831f0092010c02d82670bbe195c3588445086622bc47e883509c61b5c39189130c3a19447f449138022177c28d846100863f52401c7030092010c02d8267108623c23d7c2b525751c0e024804300b63dc235ac095293d1736021804909ca151c97e4267845a3dc202dc0f50bce1ac402180490052005421985fd295a016c11685cd1ed23d8c97686b480b717f432b86b10866016c133883680b7016c01485fd295a03d42f380430092005441d88f11ed23d747af8f6307920bcc17b86b592264bf2133c02901ea177c35880430092004421988a509c6146c23082670fea114c7b38fcf063e539c2828fd084cf02542268fce80b700a42fe94ad0cae1ac4219823104ce016c41b42678462195c41d88f104cd016e0498231249248b402d829881eb195c35880430092011c0148011086619bc40182d301ea3cfc7b88f5d01e617f41188093295a357c916829904ce016c41b42678092010c47194be80b710cc45287f509ca138c0a580bf04ce114c958886f00b503d640182d30022005401480470092010c22286b50cde195c3588433045a18143d7824b01e603d441d883f1a3a34647ab8f43249220dc476892525ba48b436c86d70d121d5c3e98703105f237c43783c49007010c023882f0f5e03dc0798f448f5f181400880150052011c0248043088a1ad4358866f049620fc47686d70db21f4c41e88e5045a195c219883b106e22942ef84e509c616a428d875508c2348449187090a0a3e2a384c709045a024c96e87f508361a240a580bf04ce114c40187ae9a433e3c7ea809308a61fd2417c011002a00a402380490086111435a866f0cae1ac46928f3f1a423dc47ae8f5f01e617f41188093247a0f046af8299105e2394a5fc92325fb14147b6482f81e61ac421988a91032235c3fd84e324de052c05f826708a606dc4174d5f8bbe195c219884f109a22b43ff88d709c6146c2298d5ea47b0b8491e948a8d6b1ad46b0cd6106120c2c79f4d619e8a0c7c7af46b585ee19bc2f385df0d6210cc17982f10772107435a8f3f1ee23d7407983170462024ca458f61109e0d8445687ff1eb6138c02c851b1abf11847b346b58cde19ac33385df0cae08b418f8605062a347c7ab8f431e8e522c1b0884d1e82235c30f8d5f1ea9152e2218445008601240238029002a004c0088f591ee635946b080f30a963f6c7f6860129ae3efc35a883b250a52fc17b830706263fac7ce8faf0d0a4bf42ef86670cd6357a97ecd611aca125c24c869124e24b5432885e10c520bcc35592ac8d6b010c01480471eb203cc0248f731fda1804a6b8fbf0a963f6c22180150026492445286b505ee0c1c7ce92fd0932151427286af29e14bf62f3866f05e6)))) (q (q (ReplayFast.packedGroup 6 0x493c35a8d9887c703047848f190a063b142d985b108764b1c73884f91b9a00ec078843f111e207c08a81bd1b3103060898eef018202546cc40c18906221c9278f1902263bbc32e84850a1237341f180c11df9003e2d985b52606117471f804d045e003a1f1c5031d8a00ec241888f103e16cc2d8843b258e13ec73883e31e3912be03192d689073c642818ec5087e00ec25740c19e32140c76280c1124a13644078d590906221c21f803b03063732241cf190a063b142ff81131dde197421885b30b6a493c24184ab1dbe4c0c0318e3f25ae08bc30b8836901f140c2398ec48a07142c78e84f51dfa1ac40898eef0a0a14342818f091b9a226c2a380f32835140e27a8efd0a163c740898eef1e321efc3db85af0b62141478487950a8e1df428184c119f1140e32e854708fd14062d985b50eed13f63fe888a87c703c418581188227147c72c81131dfa114c1f18dcd0a0213f42818ec51e123c743018d99006e4a0444488e529423c62229c5b30b6216d424a84930046179c27843e39e323664019851f1cb2024c2d985b10872044c77e92c71ce203c41f18ec5093a3c240de80b1101e206c08a43e39b3200cc2d985b10872044c77e92c71ce203c42da842d07c6126c01184f10d7e3c7497d830b081752f444743e38bfe10b428f8e590cbe366401980930b6616c421c81131dfa4b1c73880f1046224942ef85e709e2007497d87f725ae221c4478edf0fea207c229811905b220da089cd990a3e03040898dcd1e32102c40c8f0914fa39643df85af03f616c409a812f15723a8c1f1878303822bf457683e916112ae609781350cbe4b3c78e892311c64924a458ab38772103a53ec1131b9a20647a1840a9033044c257c5091b99102e06081131b9a38242058ea31e321efc3db8135025e12bc28a8f090f361e0c0e08ae2895f3a8c78c87bf0f6e3c743cb831b0efe2ef2205c0c1022637340978f190c02147c72c865f095e202c4098811249223ac420948b0cf64a141dc840a8a3f16c42da851d814e19bc24d44af806a044c6e68e27095e03846ac44af83060302205c2f70ede102a0dbc6c105e5044e78c803301e6043c08981b71d8a142c08a88191186141478e87c90f6e07cc0fd85b51e1207543be857b0d5a2c720dbc03301e610cc53e92fa822706f478481130a0e3c72089c1bd1e1206c408981bd1e1206dc68d85051d8906de0dd8ea3037a3c24060849d1d8a3f3c93983170616223c7468e71102606346ac92e129d63962089c5af0b621dbc2d1849d1d8a3e2c2328ede818316bc7b3856d0182142428284f30a0e2acc6e68ec51dfa3c74079803b0d6249cc443888f114a207c27281190eaa0c5c08988ff117e22dc78c8d991106232c3ba81b728c616f454244ad8a3e147425784ad254d044e7b38505022611ec2504ab38a12141427985071b9a3b1477e8f1d007649cc0798a7c81830304089c7c90f6e16bc356811315262ab62638a94822716d454640c19ece141c08940bd817a03043fa41138b5e3d9c2cd8ab30b3a28fc10885b1155a3f5c6e68f19124a3c742fe8ab90e4614142798fd51d8a3bf4089843f09b250b255cc5af15663d9c2b6892515721c143ee85bd1faa233c18b89050e5d3f5e2848f669fab14142798ec51dfa00ec30180f30d6235ea7e7c5b30b6200ec3019273111e222c40f88ed02321b6407580f30d5e13c477e4f678b5e07cc0fd85b11e123d9c0dc81d50a1e3c2478e8fcf1fa31df478c4fcf94ce3d9e3df87b70f2a3d9c6e68f0903e607ec6cc81d5037a4dac51b4f8f8b6616c446e4f8b8b6616c42da845b08ba177c00d849a9ecf143c7aec7bf0f6e1e527aac3c9080d3d3e01e8f45a8be4a027a1c7bf0f6e362e96787949af704646bad34b0db1357e3cd83390f29353e09d81d4837306e46a78aa90aea2ab26a7c5710ae62aca52fca5f0ade299a690c50f1b99346e2d885b5092612546cc86570bbe006c78c92d71dbe10bc2ff927d25f50ac606182b09a331be43ca4cf1807a00ec704824d1b99334e2d985b10ade15d45904b59866a104253ed2eb0229288e2d785b50b66288a492c925125128e607986b1255124a62d985b5125213342608cd2925316bc2d985b519a2130c67849258f921edc356491ba77e1e1a080c10109e124661b083ac922716cc2d880eb01e603c46c78d790d9613c246ec43b258d214619a824e906b0c7c12448039b164c0c6ba478986824f3a3bbc06308b91c2638281470fbe0e84215887f104622cc482816d0d6f148c237872e8d0b1dac0d683e28cc70fe41f98a7c8cc31f643aa93c08cab19742e6c5ff1af5152e35b875705c1099e036938a84c3100498941b9947250ec51d414b8fd24a7205bc1eb2709016e3f793648053010c0248047002a004c26b84430a961ac402d80b71e7e03cc0a582f71ac20c747b185051eda06f40dc82f30d9200a47b48497093215142b384e503d6489445488c3259626cc26785788053012402180471e7e1414358802908f653920dccf6d09ae0f24a2a8f5d09323da42a3866509ca491435a414b8092010c0238f3f0052052c40e926f037a4bf20a5c04900863dc435888fb124e4bf205bc05b0a96099c05b814b063e18143588443008600a4009928529d220ec0de88a509ca151424c850518463f5a0a5c02904ce152c30280b729ae0c7c11686b10086) (ReplayFast.packedGroup 6 0x119c6df44d9886616cc2d886a32516302426c8c0e95fb344c0068c130b6216d424985df092a008c00d8013001e197c2fd8afd107a2394a634afd8cbe00d42fd8247250a2bf4145828105ee531c04988e311d249244088299291e0aa40d892bb027e34ac0c08e209827344c32f8035001e17ec60981b11a35304e689865f006a003c2fd8c131a37523c40988eb298d304e0068d131a36003c609865f0bf6531c47188eb2492210ca45928507720bdc2034c138f7e1edc2d785b11b321e6c7508d21183215c46094d99893a35662388e969a4316bc2d88573287e303268dc00f0f921edc3568d1b0d462b7a68dc65f0bf6531c47188eb2492210ca4583ef2509344e006851f1b5e147c01a8e5b001e142472b8d1b0bf61f243db86ad0d4634842e388eb1086344a690c5af0b6215cc2ba8cf49a3700d42fd851f0b6216d468d80350bf6344e123828b1a26392268dc841107a204447280b1011e126c32b94c69a2700d42fd824715fa0a0469688751c3133c62d785b1182a15c46074b19a5024fe4058454d8a0237da006c00d0a12153257ec5fb25252bb62fd824695b7011455cc341113929f619b8410936b187c30e898f9bba4c0c6fb48bf843a1f94984842a8a9b0034007854d0a0a119c6dd4801831a150a2a6c00d001e36fc2808d1f0a0a11d46dd400d801a02720bdc50108ea347a060c5b30b6a187c30e8dab260636fa04ec00f08d636fc28084771a3d0036286854d013a003c3df87b709f2003421685f9006e03040bd8ee91dea1ac49408887100220dc3ca84a51de61df44c748018b6616d430f861d1c664c0c769417b806e003c2fc809502f611d4400417b806e1ad40bd92809003003c2fc84f91a9a14049408ed7110e493ca4d40c189f20304774865d1e0103062a6809d001a003c060880108ea3522400c09d01821534006800f0a02119c76940c1813a197479085cf013a15340068037001e17e49408887114a151c27280eb249e0254240888b118a23b44478813100200fc0c180c10dae0bdc09f81b129c602aa060c1830b5e16cc0604801813a1534006800f0cba11d46ae400d89f2003c75a8ed11d7617dc3588943117e151c21886b5113620044558833001a13924a1c5b30b6a187c30e89259c564c0c75748bf8cba3b2a43ac03f030220660308088902b16cc2da8e4726063b9a080c5b30b6204022dcc0ff05e51536007850d08e23afa281c5b30b6a187c30e84fb9c764c0c76d409d8a1e37246e08dd3012a003c2fa865d09f6371427f8dbb006e4a04443888f1112493c40988e5013a121227dc65d08621ad4927888725f6142c6dd40db8d8203fc19982f2813b0254a4e400f801e141c06d84fb013a07cc0fd85b103aa2b6a27dc50f001d036e0078d211b32003c0de80da8333181ca5a4113802a4c6a06dc5071e11027604e8ec51b3200dc00784f70a0e143c77e8f091b9a151c0de8eef0a3e396478c80bda91e4fe421f409d8a16003a04cc6b11aea49ba007c00f1d8a3c7404c85011dbe36642d981f303f616c42da850509ea14347848efd1b9a07540de809d1dde151c58c844b164102762868dcd09ea3bf42828f0900de00cc28f8e591e32197c2dc4099801e3b146ac85051e12366410285af03e607ec2da850d1b9a07540de80e901c226d426089b6801f003c04c8cf11d19026604e81630f6e16bc2d987c506f6014e3a88542801f3c74301843d013a4a0444588ed017a014c26b86b10226043c07984fb0da61b5c18b81110a32003c3ba8f18801f4a0444388a509c6223c2b68755102610b406d859d0332140c7778d99013a051c4098d130b5e16942da8099012a250c58d87f508a2003c76f41998a9a066c777851f1cb23c643fb8d9881b715b43aa809d028e204c68985a51b32036c04c81990161036e2d785b51956112c76f8f8b001e02547774099842e16f446788cb104622dc402816d0aa6026406d80aa8aa3085c2a5c7dd0b7a4ccc39745038a3e3964a478d988227044c27dc723013a120e0b181b58b5e16cc2a141139b9a3c7402986b10c064a0444588ed0da63f442414053817a3c743019281111623b444392d3111e027468985b30b4a16c477e843b258e39c402984f91b99014e359881f0c0610b418588c901e21b6436b820b032a152c17082df0ae615441f98145117622fc4338875102a511402993c6817b3c743019281111623b4447881f110e4b4c216809d1a2616cc2d881131dfa10ec9638e7104661acc2798f0909f2373418588c901e21b5c10581b505be02f42ba86d8817b16bc2d985a50b6216d46748cd9029a512c05e88b3100d044e78e86032502221c45286b109ca03cc6e68113090714247844113813a3c743019281111623b435881131e310f8e1d192608227180c0b185af0b661df436980c18e46150a04ec1131dde3c6432e85031d8a030478483e31dfa151c407809d1e3a1ac42728009000612140bd843e813b0f8c77e80c11e12044c77785470a063b1478c880f054e39c42418dcd066613ec04e8e08901f197445488ab1132222c2428001087d13ee24192cf1b9902762418dcd0a063b140608f0907c63bf40898eef0a8e3c642ff865d007a10fc4438889249e22944728485054e02747388e590d8203fc17983c91d461e0c33d44838a063b140608f0907c63bf40898eef1e32197401d843f110e)) (q (ReplayFast.packedGroup 6 0x362c695863b0bc6200c625802d0b6616d44c786130092388440a850509ea373439281671a3626d49818e3b116a366419a8254936b3b6c74c88b5863a3a8a392c98f0bc6200c97b898f09ea373421a8e21102a26d431d85e31006312c6848d8b1a5600b417b8119102e207496988a511f6138c36b87271a360c8c39282df029a22d2710c50b131d308607080aa931f24946c584751a55200e2d985b5131d178e31d85e3100524962d985b51249178e6848d8b1a5600bc14685fb0b6616d471082491076210441f92d3114a20744768c21290e046c7198d1b02ca4c0c2f18725116a373423a84f51d5d22d635c82df09c6513438688b48bc716d42d993031b1634ac7c783611b9a178c23a8eaf0a1620544da86d909ca15cc2828eda9a1303cc0788d091b9a1b2c3924e339c5e10dc6c58d2b051a00bc2fd8249107e23b42d785b31842521c68d81630a861c8c3a38815136a1b5a710cd8b1a560bdc18f8313060e205468d87250e8e388423a850b1c5538861b083ae9b3316cc2da8d989b17362c3e487b70c761ab42d785b51c133054600c4c11801362e28086a31dc5348601c94d69a1316cc2d880eb01e613c46e649b58b6616c435886b31b9a4b1c39249438072236e18f82490c8a1b5a281c04104a103d69698233106e0b8432b80f4895f2e3c2608b8a818318ec30b861f0c3a03042818d2b095e250c625809d136a236c39283091c11236e31d86170c3e18742818d2b095e250c04e8d091a36236c7044d09895e38ca4a1c61f0c3a140c69580c105ee185c7178d09136a4dbc92585d9102a0c5c1858d1b12861c92684c30706261c947108d1a928738bc1b082f1003a5302401c00d10051c962d985b51a41140e28184751285140e30e861f0a06346c39288db818218ec18a83171ce1140e31d86190c2e362c30e861f0a061c9628588148a07030430e831d063e3a644da40c18c3a187c30b863b018211c44a18d8b1c5e172c69585030c33143404e45cb831a171602188188a07187430f8e59102a11c44a18d090c3618642e285cb0b4a00b428189b51a1e20ec420883f114a2074476872509ea3732392c0f309c6046427286d70db2051c392875511b5140e30e861f08e2250c27a8dcd0c3e187406084711286185c6c58e991cb220542e28ea30a0a140a74cce99066a4bda751c1bf0f020262687c28d049134262d985b51a1e4c0c6844e8da8da0922738cc4b136938ce7178e2180c2530270cc0390231366674c93031c49348673593031c39030630f861d1a3636647c780c11a5634840168dcd01e638626e6c5b30b6a38dc9818ed69a43348431d8cf09a43187c30e8d1b0f6e1f1431d88150ea21c9c5dd8dcd013a04d46904dcd8f6e1f1431d8751018216bc2d9810f263e150a060c7b70b5e16cc3e2863b1c66014c6cc8e210182142c4a18f8f0c3a140476b8dcd01e6187c30e85070a0639c408d81bd100539c62e28e5b9036222c9404e339b323e3c30e85011dae38840608dcd01e6187c68d81630232207447d8e33102a39662858471128538ce2e285cb294937366e68039136938860c18d209b9b18ec625803b25d2250a6ccc61f0c3a185c10087c506ea36640608dcd1c5e388401693191a8d388630f861d1b9a38bc10087c506ea185c98c8d990182187430f8d1b1b9a39ac0788d2b1c33059c30e861f0b8a172c23a81191286207428588fb294a20526e6c6171b15366630f861d1a42060c23b8d2a9b1716cc2da845a9a5716cc2da8d47260634aa690c50f0c761edc2d785b30f8a014a68dc5b30b6a3a049818e20900716cc2da88029a270a041468d2a936b16cc2da89b499e3143c04e424d8a120932625c24d001a2ae62848d6a89b308c42fa8c4a849b1efc3db809d1b160274006824d1b26367c3be92cf1b49093604e800d1b26011455c87b70f8a0114926824d0ea2003c2d781f303f616c46d28d7d03b21c9c6808cfb0ae22cd2229c169054f2094213417b866a2272006c00d0a3e003c26c85f5054e03046d782310cbe05ec27985070a0a37146ec8dbb086637320bdc2a7001a147c6d784d9001e372406085f508a63764285817b1b75114e32f823119e21df46dd84f51b8a10cc68d42a789b2114c0068d13001e147c6f085091c0a0a9c2868df0854f197c04985f5085a00dc6788e1509f237fc97d87f7110e223c44483b9114a204c47280db016219ec6f18573054d344e00684d90a12143400785f50a3e344c6908e571ca210b427c8e5325f6222c4768d990d621b4a6ccc51f259e397a369c77d0da53486286800f09f234846cc850f1da13666007850d09f2348470c85f51b321abc2878f050d721fdc73a83b901fe0cbc1794e19801e187c30e8e098a1e20526ccc42d0cbe08c46cc4d218cbe08c42fa8d21085a33c42818ef91b9b1ac46ccd2f525f5348632f82310bea3aec4a18d211d7d344e286800f0bea147c27c850f1a26394475d89431d7e3b44118865f1a4310cc3be8d1b8d624a22689c7230b5e16cc23384751f16150c0c18d4699e310b4a50927b25f5136600784d90019304e35886d695fb14242534453801a003c22984d99ba63e2c77184670a1a3b2a229cd13001e17ec116865f15fa03042298dc5001e1f243db86ad09b1114e57e800d001e1f243db81f303f6114c0bd8dbb093a37240ea86a30d5a33c456f417b82f6) (q (ReplayFast.packedGroup 6 0x165c9b244538726114aab1c3fb15a554a6ab1952888a7085422954f3867a1e5a229c11107ea114a365d4f3120110ee11d843b0d9617c249bc935126e17c2ab4c2e706e9559e1c480aeaacb0b9c9d255638e0a22c4480872e8e6318fc3228b4a8e5b1cc43d0872caac3068c0ea555f842226c24ebc4c113ad557604f82a2aab71304658524d828a4932aacc14721c5555e2608a8caaab1674253555389822de2aa5d54b0a8555465fa84c117dd553e27a852ca3e70fe456e4fd39fa647f423591f2aa9b1d5c435554b89d252daaa4ce3d0e55551e2628beeaa870b8c93a54db82be0de296bc5b725ad414e7b390532a8644ca6b0cd6129b5551603184b8aa870c2c18f90e6aa831194887486b88321c34435944caa7f0b8c1a8553d83d6159aa9dc2211df954e60a39529252b4a540b655378aea0fe444255358b3e1e62a99c4c317dd54c62618bfeaa53051ca94552f85c60982a96c2e304c254ae0fa8378aa53112ca93c7050a4554960a28168a0a73d9c82b4fcf9f9e414aa91c4050f31548601e9280991b130c646551f8e0e0e3c397551d8df61852a8dc6fb08821852153c21502220fd4153816aaa33041c1035517898613345ff55158e0e051492f51cd8f061dfc8e6551387ea2212a88c7dd2a1f05b492d872aaa1b057c1bb550b899a276aa84c03d0491528ea51883aa98f041ca6355078b3a4d72a82c03524ca389aa81c035000249969328246a96b1d3ca5a54b98e9e194a6b0c23d1ac23d641838f9c83c30f241a7416f8f7a1ed4a5c416b82de07840b5550183ca070aa7fc31f130953f6433835ca9f71c8c32944a58b3a1292a7cc3c9081953de2a184f30a5953d64f7838313c953ce432944ca9e31f7c87154e98ada129aa73c3a3150d4ebe0348278a1c708549d75053a23e414c18590e2a9cb0cd494354e38b161e52a70c1ad07c9326e03692ba991f323c2608c9aa9bf0ce49b6c747076d4976383925d26d9536e6b08f72a8c31f7c10a9460a9af0854a6ac42729a331d439754878f7a1ed4a43440f835a068c20754c980d614a423054c787960bcaa61c82310ce24141ae816906161caaa60c7bd0f6a16543ca54bf8fa61b4439554bd8026006c04452a78e0e051495354b58e8e1852a57c06100be0de2a56c393167d5276877949d1ec1529693d843ea93f054c9d2832b031d5186a229461084d527623490f0a9372404486886511060d7c0f08426a68b0f3c15252b581fe0bc207dc0fb027d22169a292b51109521e2c88794a8eb0ddc59d40b3820a13c2057c7070e5d00060598001015d519e031930ca8bf023c05654518da20e548d743f187e20fdc1f48bdc87e32f441f88bec9b1b363408d544b82060bc2a23cabb287b08840e9543b80c6117aa16c5ef0941507e35980f105c1506e01b8654a807046c00480b0a7f303c471953e7969e2aec1fc8b3e9aef1ae46bb53cf806a53a2979c03525e54f1e2d5941ea78316849f353bf8bee52929dcc60129911b4e2fe86d2a71f00ec940538b861252ba9c2c5fd29594e0601594d0a6df17d4a6348d38072234a9b6c213277129e6a338a789e33041c78c499984222662687c5fb1a1d355601a8246916b00e445a414b883a052a19fc33f1aa94dae01994daa69700dc94053338bfe03f26b9c41b1ae54c6e2cd936c84a708d41294ef38e3e3bca760c03d1d814bee1f994508b07088c2c152a3841e4e3a71fc58d2701260e21692fa91e308b447848858fca22124c0c04124850936087824c928f032c951493f900638fa49ec93f127a26041f58946927b0fb41fc893c927f25fc4c183f3127d4436235847122194c264b584c112e14bf611d8239081210440d083e4a5db005c00c9336a5af2de42648b7e8533024c32f8298a58f18243a19338a53b189c31487ce8f5f18b43d752938c160d12945c58925150d76383835ca51713a4938c1a30acd285e50b84cf098a336250bca290982285a933c313062e3dca926c07b07164e4266ec7c30f7a1b3499b4a2b80d6117250dc1f503da075250cca1b143213142688cdc9433286c50c84c31455492e333849a9437133c26684c114354916317845ea47b019c1035201a40228342628caaa403133c2608a06a0eb41d426784cd141d41d650684d119853f5e2628c8c9f83131462e4f438442031c1034f1d9e863f0478e846b1f913f067e08f4388e63d0a7e0cf1d1f813f561d382749fa7119423892009fa3187c1354fcf9f9e0c2418390ae9f9f41d418f91969ecf3d9c8cf831f20f53d9e184830721813d0e23b846d23dd3c7623884651fa53a2e05d828104fa3a2a78cc1fb03f23c2636282f29dfb16d406582069deb08540b44ef389ee50f24ccc5710b79230e1078219042a2662454c8c311513bbe34a85f09dd315fc24394070ad3170c0f581ef0ad21ef49294edf814a156c24c4ed38f6a1ef43ca4ec5844a247ca2985b128053a8e11092ca9d3308440e14e7180720c7c04c4e599dea147c72f4e338d660b7a710c31f0616378a54cc56f153136560798d949b9b22942714d9981e603c47364d8b8b6616c435f84f09a571b0437e4d1b8072499c1244d099ae206f470249b58c220d0c127498f91622402492c611067a093a45ac3130491205619c83b68fab0f2420746b58a8e1f5435a480388d6178a392c6110a05178e2f185f7102a17e428589248bc7) (ReplayFast.packedGroup 6 0xe2c5424a8798a20e2c5434c8fa27e3e7c13f90ec8dcb55c464794f32bf2575497487c30dca5764164957d05520364b0f9623292658be7d584711f4157e6313860d0c9d1b9664792590ada176c11a82c90d3a57e43724c8faae21ef43da9631191e1bb43cb879507ce58ba647cc8f0ca657647ad55f987ce57e2b18c2c90d3a12ba68cc7bd0f6a3462647d571191e1ef43da86ed0f2e0f9c6af962f8ada0b2434e8c8d264a54c460a562d864e0de2b15cbdf070a2f0a5afca4916da0e1c5af5493ac5600acb1682992926213ab16d137050e45bab15d013050e4092b14cb3f169a0e2459d562797062db41c48b5eac4b2cfc52083a11699588e7d691b708ea473aabec2b905913e067c090f92afa3dc27c0d6232afa09f47c056239f5a09fc8a5557d85120a0c86954f38f7a1ed419a94f2985b4b846168298991f57643e1957d191d582eb059161226209fc7f4560bac163dc41408f80ac170a34b05557d99fa0c841648379019258741da48f3aafa2f9a353c8f30d4d588606480e8ac3f33f4164837701922454b0ec22501d12e4664e838d189d2d8e5b88b6307122e42b0dc07b02d912be25784c3099a2e22384c2150e11573eae78be8ac333df47b682811fc5585e806827f20295856144827f2299584e14190d4a55301649544f279e4e0a0479c5611a01a0a1c801560fa2560a1c867560d812606f4055512194922e0c1d08b6ca19b448414390ccac17434c1439130ac0b013c02890caa1a30e7c1c68bc0a18b0d4c1b083509eb743147bf8f6f1eb60a147b04f7fa1a20a2c13e8f7ea1a358147d550c5a18a0a3c141828921a143168a490c5050e43da8a4c28d04fe4522b04c6312575581e31882bd257558161408f74ac071acc36c560186ee2452affc6b10db157f6afe8fbb1ec60a047bb55fdabfa441c14390c6abfb09fc1469150abf3323499295f909862e22647c7bd191d57ee4c484cd131957e65c7932516e5562e37283212b1557de37283210e9e562e19a958b0c2a4bfaafac3b50642536a5bcc4c316f1576615e82c89f1b19143218cc89f1357647c484711f19576623b95d8abe757cc7dd84711f6157ce23b95f188e6475aa7ac23b29e957be01b93d78cbe024c9eb80acabdb17fc88855eb8f7a1ed4abcc6f92af11b963de87b50f2e05bc37255a38dee185251dca3b2b4549663de87b524b1357e3de87b51abd57a664284cd1905579e58984c31615579642982b0abc704d4990554faa9e150aad5c47108d646c2ad1d5ab2b4557861f58bd2ab8b1f7cae2842aabbf1c14a6a55cfab9e2b7a647c7b52b11323664784cd1919562e3de87c32b1557763f1842aabb70e241d08a7290ef10143de87b510ed57662399174abaf04ec1a9557daafa2b72353c7e30d4d57563da87c32ba71bb43a855d1890e12e2ae7c3eb17b155f61f58bd6aa334cecabe931299fb07b40fe80e898ef18fc3534a3bab5608541078a3a95ef31dc1f683f915ed31de63b83eb165d13ae275854299c7546417a46e58dca4bfa63dcce319fa130c66f4afb98f60fb41fc8afa98f72cd41f58c7aab9b26bc50255cb8b0e1e52ae4c1a326b9571e2ca84a6ab8b31d439655c3940a0fec4f255c180b209b2adfc13b03b549b609d957293eb1f4c93649af935e26c41f989f4ab6b1f7cada49af87da0fe44d755bd842a082c4d84b018ade2c02a7ad519004d509e7d784692371278e4f194f51405278ea1383950712278aa13d427177556ee096931493db1c1c1c494d4935b27b41fb83f9135927b64dc83f513d956e610795b8943f130450f4fd79fae2802adcc3f529a94e8e3de87b52745555eaab8a92ab6f083ca6a55b58fa6327aad9c4cd09862a72a8cc7cb0f92040ca8c44278fbe109a632cb0318ca0fcc64f554d8b565532ad8c7970a0e1e6aad7c6c105e156b606584b8a9ab1f7ca6a413f9e8604faa6bc7df29ad56ae10e8211042e28d2ad4c1bd2a05569e01182f2ab4b18bc22d4c6786064612582cca3160a0fcc6334c99a35e4204185917a96132c242b88c98ab472a141058b02ab43321464184c718f9567e37a8ed2a8a30fdca2852d7a5ae270aacec0110026035a4e2c9c909822712acdc669054556660518206a4b31e541a1879a829b053492c426185c609840fa8374aa471be4a9155979906130463e55958a0e13cc66e55938b2651722ccc59928b91ade1d086b6ab2305041bc52598ae2065492c558f8cd20a8271ec705028e38f4397558d80be0582ac5c6e50d99530e0a287072985562637c8796ab0f4c1c59e558587d22cf2ac1c6270c9d559626789d69f9f35842368fceaa270e94ab24911872a544a35bc1470e0a08543ef83f91222438c43f88b3120a1adaa9ac393177521de37c953487fb21dc1fe5581ab022b341f58baaa4c71f2c3de87c90f864cdc9318239047652c2ac0c3f507d22b42abfc37506e6056c95d557d83520a8aa7ec7bd0f6a55e2414c7d7022215d44144807a9fa201aabdc8cf0b7955e62cd8794a96355e41bc5435874250d436894b0a6ab4d542de557983ea0f92276c4ed090e158aaa4c1112a9155de0d083ff2aeb0b8c1f055738b3a076aab8c6f9290d540611b823b06e523363de87b50f2d20a610585bd119e233441188292a0205a2ab7c7bd0f6a10143cb53ef85c64fbaab6c6270c953bbe34c8eeeaad72b7c1fc8c1c8b2f))))) (q (q (q (ReplayFast.packedGroup 6 0xbbaa3cc60528f157662258cda8d8f112c58f46c38d8e1b0c3e75527866a023235dc6bd0d761f3a276c76309d94c9e3b083e493ef289c1f689f68187030c993470f8e221c3c2f84825873a2092a54c7050e5d50661d58652a44b0ea49cf4f1f83fa12f239ed4cf0e7a5312412c075272220949594e5d828e549a6e7c213283136b641295dc8f431e842154d6d8fce1e522a7c3a125651486345841b0b5221fc440887b116635cc46c854f0a4124764c080e881531fa434889471d4602a42d086ad094e18ac30583470a5714c432840a98d221fa435680cb128e3a8c03184370d22494c2da87e90d3e03643158347015235b429586090ca21c4c399891d25b21d7c012c025093135b601f808902e206742f492248a5708846d6852b03aa35b43ca4dada87a1e5c6b6c75d244914ae3c681cb0f9e14ac10340a993024a4c3b781b10f82388c6b695d90f2a1e5c0e88405015239746d6831f175d02a66b38035012602a4409881111d621046e795ed2951373e6e788f11e3d576630486eb0ca135b66ef8d6d1bda382c2ff95eeabab088407455bd8c0623243598d74854f0e4c15355b588b65694ad5c6330f9d568e94e864aa84f509c8e055978936128aacac23705854f2e9e5837880cf019c22e48e1843210a2159c5ad08361a2c47082b2ab17054c0c755898c7e1cbaab8c12f03ad55be043805d00c612f2ab4c2a50585544e22d947f88c2019c9294bab975651fc5de550d80c6021aa68d4d1085524863228920a9e71bac3a8540d8dd64f662cf879ca7771ef43d886aca70b1be43ce53738c92191c95f485582a60eda1e3c3b706e9077e42a885310de21ec1e381df26e50476401800e822f047400181169a1718ac3274c659a16090a55ec3ed157929d61ce838514e92da655f8b7707e62da2599c3ed16652bde57b8c64a5eb2c0c64f8573192d49660a88ec4a38f0894096819d03a54716ad591b508ca46f2738c6051ce145c60199384a2431f74ada4d55842656f2687c7192ad1338e0178d0e993718046aa48778e32544a431c71f2a191bde31b8c9a895b16b4256467f8466218a332c42127b11876a0693ba8bd71be41a945db8d3a1a441644019aae2006213bc39d17bd05beb13816f0cca321a0b7c385073e316a00cc67f01ce039400c87c304ee060c03f9607273e05bc31389810d524484327416f8f8609dc00c867f01ce01fcb03939f0f9603943e48177040e02043b795d50bd608d492c92e904a2176c76285d50be6175c37b816f07ce1004af5856d0306036429984f3068e21dc05280a30c3921de06c82a509321876ac488770c3919961c68c4c8c3b199430e45eb8f8609dc00c867f01ce01fcb03939f0306039489085eb2bd60d122f5c0190cfe039407387c304ee01fcb03939f030657543e587c902ee081c04087bd0f6a1be43cb87950bd60f9c2b680a5094214ccac4956f10ef589cacb93252c1d1996ad586648bd71ef43da85ea84ef09dc35482c90d3a57ac90f42778f6a1ef437c87950ada1e5c1f3867f01ce0064aea82772bd655ba318d62b168117ae3cb834f0802338c2f594f48583195c15242778f7a1f243da87c3297a4bb448a854304c254340af88770c6209dc9cc82c10a5a13a40d751218bb21bdc1a9834f0802338a010d12122e200846435171873e0e8c5404665a36a17fc812916f2bde46d230ed171237e42348e991c7239e46dc8e28231085e187493986b10cca4bd28a6c7dd0b79451e142828b219d3f568a6828121f5357e8a391c9050243d2010c39d152d006637c8fd50cfe0eac3de87b50f2e0c84a798d5f00321d3c01052ed802a00740444021ab5a1ef43e1850509e6568c366959525da00840444fd58cfe1ef43da8797031a0064349867f229e3f52ab7cbf5110a2f7a7eac7c32ae23f5200cc6f9003214146af45578c4e182c3274019859219fc0c694b92ae219fca5e95d901ce1ef43da87971abe1f0c7ea85570112005c00c84f32b15155e3de87b50f2e1004ab78d5f0f961f24010801f003a4abcafb8557035d58b614895e1909221faaabcbdf2bc22b5290fd557243e1304656562381460f5408381aeab5b005c00f8088a48b018c92255898d320d1cad65557a43e330aaa9c46508e24772a49c16d104a108a8a9c62f096250ea8a7c0612c113f56afa85429a3347ac8a98281221530968a790fd0502475a5b8c50906a11b960de811b001202aa33fc6e526c61b94354867f1a321a4c348868f19fa2dc409a933c96e315b4aea87bd0f6a1f0c37c94f70a861e5caf582772a1a0f9c48a8b712aae565c45f8c2518ae331412c946096e3554c5bf467f8dca4d8c7ea8185016e58d437286931faa0dec6af856d074a0eac34887bd0f6a19fcb118b7107ce56225b8cb712c7215b410788bf182e2f2432289ec96e315b45b8820f2c593f5637c956f14761be41bd86e50d261a443de87b519fa357c3cb83e71faa524cb18963997ce58de2608be096e32dc42608b6eac6315b4b184fd58d261a3c3e182771faa53dab1ac405287958ce40988eb0b8d58c633f962da64a108c43d885316922ffc5d18bc901860964159562395ba22fc5695493874e1ef43da87c329260de41908796ac3f0c8c1bc561984524b2a5c8cb912c1f0e141cf8c62aafb5864b07828d04fe4572a49d62d0769314631882748d4f1a9caee4a85989e) (ReplayFast.packedGroup 6 0x169c2d489950be234342d485a50b4e2e3432885390e921d3c55486c51cfa49d41c58c608a57115424080f5005204fc0fb80a50932126c24e8ec30e2e1a4425e84570a551c5e6859583097915e63d581e303ce1e9492f44b18f8612c4296445589e6142422a44e78a5212cc1034455832e180c240871708aa0604455888b24e64a0401b8d6888ab03d42408579032e04fc6e19273111e210c4788dfd08aa10e411a848d0b1e14cc29884e70d2211cc23f8d4b112f018c27044558b5a16a42d384548e2f16a42d3852f197915e601481971df615e46e545d188e6355a2bcc181115615de445927289cf192cab6848d0c5611fa240c5850a5e1202246c6290e2e17c2240c5a717e911fe78f94f681eb03d424684910b5a169c2978caa88ab14bc66c40f58b5a16a42d3852f19b2122465e402989ce11c46c384e7090200a423886a30b5a169c07a8eb308fe225c927889f11c613549dc88a91bdd041615a86f681eb139c0828481032e00a4238813f08ee350407a85031bdd03d6238845508e211dc6a080f50d4616b42d388f11082228cb2040f588e21a8c2fb8013007e36e418f88f1107620f4472936f24fe171c2e485cf0ba2393c3bf8e950bde0f2473380f101e9139e2828105820a00a435181970b5a169c273850d09ea371c77b86b10302229c452889f11ea1354222847701b23a249c98d5089cf11dc0cb85f700521a8c3be8577090216b42d384e711822314463889f11ce23ec26a867301b2173c9118e030086018c04284f5031a3a12082c481032e00a423886a30bee18ec2d585a71a1a3af42bb877d1d7222842928eb308ee35048a98105197632d465b87eb0d5912062408197005211c42358ead1db215dc6fa448188e211ac2828eac805300a42388ec8820b018c2d485a50b56169c29287730eee178424384b319d213c4082853d002a3492014c029032e16a42d38d9d11361204778849d1e1a143427a8dd11dfe06f42bc81809137065c44d88ab1b2d250e45688fa805304fc238847700523b2246dc18d09c1111618b93be8053111c1a28d150052380a09fc1970baa04fc30584451e2e11ac23b8ee11ab6010c46d4445888a182c27a8efb0aee141478348a18cba11fc9208672888b1a8c23b846b0baa250c2228e03114237d627a8ed49143018c1a385051bea139c46288a09c0713d46a54df58a4a3bda4a1c6130be637d428286b1030222bc452884311ea15dc4a1850d1b8d37d628284f51c0615dc6fe4dd78d2236f63f686ac9b47018c0444d97830213d477f4d6f8086543268ec03f0306021246dc063068e14cc04448a981b203846a088918082543209fc13f032d12062d685a9090104fe2f985d50b5216ac09f889108e611c42328d571dba0d1c2928efb0d62137c455888b250200dc6cb4891827e3b0c2358ead08ee35042ea83470a4a3ae429985f31b0e018c2708def006a1ac42d485ab09be22bc452884311ea236c9fa8db889c3010404444558a1236e20c0c6b10b5216ac26f413f9a3a3b243068def0be61384756846d1a8204fc41d8841107a224440888e51b0e11b46a085ad0b5600d40c08e27015a393c00284550c4a38a403087ae830316b42d584d10cee49fc2e48e4f08aa013402c87af1c5104fe764860d1bde34342ec85a51b0e23c401a92851b724a7c17b8309030600fc0c08e951cce4bb4045805f298e04fa2bbc5a90b561ac427388a909bd139e2d485a71bad138668e860d1bde15dc75c84e71b721384457884311e1139e68e85771d723b243068def1ade35046c3802f0d6216a42d580e11b4620ec42088a51022139c00480ac9b474a1464d8315061209fc73e8e67258a38a26b7cec90c1a37bc0318d870d6216a42d581811076229426f45779a3a3b2430685771bdd358e268927e830300fc94283151cfa060404445778be617542d485a709f214946dc834704ce0c7c01c8d411c5209fc27982491d7a21043be88c70aed347623984651a3a368a692c2290109347630685a90b4e35bc692803d1ac6352c27c8d1d24e6222c46284f31bae35426b1c5a90b56358a6b7c60d0b5216ac6b78df5007a36f476a8d638d62358c21f4dbd930a0c7c27c8dbc9baf1df42bb4d6f8c1a17541a385251ade37f401e85d5068e1494031843f111e210c47893111b8535be2f985a90b561ac426f88ab11164a044c1803d1add368e30685f30baa16a42d58ee11c1a356c1a3803d0a4a3bfc35892811ac74c7426f447f8b5a16a432e847e8d730a2c45a4481812a12020cbc1971bae1ae4767803b08e611c42328d631e363b943158063068e149478184e11156222c94085f30c0e384c02086510a72022235cc6b91b4522862d685a71142135406c80868d73065c6eb85a90b4e141427a8f131e0606f42708579915215e2270c5a90b5603cc27041978d72065ab20c4d501b25432403c7f125211ae635c8d6308ca4fd477246b988e6065e2868ece8137492404d829b032e1fd216fc6b905bd121632e84848ceb1dfc2fe867481db03bc07680f1100d58fe0208061010d58f620f87150f9d0f8e109807507c5534e05394d2abef01b4afb563b880a1e72b1ac6490c8e17c2b18c7f10d22170c0f784bca43b487413d5627837a0262b07c9bd00ee290aafbc63708bd4b6e96d824a933f01ec03c899ea82f0f44a0b55ef8bbe175c32855eb8d8a)) (q (ReplayFast.packedGroup 6 0x15a448488ef096a060401486cf0f5a1ea42d481e303ce1e942d3852b18ee33d2295c7e919f214ac64b456980521b3c3d587a50e5514ae3d889011206243443288f911061e141aed46307ce0fe41f68c45164e31cc913957705a60d7463044b588fe06043d685a903c616ac3f8852f192a33ac258863f0d4d12c601486cf0f56078c3d286a30e5111fe0c0847f0b5216ac2d38ce90fde33b223fc52f030200a42d485a70e7e33da229c18100521b3c360845308fe1fbc3f5852f0f661eac2d481e30f4a16ac6778c9519da12c4a5985ab0b5232541bd88c707124e9462f44b18b5216ac1f383f907da2c849138c7088ff169c22985a9030200a42d58ce90f561e9439f84b10a1611fa258c73f19ee1fa467c8c970a662aa4a1a86e7188911fe2d485a70b5633a401485d90bc21eac0f181e70f4a192c2e8806f0a6633dc3678aa92a1e1b9c1cd8c4488a700a435f81810f6a1ec41138487101e49c401485ab0dce11fc297853d08a62c3223fc5ab0b4e32d401486df0dce1b3c3d581e303ce1e942d38533086f2c445498c37198a0e6caa44227896e14ac9294197832e12f20c0c80f005211fc2588457086e089c2d385a9030226543d287ab096a265c36781e303ce142c2998531155233dc65e84890be2182437d85d1188a01bc1cd950e896b1b9c37186df0a66311467c8cf7155250d464b44b18b52169c113818108fe00a436787ab03c6079c3d28ef318c212c437386df0a66311467b8aa90706142c450950e8963089c23f81810b52169c2588437132a265c0148eef097a07f465e84890be21c6ca2444b18052183c304856a886f089c2d385a9030200a465e850b093d060623f843709d2060221bc47f044e121c25881f7096a503c21b44b1890e124423f82270052169c3b184b10f7a1af44c484390052169c2f8860f0c12229c66186fb0dde174461b8cc50a6601bc31f8a93073615e2258c47f0b4a13a42b381f503f212c43e78527097911fe2b482270b4e16ac2d48ce90052239c113847e91cf121c27b81808ad3089c2d385ab0b5215a46744227844e203e2838028844f14bc2e1822726ca00a436787ab0b52078c0f387a50b56203c5108c95154a14ec03b88e719d9203e2e1822703d64d9401486cf0f56078c0f387a50b563ba44078c7f151e01dc29d8cb911cf0e84a87480f80521b3c3d581e303ce1e942d589ff134a14ec27b8a2524ae51541d089f7101d231e2d485ab192a0e84552445383ce1e942d58c3518fe114c54748c1835a1dac1f048a98c560d1a453c6090d592286239846d1d59174645085d11d851ca62158c750e5110de065820303fa16943e788a7086e115c01485a71312139c30486ad20e9229e296855f096d228623884771a81226e1c7950e901f543c23b94d68ec71a6422b84bc8ad72284238846b1d59069e0d380268acb1a44ac1452b83ee12cc2b54455871e4972012c0250be1065e0fe852c8303158c2b287bd27f904fe611928480b706b49d5402988aa00a42d485a70ec6016c29985311135016e22a8763005216b42d3805b0a6614c454e88c119bd016e09f805b08aa1d8c2d3818124a612dc0fb84370a4a14ac2b285851311060609f805b0ec600a40cb85a90b4a1ed43de87cb0d2214c427495a30ac63bb477d850503023b0c4078f168ec716ac2d38455180d15a62c28cb488ab14ec29784550afa16a42d5858f1965115629785a90b5615a422a8cb28ad3016c3b194010ad11d8e02d93750a5e00a43d585ad03c616ac66a8c6d1916329c29e8a9b074253542bc83ed00ee335c9db8a148a5712dc929852508ae07dc2b584e78ec61d9c2f844818d22494a02dc4e70a5e139c02d85a7005214cc2988a93198a12045bf44e78b4e16ac273805b1969139e014805b01eb1eac0f187a50b5631fc29d853d1972229c547405b8b5a16ac463852b090e00a407a88e700b633542d38cd11916065c3d581e31152335c29e8a9b074253543bf8f0c80b716ac2d385ad19a2150402d8a9b142a01dc27348e78b56169c2d6852b090e231c66880f50052065c29d85ab0b5a169c6688c8b0f56078c66a853d11522a6c66b83a10f025352463c52f118e14ac24385ad0b4e14c466f48c78a5614bc01485a7090e16b42998a9d118312045c448a98fd64a5a295c0f508aa14bc29548a787425342450cedd08ca3b0a44fc603269514ae2d485a70a5603d422a80290a66226e55485a70b5233dc5c6848180f6120238bc0cb097914ae07a853108a9139e0458d5088ab00a42d485ab0b4e33a464a845519d651743f88a210b86089c55284e70a7633b2273c3a100ee15e222ac5ab0b52169c6748c950b5a333c01487ab03c61154676853d09a22a9451083a1276e53542bc8cef00de0fe47518b2088ab16a42d385ab19d2016c2688a2081eb16a42d585a701ea1154273858f19d1139e2d685ab0b4e15fc2438cd089030e8c2bc447f8b56169c65a445581ea16a42d585a7196a15f465940f5805204fc2d485a50b4e03d424084550a5611fc2498499002602842238ec31a1a1c5c25e84e70b8232f238bc5a90b4a169c3da87bd0d22568c29a8cbc88ff127422a80291d86120409f85ad0b52169c23f852f19b233d42688a2901961c5a23fc455093a120407a84390a5e00a4761813f0b5a16a42d3899519b21234348889b0c56191c299847e9137) (q (ReplayFast.packedGroup 6 0x3de07b82de89b71f0c8a7837689a7475c23591d488272fec1f68bd2867f181c2fd91b4866717fc2fc8603242d0b761cf94e685b72ad41ce8ca0827f00d409f42a18bbe175c326426b8bca1774326426584725652131c71506e9097e172837084b7182c315865084870124309844684071fe413541df8502234a085c2031bda107c269810b1b0a51ec01a825b1b6e077c7328e2d063e136c5d441df8176107c18381df04862ea212dc2031bda361401a947b0216134c05d841d083e504473281df04862ea418482fb1d9a39ec19f8b3a848708bc16d82d504b2098c4ac8c6483bf107c2108b9905aa2e6a085cd8505ee080c6f6810b250a3b1a085d47b083e090c5e084211736042c73282f709a6080c6f6841d107620f492788e504b603c46db825f1c9a17bc1508eb11d8e195c30094c526fa121433b82b107da1d540ef425f883e090c0858e6509a6080c6f680bb07763a4c19b8e7b04fa2cea12dc83b040637b401a947b083e090c4ae8421173602ec11787f504b62cea121c10b1cca0bdc26982031bda02ec21082db06ae39ec1218e93066e0ce46db8d671d9a00e4a3d88f11076097c4aa82591295097e05d822f08421fd4131825f166d090e26982dd05b6080c6f6841d08420eec72685ef05423ac47638d850cae10c43009285006a4df441d884307da09945cf410b85ee134c1018ded017608bc20e841f0842042c2098eb7006a10cc26e8db7064a0cac72283331cf63a4c35785e71d9a09f415086050486393441d883f11da13ec29594ab173d14ae1f683890da913ee17b841f17820fac1f68acf0daa04b4a388a5489bb107c17b84db1676080c69f8dec89b7080c6f68d3f083e10740858eb70866080c6f680bb082600d4a3d80f3045e1084121883b0fea098c59b44d389a602ec20e8421173a096459e44d3883e10745df42038f96080c3dc81f108420b24356891d058d12c601981bb016112463008687193511fe20e841f064a0bb222bc74326cd109e0a9841f0f9e109c9cf445182a6107c38f88630f9e109e1bc83a507b23c621aec65f0cf5089e9ea948e82930114921405588fe015475f40f98462024c3fa405580aa4ba4702409b845e4aa202cc5b30b6a06aa02ac05508fe3afa02bc81328bd015604d8d5300aa109c94984a30136354c6c9803500aa109c02185b528ce3b6c217822d0b5e16c423d851f1cae3c3c04986010cbe015c94280590d3e49fc47188e92492204414d80ad016203640c98a23010e285c02687590fea154c11382d70292136c07c88ba80b3147c72b8f0f0cbe18046c980930136354c01a8055084e182c2da94671db610bc11685af0b6616c43278a190bbe178430b862d01b2126c71d80ad0046016440584f112521fd441b84dd1df1015e04985af0b6a210441e881111ca02b493f80d90d3e286202acd9300aa3bac7878c9b107a239428f8e570cbe18042d785b50cee541426584d31711015622b8ebf00aa18142858f1480ab364c04d8d5308ae3afc2808edb00ae142c02a8f1480af14346e4405586ba00d4123883f11da210440e883b114a492404a842f045a34442d785a50b6a089c18f87ff1a42522408d86d928f2016402b80551d42082c0d98805106207a4465886f10d227d4a22938b1cde4bec7c792f91df2395c27183c908a231ba22bcd93006a181c1238841111a260c787409b9b26115c78a860509f63bac04d8035048e2104408851f25c2395a04dc51f1cae024c1ae8605092200d41168d110b6616942da827f1c764c0c76d842f01c212c40568f0f1016197c9eb9499186630b404d88370efe1dd43b8928505ae1a24311882e89ff0aa461644fb88f601bc10285af03e616d407484b58946480222bc457092316cc2da804f00a213ea22bcd93096a3bac28f8e570126124475f84ff1df210cc22b44b59b2610c404a84911d7e115e258822708ad12c601a822d0ff6203494644918b6616d423a8469001e06ac76d447f8b6a11c42328473001e3b6ca338d5288af145c6e44453a6964d3caff44378c0a3a34aff422781e603c41134427801e0a04401435d8d661ac4113ce6f1f1e3be20f3c6b109c9078ea51824683031bbc36f85f081eb0cb493a4029830203d401486cf0f5616b40f181e70f4a16ac297853d0a1614ec66a8c8b15360e84a87806f114217440d5c62b08b5069e0d581a683030d740c085ab0b4e16b407a8cd100521b3c3d581e303ce1e94afb82270a4a149c28385330a622a7466f84270ba201bca87837b071e218c62e44278b5a16a42d38cd9132626442d2862b09ce192c2b381f925e10d762d380f50b5a16ac66885330b4e03d42d685ab19a200a436787ab03c6079c3d28a9d06ba337c2858ef31142226c62e435d8b4e03d42d685ab0a623342113c50b0051060601486090c1e175407a856b2876174207ac35d030200a407a8507280d03d601481810e7e03d41ae84530f6a1ec43d987ab03c6079c3d285ab0b4e32d44c4898b0d9e13dc299928b044e065c21b849108ae1bec2f840f586ba3ba40c087f10fde16ac29780f5197218fc65b435d88fe0d74213852f0a7a231a213c5a70b5211fc1ae85ab19d214cc55483a317190d7625a847f030216a42d3852b06ba33e43f48c97096233d21aec47f0ad22434441890110ca12d40c087b10b52078c0f385a7192e0d74213452b88fe) (ReplayFast.packedGroup 6 0x8ec11c82d52676257c0c98417046e0dcc43e913b078624ec497896126e2220443d887910a6030c4b580cb1bea240c23d88ff12de4d244b248ff8ae223fa43ec92f10fa08ec11b88a712da25844a4937104fa0a044408dfd2bbe25d243ecdd112b5105e11d823905aa4cec49782a9046e25844b88949058e0b246e187e5227221f412c887b12b6214c45382b1082e251c4b5493d928215d449e4941928215bc4a2493d8ae626523c3c7f126f117462858fbe86e724bc15482c685ab0b543c3892f055224ec163892f0552564c16442d58f0e174449782a90bda08ec2ee85e9046e17944b08977129224ec4af89710fb20fb410e937110fe21ec411884910a637d4163822106e602ec89d80c312d6251c0658417114e256c1c282d5249a44fc4ab8937248e0eac692864512e9105e00f85e508c10dce429892f0476007c11b85e504b2256c4538373056225ac230894686e708ec11b892f04b2256c4b885a7055a105c37f837906e605040a9837b2c3624d249cc6ff2b2123e610f957090fb08ec11b8429084a4dc410a837b129e254c49c47878ba206c449e89771c0608ec11a896112be25c43ec92a30eae064c2ba888110f621f4416886d11f23a643c392fa9c0725dc2e881b1127a24bc154823b046a25844af87d925461d5c440887b10fa20b443688f925f637d4163945d0ada4d043c3c787021e0c2c367835112ad37f6497841b047608dc12c82ab12b6229c3fc896d126a16aca094df5925e365e15482c88ba325dc11d823907ba068449d85d107f225822e8c92f1b2e17446e8c2591291365e6cb895a8ba308dc11a90c7047644ec11c913907ba06841ef875319b20ee44b0894912de24ec1c28573041e174448d8661006a0c2430292db2915365e11d823704720f7c1ee87bb2a5526460a387d707461c14a8893910f024d524bec2a924f1254e1c2933512f924ce82c82fd21d124c637c963a925f254c6e882c5125e365c4c88933098224c24c8c9531b2e133c49784c5132137be99384069bdb1fa43564dd192e6254c4978d9712d6131c4b84dcb8346353a6e4d14b239e0a0487c4db789461414250492f92a624bc6db80c904ca1ed49bc4dc792c2370e49d83eb12bd36e610c95dc9b6f254c49782d1046e08e434987f1058607bc9bb4b9d973a3c9c7924dada026401413f8f2c9b3b07f416149878e9e1932497c9531b2e261c49782c509862632497c953125e365c26289869b2f035434e82649b2715bc9924439862a10e26c2c23b046a35a609a834e99b306b466c4d5b890e4ffa34bc697058504ae21a82250256067c0744d57807e54326a9c223267d354610889f49a9710d49b992f09a831bac2cf963a9a7f1f740574d25816e01bc1484d21886a471a68ac52504cd263ea54898f1cb9344615a82c89a1b099c67ccaa5273d33d634984da8e231c4431c4ced8086021a48dc7d912361092675c3f7162d33a621a87650ed258d266fc62501352806108820f041a280266cc23b04721dac1f24cd582be1c7ca7b4cd1842a36b477a446f88de46c2667cfa308ce3eaa65dc46908ea46f24b4c7e72ba510d621a896899731c541bb4cb58fae16f2659c70707121caa650c2152bb9325e3ee8998992b0e5c1d18bba98f30e7ca9b470d87fe502a159c70d04b20aca63bc3f90ba131cea1592fa98e307ec3e7485d8c0e542207bc6030d66217407b4c6f8e2a0dca636c22d006a02549e64c658c0e3d3a630c2f106aa09b262fc02f0c021a1c123462385c60dcc1b887bb0c45317610a95c4988f1894ae04c3586864b3c0ed4bbf8f761e5a3ffc57d28b91fee3ff87fa973b58441469616973744bc183919c96bb1f6c32083e2887344bc87282ff21e910d621a843909412d4e34884b696670b8c13146358e2a0dcc31a957e83c307841a94b27967e2d3c5a6945116712c8610f9560960b005400981cb035d2be684e9109063e47b255acab506361fea55acab520b60c148254ab586060c748754aad954a0dda554c2e3076d2a96319871f068d05c60b881d4953b020492c4a298fce53ca512c0a50935288e3198713068d28862af8518942b130462349f78d2249121c0c39307022d724dfc145071e4e424cec39b16a5265e5a48b3f157654dc5a74993960a264c57c83f918f1264e1f58b3293171c340a39295274d262636e86e90be1257621080cd014a081a4acc983006e4fea4aad0570606439a494c6030bf24742490c9c1071226fa484c3bb294e0a6a481c0cb090123be31688c691cf168425348c782a64eba45dc8bb137601ec4ce48bb80f201dc52048a78e3e536a450c76907c9226e009924290d3183496848658cd6156424c4831814e19bc151482f915e138a407c81d022d203618f92f28fff0c2418d831f20e11fee3fd83070632462a3fdd09f060241fa3fcc71524491eb638295888f571a4422c84bc8f531bac3ca4269a5a608bc35980f1106e1fd41348e328f4b17842ec86508f0b16cc9e8473f8d8a0bd2394c3b724e91afe35880f329291af615d92ba8d4f0f2c17a46898442075a325ca93155a2a32311c1f507c117463ec81950ae64f8a2d6c71906ee0de417383b6829b1f740a645798b4258ea2b5c29f013e566209fc601027d15a612c89208aa71a641a3452b8bbe179c179957e89f713eca9a8a9689f70e541d08a6c89bb05ac16fc21527e1)))) (q (q (ReplayFast.packedGroup 6 0x395e5f9856f17f5393e782831f1bfd39367108dd91b4e0c246d84e219c4239d41838e14997f131c5898571197d39162d785b10b6a32a46558571161538ee0df8e9c9c6713c475d4e2d809e01442f14e2981e239a2709c5f70bf63852706c6b10d663aec703cf8f1cd12cce2cd86eb265128ce1bb8379074a0bca510c5591441255e7458b328cc7198c51983ed146903d619c80f48de30fb4442461d8346187422189568dc31bc437081949c0b08543ef95149c071acc2fe877f0cbe1b6447a924925a62422695c31702ce1afa27ec6030efa13f421f47458c121d146954685835a1dac34283e11062077402d4c4595d615cc622485590aa0de26fec31f20dd37d63af94e2929b005c4a64949802e25226e5c58d03462a72035c06b2479154e06596190976154c25c4d258dd61f9c4bf4cdd8b4e075266cc2210b3a31de49b81d4953b08840ea498984ae4c5c316811c92ef442c18590de92eb034c01349718b361e724b7c21f03ea074a47cc589034623e24b6c6f70f3e57da228c1fb08a10f6e1ed81ae92d71d7c3cb485b90b624324b0c7df0b520e24383949a92bf1f0c3da87508257047c095495b8c5e56aa4abc59d273510d621a8a9c927710d44c44181886a0602273c43509cd123621a848c834f10d40d34937886a4f7249ac43526e51c3e21a870e925b10d49d6492b886a58d2491c43529e923fe21a8eee90f310d4762482d886a33723acc43528b5198621a9452833b10d40ce419f886a067a2f8c435277917b621a941c824f10d409345e9886a4bfa2d3c43527e50ea621a933685ab10d496c425d886a4afa0e1c4352471054621a815082b310d40ac4027886a009a0cac4350be1026e3be85c681071b642e78922803f528499886d2802f24bc15482c7002e17b42ee85e90bca007c1c5838d126e14fc4ba4025890e160200fc09b003e0364041895f002e02ec15583e7125e0aa4164896105aa169c49d87e90032083c211887f110221ec433887910a65134061896d12d616cc4a38903004a1d7c29387ce804b10d423d85ed0bba17a42f2896f004a1d649db88ff12e1020e15583e7125e0ffc2008cd9127625dc4b78961041e4a8c2b98c770cc20654440887b105a21e442981c32706030c019873c803f005c15583e7125e0aa44ab837f05920b1c4b082d5080e104449d8cd9041e25bc211888111a24d8c4b887e51331005e04d823b003e08dc00b895b1256255c1d48d25266a24d41cb8df504ba24b40418dfc925708dc11d895b114e25b449582971b9625d26fec0751ee9372e38489608137026c497825905560f9c11d823712560dcc4ad8e0312c20a5c1b88975028233f403788e0925717b42ee85e90bca256c6fe89368b4f0aac16a840c852f08ec11b83a718dd09ae84582812099026e49782590476007c11a85dd046e179400b895b12ae0ea499a8c6f1a4a24d464a809b04ba020c3288f5a84bb0b542d3409b925e09644ad8d2512be08dc11d8c6f12ea4cd449a88a712da24ac12e8235047225cc13586410fb645bc8c0902521ee263c14b80930135169e20382aa87530aac1f3892f05520dec6e583a905920b1c4b0815312ea0b543ef85a7080e24ec2128cd9041e22044b788d126c625c42b8914c9c0708dc11d892f04b2256c453896d1bfa24d40a382ab07ce0dec1d3896112ea08544708705050e53526fec23b046e0e9499a467f81e21acc33f4d25925e0aa411d82370bca08e46924dcb925e0aa4163892f0552372c16a82c89ba300643564dcb886a24bc15482ab059217b411d85dd046e0eb41db840708221c5493183790402052a6e3c0191bd9370e10a94929a4b0dc4abf81f50f760f9216cc2d9094131c645383b4966702ec70382851bc92ad68098281204925960fc8c708b4f08ec11b83af0b4e25924fad5930a8526561f38ab48f5b1f6c3d6497f8ebe572a42cc8591efd259697e82aa92a70e9c59947ab81a61eaa353c1070d4d1ae62fd86b884bf055c12f44ed8b0a13b223fc0ff08fd034621a82a9125e03424a2c419254d1b9601986e492830e0ca61461d8b0a187249cc3a129ad245e1ca95b890530fec414486b8b5621aa470c3a129e121f620c93c690b30a248a44805841627d23d1c38728c116a63ef95668b4f1eec1bc42d9894e163424d42d585aa4e344b842d585aa0aac1f382d912c208749b8888111a225dc4af8cb519b215bc4b742d992c20ee416a82ab07ce4c942b68221055625dc204856f1b9625ba16ac3730b3202a498442418bfe19ca04dc241047e0b6416b809a8557259415593c105a916060659252855724ec15582d50b024d8c6fa4581925a08ec11c82d52676257c2c089610b4e0aac0ca85a9125e083405c841b127220140f4887d10f62164439895b11c2108c95887a306ae245a49cc23b046e25044ad88a712da051c49c4941828a24e629e89348b030aac16a858112dd21f649780b9083608ec11b880510f6238421187df06f631bc4ba45818fd616022d3c5a707d625822d3c23b04720b5499d8dc312fd105e2b69384855b1bac1db42ab855608ec11c82d52676371a155c9711276084411d823905aa4cec4af8193082e21f411d823905aa4cec4af823521be0f0c4978237218e0aac156894112b625842d3892f083608ec11b87e526e2220443d81e9127223624a0cdd1125d21f64b8893b0422) (q (ReplayFast.packedGroup 6 0x14340f981d5127a08f4116850b0886001c3e4820504021f1404594bd25da206406c8377188a2ba417b834f06a60bd41dc83c9058632fc630865712560b2265fc8f51826205c40586190a1a142c6ec86e51b49318630c850b00b249246308da51cbe522c7904c6188661ac43be88371dc618947214ae98c32143428585af0b622ba41788e4c988b0e6c2b685b10b6a179cacb4bb5805e0a2421b4ae9988a15d42b78ae8970b260470a4b23a4e6221c96980f116452c960b38d6496471acc9fc860324e6102c445838f28d12b16562803b0062347a562cdbb005a350a561ce1901d6366419682f09227386408b80f31c7520064898eab060239d23e6cd650efa3572363c62d0c9d075e2d985b50d8e2c92026c8690499001e026800f000e095c40140b989363ad2026c007009a0e6c2b685b30b6216d43a780b926721e94af7860b197e1462026c2570f9a1efc3db898908ae0472003c5af0b66001c02687471001013602681d71a4e001c2858df116fa37c4693890780b211a46fb41df920e351a026c04d001e084c02c81df15863abc2398d46958701340078213120e077e2858006809b001c2858ac3000e200c2d785b30e8e150c0b1818d03be013423b8d42809b17ec4018281018216cc2da84672a4203bc23a888705ee351c697884508ba1b04026801d18c12b0e31d8cf1000d244e184831b1cc523f647e8bb48173061405c490788ca11b46a148fd976e15bc5de4213831a02e62d785b30e9e150a003c0b90426001c45688fd00b214346df4485890a00240f348fd80b23aba456c43d0c3121f630283092c05217675a851f1ca102e605c82130a9a1866a74839a8a9b15342d2c50d1ba51536217822d0f6e1efc2b687950b6616c42da86010a1a13d46ec8dab1b8a1df431286b10a9a5764677454d9b8a151c6e0851f1b5e197c94444fb8896338205cc213000e075c1bd8e151bba383c6d385fd017208bc2a685a51bf21864218883711ea1b4c39185af0b6613ec2a145a59c2a383c3be80b90bfa16947c58df68b4b1534117885c8427001c0eb82131c2a377470785fd045e1df42a688330b4a37e47c58df710bb10bc31292888b4b3854419822f1c1e18642d248338d621acc6608dfe8c33189402c8df68b4b10c42a68e150bfa20cc41b88ad11ea36544938dff1f1e38822a6c65d0cbe37e428f8de08427084c170c6010c0a3c82109c007042616bc2d9874f0a8601640c68ee708da3592109c0070b5e16cc109874f0a86058c4874213863e00e43db87bf0ada1e541098e371c863e3c70e80f10d66249c47a88fb11fa4b4c40e884305c2046c94f83b9036210347124213863e00e4087800703ae15b42d785b30b62153428c82130e9e150c13f87a502c606342788d4301d6102a2a6c31f0a9a1df42d289270b9e1acc9bf8d8f1f1e35e22d2c31f007223f4421824a8a9b13d4780400783ae001c49f441b8b6616c473988dd1e01084e2b685191f1e393407782491da23b2c734883f0efa1acc3fe41018636091441f883d11da239436c85cf25bd03bea9093b310b902e635786b1020237fa003c00f1c2615b40f981fb120e001c6b8800d037a043c0ea80b9170a1534076c46b001d02e605c84771a4d02e62d985b501721532003c00f0ada16cc0f981fb0b6a0a040038da5001a06f408781d508ee35942808ee701732b0c2258ac4800f003c140837b000e186418f803912260924a44883f02c623b427a85af0b6652346c74007801e0a04060856d0b5e16cc0f981fb0b4a00340de8035021e0c7c0ea8d1b0492001c07880ef1076210441f8845103a20444768fd104da045c372841b0172084c43e80ed1646334c36d4907801e384c2b689070502344c7688d89001a06f4087831f0a32346c7c78e289a27241c0078e131e9d241e2b68e151be235c4006810f120e1464660cf8f1bc532a618595bc963f008c2784ac98c221b04a3e82f083af075c19e8ca883af330412682010f8a344c1bc81d7066a395a0ebccc1049a344c0eb47998c7e190c56441d783f615b40f9824d03ae312c00792e90f7e07ec1f08d590f7e1edc2b687990b5e16d457b81bf08e23b442608781163d395ea3b83ae9a2715b42d985b111ba0c8c97b85189a1317e49c74cc18e9e32a4434833d25d215b42d985b10a321e9427880152485102e939803b081532fe2788023284132a697b839b0ada16c42da824f28462272640c85d0c0e4ecca904b8584ae344c1438d2696fb11d40074a999a12369a548c8dd1d0d1ea616182c68a4306143a783b6873716bc1cd8bf489f732fc6d3439b998232042d8852107362a445c2839d16f90e6e2908c8115321ea427d8c8715020e6c61747a98ada1efc3db87a8953315b472b45218b6a148454c856f2ab52a662d885b5098232a2290c56d0f7e1edc3d48bf90a422d02505ca130ade282a290ca9919022f7c10e85b30fba16c42da8bf117de2fcc52d8705028e20944ea82c5174214849594e578f7e1edca914c819cae33025c2cc810ade32225becb850ade2df2732c01b010d395e2b681fb26b9391657f839f158133062608e44997f06146f34cbd8a7e194a54cc5b11532395c7324a99997e143c2b68f5c95232a645484b17961e331c65e857316212c3e6608b170ade2c3a65fc56d03f607cc0ea8e450b6232fc732c5af17e933062b885751981) (ReplayFast.packedGroup 6 0xbdc0808e9101de39e418d831d1bce36cc9718c4a81df014c0808e9101de379c18f8255823a36ca077c35700a60404748800700aa03bc6f3831f0a1236ca077c0530b6216cc00f8e6111ba3a1c0808e91060639fc74780ef001e0304358843305ee35f44c1888709b239241e4825500260054a77430380a6040474882f706060c7c97b8de68607001c1cd805481df04040298e91003e39840038055060603ba1cdc5131b650c0e74785d7001e03042d885b311ba3a1c35884331896184c73f9273110e136472483c9112a093601182a481df379c18f8db30a26185200fc05305ee007c1828303060203bc6ec8e1507360932077ccf1011a001c0778054803f007c185844502023aaa222c01f0616014c22281011d21111600f810f05a6001c02a84fb29ca007c222861110a111161858d65088a003c185824985ee4bdc1244445aa4e043c169800709f6015200fc2d300a6001c02a801f023a36cc22284fb8a0e3932222d5270139106e008940887373a444348e14803f014c73c8db5003e20046f588691895007e00f8db483af359476884691dcd014e02981d706af0bdc04642e180224aea0ebc05318960c5c00782f702024bdc768928708ea3592029c00700aa04042848052823b001c28480548203001c283805481df14546d3405380a6385418b8da680a70c4c18a8dd8803f001c28a8054800f0e6ca7480ef02c6007c00387b70b5e16cc3e2805281df03bc28580070202075c00f800f023a0a0417085fb00723d1473f42e18202001c00f800d1af9040600f80ef19e2001c3e28201003e03bc08e825706ee003c0eb82810bf622d41899489108203ac40e8d8b1b32244c3608ac281df007c00781d70bf615b408082e105160d5c087831311a614640778e0686af0b840eb801f013a00341ab83151b490d5e00f800f03ae0b8414581010f8a001c3db87510bf616bc2d880ef1da21c9c5dd8135027628f4555857115610b860038d7d003e003c0eb85fb000e040473f9521111e207c2d2800c8203001c080850105c21f3474042e1803e143404e81010a02003c0eb85fb05160c4c35c88d3291220fc07988ed10061c9c36d877d0835040600f87c5000e1edc3a881d70202003c69a8d65062a1c9c5dd81b5026a4c7a0ebc101003e001c10087b70b5e16cc0f987c5115a186412681d71a86063c029c50b00a5075e00f8357023a003c00388ad0c32312c22281bd0a1639fc14287c50402095c1bb803305c2205c422850109f63abc0eb8e68888b0d5c28588ad1b110d5e00f861918960934456800f000e15b49748e7f0a323b447c783171cd21acc22288f525a60d5a401c01f001e11ac77347cd803e03b22d2c0070b6616c40de8033022a16940798a911cc10d5e9fc835710051866456801f001e001c6f38df10a1638544198d71001a06f42228317101e23ea2d2c00701e2046417e830b1d2113ee00387c504020ddc1988ac885c3045408b80eb01e203cc17b8d8b2b5e39b20ebc357188d040600f8101013a003c003850d03ae11d473f41d7803e040404e85af03ae16cc2a181350a1a312c287800f05c213ec18a854d88ea37c227dc01f02020274286850f0492003a170c01f001e2eec393824988ea3b420ebc01f000e1edc3e281b98a1e1d42080c1f3040201bc003810f031e007c2b685af03f61f142d88101145206e2080c1f3040201bc003818f0369007e08086190a1a001c124801f05c2357200fc1d7000e1864285850d020209242a686b109f616bc2d981f30402063c2a18723127a1b4c47d8811003e16946e0851f1b5e4b846b5401f83ae1ac42d786190b6607cc100850d000e04040c785430e46352428f801f1a59169600381671d06147c72492e11af915367488b251bb113ee12481010c32143428580070f9a0b843be8e9102ce3762170cdd302ce3a3a124c6190a161edc3df856d0f2a07cc100850d000e04040c785af03f616c40dcc1d50371075e0f982010c3214340038101031e13d428580590ada1efc3db85b30b6a3b5c6e28e871a9a059c0eb87951546112c55341d78c3213d42858f050efa3c02080c61909ea04040eb89811bfd075e0eb8101873618642218441124e13d4286850b00b2001c0808e811dce36fc76b8e2f062e00e4170827d086d04061cd861908861104493854d02020b8427d85a4820300e411e80070f8a08041bb861909ea142c7438e4f1e0a38dc780860504fa1df412481011076210441f883d1d3a211440e88ed11ca311c36c86db10fa0d74357838f1cda394c70c83c901d60bd22a6c39b0c32110c22089270a161532493c061267214fc04444fb927a186428587b70f7e15b43ca800709f63a4472c83130cbe4dfc6d244fb81e616bc2da86b1063e39c449388f5114a079c271857109f524f630c850b0f6e1efc2b687950a1a016400385b30b6216d42a38cdb19de112c7408ee71b7e0c5c3588d951286249a0ebc6190a161edc3df856d0f2a0b844c086190a1a01642b681f303f637dc0ea8a9903ad169617086190a1a142c7908dd31302383c73881bd1b3d0b862d2877d05c2260470745a585c218642858b8485c3186428582e10c321434285839b0882001c49e81630a7e16947488dd9062603cca44827d2672391a2d2c77d121e169430c46b5a49e229435a493d8b5e0e6c30c85b30a861c8c2d8856d03f6))) (q (ReplayFast.packedGroup 6 0x4b52060c00705a902ce0038732815b001c3e7409d800e081a02ac0070d8602ca029c00700d6117a001c009000602b2026c0071062032471180a7047203a41038043255e0544044400f805a0384b06400d8c561dca003c5b5009a003c003800d28ce014c08e84651b7d001e00780071572015200fc6a324fd003e029803b009a007c2d985b10b6a11942388777001e084c0808e811dce180c9398b23111e222c735881f11da237476b80f30d62046436b8723090501666578a1109923312029c39b009a140475780531d6a3b2c076801f040a16bc0f985b51b12128409f9201123a37c2029cecb02023b442fe851f1ca216bc2da805901b2286434f927f00a6238a02ccd8900b2147c7288ecb0cbe02740808ed1003e02e46f880531016238c71392df00663a5c1a08dba80a7147c7288ecb0cbe040476885fd0462362402685011d5e014c7069249106e0a6430b862505524e6471540b9a50a00d45b2409d809a140475780ed000e01542d785b3013a14246dd84f31d7603cc2a18723009a1404757805302023b44706801f0b6216d49af80ef1be21134225844f045a181401c8c3d0dae23d441b87f50cae023c23e80b8813b01342808eaf031a03bc22581011da239fc060935f1be2027400f85b5099a133c62089e900fe2d5c13e8e2b058a4e52077c04d0a023abc04e801f0b6616d42608c3a8183007c3db87c51c6a003a038c5e10bb2193a02cc09501262172026c00700aa141c00380550a0a001c02a8509009a01c41bd82010f6e16bc2d981f30f8a063c2a180ef0ea10136026807106f6007c003805504021edc2d785b303e61f1401782890202142428284f3031e150c391875100b2075c302946b1c1a1ac4222404d809a349c00380550a0a37c42a680c080e30134003805500e20c0c02680711a4e11d4060c907001d01c606081fb00e206d408e843d003e001c02a85af0b6611d42348543001e141c279816300b2075c76b8dbf01e6102a0dac74f16f901c6038839b023a36ea038c1fb00e20e6c6c44071836a001c02a8505003e4a144208811103a1804017800700aa13cc75d843301e6094c75a8c6d299e01c408c42538a3e4b847284249975a22145db41fb800e01540fd85051a8507ee68b801f04a6223c42192851ab9077e10b87050a9506d600380550a0a3b2a060c20103e634d412a810f031e001c02a850703bd0136080804d036a030469a81df800e01543db85af0b661f142a185050ea239fc02c84691d0106d6080804d000e01543db87c5036a14142798509158a07ec124875100b2075c22981df1b75114e391801f08a63aec35f85fd1d95114e3018d2b088b11a476b4249800e015428281fb018206d410281f301d20924070899b06af269c1cf89a0849311cc6c441fb800e01542848505036a059c6258dbb00b2077e2348dbe836b040402687b70f8a077c3a880c10369077e00380550a0a03be02c81de8183013400380550a124c7a026c04d04920404077833525ee2b1476581fb001e17d412480c1189601342d985b10b6a03bc19a92f71b123b44428817b0baa175c2ec80110026005424d8eb5012a197471985b50b66118c757843301e61ac466f8e2b25760aa415a8c531ca103be00380550a0a13cc0778ed0849307ec007824908ea345a124c1fb001e1114447881f049211ec28f81fb001e10b400380550a0e13cc222888708a638b444588ed111e207c2fc8c4b00760d5c00f80f3023603e40d881bb1c96396419a95ff0ede1042229c0c11aca35346ae8d2d0d621362222c47504a7260c6ae424983f6312c007800700aa141c279824906ae03cc19a85f9007610b4060801f0b6616d408d8119041606cc23a8d651a0a35746a486b1130619742298887106e1dd43b8822f12f6094c4bc4357800e015427981fb001e11d46a6424988ea0922129c4ad0bc5092669e8d651a9a4dac9758d0883f74ba43a7808d066a0cf4306804d000e01542d881f303f6074c2d787b70f7e1e5c2d187c9040a4ce407484a10a3e1ea2077ce971b76362476591711d75027600f85af0b6616d461f844b1885014e216842f1d5d007e029801f013a03bca93800e81df18ec04e801f00a61f2410287b703e61ab416894e501d1027600380550a12014c129809d0e9e03b204ec09d04a6014c00380550b5e16cc2a18505031a37c42348d26813b094c0298357063e0274109839b049211a40774357800e0154282810104a6112402983570426075a1abc0ef001e119c129c35704a60164280800f04920e6c23a80ee8737001c282805486af001c02a8df700b214040078d2708ea0c0e2828df084a704046df831f1dcd09260808d65063e347a077c1011da20c7c6dd401f820203bc00f8e151d560c6408e8dd881df007c003805501de37ac18f85091b6903be00f831b063a04746d3401f803e0bdc1ab800f27d60bdc12492871ac9007e1ab8c4b063a36042d885b300a6013400f88dd06ae312c18e8e9d0d6210cc00785f701820bdc0778e4b0462094c41b888725ee3a5c4c18ea684a7197c75340ef86ae312c18e82f701de4bdc74b40ef86ae312c18e851f1d360254019800f0bee0bdc9c780ef250e34f2077c357001e38b444385b10b66014c026801f11ba0d5c625831d1d3a03cc21982f70fea08bc49f8361056a094a00fc01f1cc60c746d8405380a6) (q (ReplayFast.packedGroup 6 0x330639d874d015932fe364876c997b32f47d984651f6132f6236847323a931e623991b684bb0aac12e8b6498db109c1a64c619e5a407c234902098b73e7c23991a298a73e14239916a989f218c2a14c4b8a0a128a623c21f03a5311623891a289a7554c2694c439aea046a620d16b08e245ba61ecc41187a3eea620cc3d187f11b48ee4c3d88d611dc7d94c3ba35611dc7cf4b8b82e605fc04e4b8996ca1eec4b44b85834255d25bec5d504f12d963768b578fce1e5a599c53104cd2c967eb84c113f905860b0809c9647087c9234b1ba35e0c7c8404ae981fe135a568c6e706a52b2638780c0958b16b41da4ac382ea027255cc17703120272558c31722152aae07f8026954f0174aa24a99a602389a548c22114f306840ea4a3d83ee07f40864a2f84ba1e52514c4e711550e0e1c18c4e938b48bc5d48bad07122eea4dfc9c5137d287e20894f9069d285642089e9806620744089402902f373440b49d7835e02724e2d565098a2ffa4dfc9d713b525ee3a7865328ba150a41ac605007220d24bccc9b12ef4a6404d46578b9e195c27285450935257601a9265006a533a4adce2701f2202a4a1c3a5029d24fe2ba84c115ad24f618d831f061242541e5907691332edc2608bb089af07cc178414fa73e1fe4314865081731414026c4d701ce053c44c81010f724d943e0841d2526142c25187951302013449e9457127e2bdc05c8d911b4213043c08c04927f1f043dc87951d523a7c752877d0a8d24f62048d4f081902e63e087b90f2a107406c83e728ae02e40e0854715a60fb456840b99e2239547858e010636024c05c49278986130467f491389862c6a483c90709862852483cc41099a30fa46bc561115522660fc860b115a22643dd8629089e16ba456c6a92b0522660fc88990f621aac2278652913307e40a7801b252602b444c84a3115719ac24d489983f222b405647278e4e273a26bc0430116062426b8213a542084a26bc8950f4a053c30586510c5222ac04595ef09ae1aa4355853d00364a4c4b288990ba61d7cacb48998ede2262456c561094522ae0a7860b112a194431495ef09ae1aa4355801b25264ab4acb4899894615843b648958a7e022a42ecb3301811efe12c87d9070a1866b16842a8bf30e1412c86188ba7174c67084c5145d174e2678a1e8a8f30142608c1889af32f4045448589ce015221ac41d19d202b2177c0950171053e27a84850a0a0bbc0a7935f0f7e17942ef8ced0086022411292931bf610d2242c50505de053c9af84851c02135c3df85e50bbe33b40218089044a4a4c21ac0e5094610d451285d2890b1214217850505de010c9498ced0f7e1794285814f0c2e177c26b935f0112089425180e5086a126c28e80a50ba602ec6ef822f1c16197c70886b10a8d174e0bb809c886b069c2b3848f0f8210d2242c50505de010c67687bf0bca142c0a7935f0c5a185ca338df3223e4464865822f090a445488e84f5222e10cc35885470cbe17e486c4485a6be432c117911f223a446424284f5222d151e2fe877d11ae20dc47288f50ce61b4c34f94fa890b17f432e84310a8e1ac446b85d3113222ac242480d95f2401c87f9101209e00cc3fdc4ab0e790bbe28282ee8f9b03cc40642efa52633b43fd804301121efc2f287cd0a16053c3148627112a4a4c67687fb0f7e0bbc02180890bca1f340a7945d0c8e20ce5dd8bbd159a2eb45db8c7916711fee0218cbd01110bbe2828043252633b404487bf0bca0bbc3e6c12f19b10bbe0218089031a142c0a7935f0f7e18a431686270bca178467680430112486429f865310ba20cc0a8889508221fec177841d0f9922560a584070f3920ce011883290bb048c419c2f105f2203e203880382961042400c0a509451f3e80290f5037a41320a7c50b0086022465e8043011206340a747cd8c52179411280e503f6027443c92e70f9306a40d28026829f4a4c67680430f7e1794044813519b218a431685e12432053c282822524861aac072834f06a61a9c04e87c5883a1f043ca840c829f07fc0a7924303f60d3c1a983cd05e91efe02180890a7e16ba3dbc60b0aca010c30847a9938a13142678b888ee7029424c473f870e0e8462d473382ae0432393c4cf176d1b6e0cf80e88daf07bc9d846c5883e054c04e46c38442075a35fc9470d7718aca64467d81c23efa332c7fb12ee413a312c4732591186614895e12565184638b956e8bf3039c07280a70a3a10d40448101035a17ba2f1c5e3099a130c4e487171711178e5c789cb09821c5c5c545b5874a56ea2d9d323094116c6274858528a916be30586508b4f181ca9040d181a20b0a2d2c2b5106115ae03480650139153601981bd24dd152e073809c8a3f0c2c9fc40fb807e03ea09cc1590272286a28ac7dd2a3e496c4df45018146027227dc497092a19ac2b34245820e1982035c6010489001e003806a89b3001c4ad44ad800e3372241c0071a9511f600395ea81f7001c07d4453800e25720b8c00702e1113e003867c889b001ca664445800e15aa213c0070e7d0e6e00384268607001c78442d5800e1b0a12ac0070d75094e00395b48463001c90e4213800e4d62103c0072c7908160038f428403001c94e41fb800e4bc20a5c007029507ce00386c483af001ca1941b5800e169a08ec0070cc9040600392ae81df001c53c40ed800e) (ReplayFast.packedGroup 6 0x2214b1b4e7b8e6614f4399818502f206341128e7b081206840ea8e818ada396273dc949270e0cd40e5850509e639ea73fc22501ca0674561476b89b234f2399c7330f0e1daa73dc0e91897012c6a7476b9896103420e84110e661dac1628e7b076a33f42a1871f2bea16c437b89471bee553c78e81fb272a39f624f801b115539ee2988e7a9cbf22fc72f8a61028a2f2273dc9490e66312c2068e6308220c8419c8b590ed6375c6de95a52a363c7427a882c98971ccc3b589491ab11cce62583b5076e0c8419a83370ed639ec114945d1292141427980b701d2012c399819e9cf7312c1da83b7058a150c38f95f50dee39e64a395509ceb37e4aa84e739a9a22fc530807b1691353652c807b167d2a46548840898971d3c3f692911cd51dae4a48c4b076a1dac0218dbf13eb38046e6476b98960edc19083b513ea52f416284a1094e20c42ce840d0ed639cc9dd8e011ce20f946a687f103ea1bdca7b4e73858a4e74af788a7093622a44a34c4b93ea52f407382c50fda39cc0218da30112251c05c86ad0f72566c0808e750ed639c46254e758346072c73884a29ce71fb44fa94bd058a1d3c25084a7106239c42c6876a9ce31ab4948924a93eb039407382c513ea10442068321083a39c41da8e7302be229c1e7939d229e1dac35687f1162e3962739c06f06f63982738c37b0a6239be0378e609cc71fb43548739086927d607280e7058a398c1db83b50642107c4fa815f114e027437b81cb1cdb251ca2e95509cc71fb43a78e63128e39ae29d95509cc727dc356468b97462ffc3458e629cd302dc73484a29b6b088405b8db49cd320c41f2493994b62f7c49c8bf89ccf09fc8ad4e6398322f9c5d18b49180e2f245eb87d904b255320efcbe717c62fac0ef8a589cc3296c5f881471cc13536684859d1a99398652d8dc317bd397e45f8dc314c139665fa932517bd36eeaae8dba85d72aa41da42e985d20bac1d64e5790ea431272ac1010111394e11480e89ca344fc14091aa8f9302243e48ab89c9f0f6404e4e4d816e2e2a725c3d91c93041c17a4773883e070c013809d020e0de20d3c1a70ee5315667e933c96ef2ddc1c58c549c8f3ea48e4828d21e9356611092c119fa02dc07482051ab1390e05b8a9c9c7705146e14e3791664ea2231c0b725824b2c23143d387a610340d192e482c304040b04e3584b2030a719c411081a0b8c64e4d4f9a9e067a717c50526b9388e38f815f24ea54040ca8d0f05d610222b5d2bb016e15aa6c0c41f02b602dc1b882051b01325601d8fee95133254711839107322a22711ce231775368e0218da29c5b4de42a14e2ba28243bc14091b49c530a1414590c89c4b09f48b14e2387460e7c5354ab5956a4012710c1471b8538760a388e09c371a4c8a74e199bd61b1270bc70f0869385617287329c270aac49d87969c231bac6b64e0f8fd21ab43de95b08f974a4412947b98f721f2c3564e0dac3e0ed2703d62f08ee11cc8da4e018f6653723d1c2590f4537fe2388faa9bf7103420882e307c92aa61bb8aa906f137e6282945c9bef33542a14151838605441da4df3a19a3da26f8c047033d373640c8dcc9bd701fc0ce8de78f921032170c24f113a17541704d4d83ea35326f1c49b0ab6129a6f0c0a5034e126a6eec5d71bb536ee6dd82a29bb7312c2234dbb814636ea6ecd5f5076d34ae0168d2a8ed7104420683210ed5374e3c5840c9b9b52f40e18d089b8b19ac3b64dc1a556144c2514dbf8172096c3db4d3f883e065438c81f32afd30de61b88bf185d337e2178cde98eb4acc63a8d3e9b772ae4a5e4db58a0a075231ac2e3074e1bcc31a4c4f876e313a6d9c71f02be0ddc19188a6949f116c22e85d525dd290e5218a47072a293a6d8c45b08ba175470d4daf8a1a0d4a6d5cf5b12ae262413a437586520cd41ba4da78c521c826d2c663147d36863f487969b3f09540f983509b331b241a5473f9c2e1cfcaed8a808e7f1cfc6ed4d958e320dd26c8c7192749363e05193449b171c641bc4231a642562c11842d58a661c8412a82d483ff07c40ff818e9a9b10446a6840c9b13028c1524d819aba10426bec647086a03042064d798fb61cba6bacf9b232a11a48c84d718c06181caf6913499e30f943b28cf09ad7182412a86fc846318b41184d658792077427d86709abb0b8c2064485890a02b26acc0c5024d353e1908337021931e663c8fac825304a40134b05a36e3eb423491be89d713ac08643cf879e11122aec3d30aba2c126a6c32107c92c062ba8b008ed71daca704d4ba21a550488d4d499a5a081a6a3d32107c9118e00384629a87122c9294d3d800e118269ac56b04e534be3dd83cd06f131363c68c4c9a5b1eec1e683749a4f0e9c37087509a3f103400c84069a2f43ec86e830b2099344e003845c9a130ddc1bc8321076d016e20685a309e6016a3a0d0f90e8242324b4c715074e25a2682c7e7040d2df644e824f00222df264ec3a527492d9e1c38b668f0b0434013471b8f0a1c6c0ca43838706327267fc4c918f90b5616a8518961f2c3c4424cf18ed20652677d0bf215211d47ab4c4d8f2202b239fc73f071e31322e0c5c104551476a17851c8e331c7438c819499bb0a942f382f499b719ac0564741860e460a39ac7350e8202b266cd0ef21ee119c8784cd3a1de11c487b4cc583e648c21e7c3cf0139)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252435f87c90a6612923e4d3e927ca103235fc41d0f911296162863b1152251c7418e8488b315b416280e700de57bc35586a90c760caca5e859d094a14549db857f081a126c20e894708b21afc77e8527011215744b245158c62397c7428bc10a2a2962252d379094924e60ae819902ea25241628939044a36d46c08de5883e562c0988121033e39326efcf7904fa3d926dac939044a06640ae863b02ea252416280e5273a36d4362939f033a1bfc5ef8bf915aa0e7cadb4db5858a360631d8d7d97422f7c5fc8961178524e60ae819902ea0b146be82b3083e24e437b862d0ad6251c114955092730b140ba819902ba0acc31d886312722fe43828bf09afb0cac037939d1acf0acc4318e609a6b1bfc49c4d33817634cc13f8de493eb4b247d044a59cbe077a0aec19902ea2524162815d1b8e129459f8b4d1ace34d44fa8d6d168a1c2436d8a409adb550c6ac840c9acf12945a04d35967e34d478e8e070dee0e844318d81148211840a985b50c6638ca69acb3f0fbe252403780e701ca262452083a121c647140a08c4b8dee2ab2252c15d1b8e06640ba84a5189627d467e86db058a4ba47ad86f70f0f1e1c669c5430e3e553a625c19902ea334c36d8c4a99a712943c3894902ba371c07380e5131205d40cc854310c6550c40c93db081912960ae8dc7083e06640ba82c5094a4ba44fa8f5b0dee4eec4a3833f2aa127d64a480e701ca010c4c489f4894b05740cc8175094a312c6e381530b6a38047194c4b8656381a252c15d1b8e06640ba8949058a01bc07380e513120cac25287f114cb39844318997a29e1ab24c4c0811c3112960ae819902ea0b14195854310c61bdc8e2433f858a08a43f889890ad50cae1958beb073a2992195c39f074629620aec19902ea0cfc252832b02ba1b6e09a8c5482bb12943c389151b8e4ba44a482c51ab205747ad899682bb150c37b827302ba1b6a561cba50186300a195c17503320cfc25292e9058a0cac11283cf168112964a480e50086371c2528deb15721074717840c894b4ba407380e5094a010c6d1808900be1e1c36dce012a9d12962858043068a14342ec87b9069e1a9c55c8e54867f06640ba8949067e12941128c550262048436d44a5922a381a1e7cf5b12ae02dc69a432b858a0664195433f867e1ee40bb808100fe03940738949013a1f246f5819d1a3e37b219fc0e501ce01bc0cc82f702ea0b1406c89150c6212948e2806309c21e1c8e285430a52334c4c2833f021646d480f83cf0c8a541462044a58332129403789150a5e3982252c19900de24543189551094a1fe63f49290894b448425247a38a0e129a399c9371bcd18c65f58a651c762f32252c2c516822e845fc8bc30ad2296a195cb4105672e845ef8bf917861e8c52d419982ea252416287ed0e661aa432486470332107c10387151a7e55fc6be866b0656240c15980b91b690ace2528221083e0a7c2b58cfd19710a7e03793990ff2218c5a08bdf14b60e7473041998e6625240cc86ed126a35b42cd81990dda1ccc4a489351ada15b4354844f053e150472c429f8ada4b0472c85350c6239ba0ccc7330d521fb40ba8949058a2b0c11485410a6a1d0c39b8435081a4f940cc80e925823a8c05a844f0ea62d045d08bfb17be2f0c5f78bf10fb20aca0ccd45d0a0a074435482c50d3e0364a5e829f03312b0e39986a90fda252439b8435081a2b0c4a486470a62312a0ccc1b105ee2604976834f084e359c08580011026204447588410332382c6ef95ed24fd312e6ac859d068e129c4a380b8958714c439987ed0d52252439b8435081a1ccc11086471586118c73c4ac3868e39e248dcb3f14820e1c59d44958912240a0d6c2c501ce039451194bd25da251cac68161079e06b424a86708e6705d4370c9490fda16ee356868d0d1e1b844af41798b763a0a0bacdf50a6639b46fa8185031a246c39987e906f605d420383af083a1d840bc863b2a4e08040fd84570dfe0d9496682531f9e2eb45dd95b7159905e64a487e90d5a4a44ad281790f8b567c6f841798a0a3c720bace6d1bea06343998019074a2b0c3d28da702ea3a04a2e41759cda37d41d28ac30f4a369caf7873306720cd400c818502f20634112891b0fd225244bf8e810f8a312c0ba4e8597ce2e8c5a48bc9182e258612c89608b7716ec2608be1180627b45e24175aaa205d44814e81a582313273fc0bb131139b629f8df58e661fa4a6f8df5075a246c2038761076e081ca7e87330fd2537c6fa891b080e1d843ca85911d0137d6a6f87330fd20b1400c83211cfe0ed420f86ad1cda4edc6fa854302be1c7c45381fb189a1bdc9ca89472a9e39f2736c733003239fc1da841f06420b14742871f114e313437b8e6c9d0b1fa435685430b2225ea53eca3b14f939fe39980190fd21d3c3564e7b8b364c6c6f8d3a30751353e0748df1094d2d666df84a682eb089424c92cd014a05d477e4ac39b8e1cca53ec795015a15b437f81df29aa22fc60b491b8e662524202891b076e0ebc20f8e7f030a166411093870ada168472c491b8e661d1c3a793bb0b3e35b2399c7330a7a1ccc48d8a7d16b210444a4840d083a2b0c0bc8e7b044a312e05b80e91896129c27a84431a9d312e28284f3189539ee96695509587089407280811bd62b0a48dc733129239ec0c68d588eab1b443aa891a9d07) (ReplayFast.packedGroup 6 0x2d3459f80f516720e543ef842510f6214c08f8171167606b6700939e82e32cfc1ca87df084a21fc4828707196652fc3678b4f168205a6a7e8dec82af14fc02bc0f5009a2ce459f8175148208541c9842310fe21ec429811f00ae2d343ef89410e12145202bc04d167e03d459c8a4107260854211887b10a6047c0ba82c50fda2d0402b8141028a32e459d405796720e4c10a842310fe208c4a4805702d204446ac8aba823f0b1449c8b3680af2ce41c9806f01ce039471d8dc31676050420f826309b602740f994c6809b03d40ba8949009a015c35486ab02ae05c40d68c55023e1044203814b0ec218a498d8650835b05c4112817501ea015c04681570db618ec0268949058a06b4ac58e4d018a031c2f89395273e1bfc5d78bdf17f2245c56a41ad80ae18ec02682c51af905c6162805702ea03d4026815702e206b40dc939519fa023436d86a9016e0814208840702961d841b6859b1cd106e635588631c5906b602b80f5011a055c0ba82c526163e040b8804d06561aa434f80d91b5a06b43b785c711c623a49248811000206c420383b90296522c31485af058a12844188c52835b03d40ab81b902e301340ba80f500ae02340ab86db0d5218ec1628171035a18b42b582210822101c69a814a835b18ec67e8d3506ed05c602682c50565055e02b863b009a03d40ba82c501ce03949ce81570f4a05c46be8b590ada166c0ba80e701ca0b149ce87a502e22714040807f12921044204873327ca107492384a482e31b14a63933482af015c162939d009a01bc35586a90c7605d4195815d16b205c420f815710c64edc3c687930b4229f20b8cdbf08b212820aec32b1acd015e07a817500ae05740b88f5b12ae08944a482c5079e15ac0a9958b0baa177c2f0868f0e3a04ac6ca88030b7105c6112889d19fa4f220aec05701ea05d44a480e5250e01fc0408957067e05740d68ded02e21afc68f4171844a06742d08170867f03941128949058a054c4c482e189b637b20d6c05701ea4a1c0268175058a2714a32815d0fd206b471583450c1e4a4435694872aa106b65d08bdf17f22f0c238896082bb020403f80e512921afc204405781ea015c0ae894903721fa46f687bd1cf5057602b804d01ea0b140ae82e119fa380468482b282bb0b140ba80f500ae05747ad8957009a4eec19f82c51eb61bdc1958cfd19a647120aecf5b04e609d41e7801b003a177c2f081eb04420a8c1788def0821015e026832b01ea05d4162928712ae05740d681571bda1f0c8a78057008648620abc0e501ce03d44a48411081206840eb81570b3a52f425641ad82ba01bc026832b058a21743f493b7252205e4322863080af1fa49488ded156a036425084a71c561e4c2c58037035a492c02b888e90bb03d4943817502ba255c0738411081206840809555008602220d6c92926950576037804d065605d4162815d0fd22994159415d81ea0394073806f009a0cac16284110812075c159815f1cc1013607a817502ba023402686db0359047e11281d1023e353a36dc0bb1a660a0c13e8d22835b03d40d6815c837325246ac8410835b1aa44a481ad0d5225242048ce9089d01360ae817501ea14fc02641ad926a113a026c6470c921aa43f68949058a4bb402687151a7e10d4295404d835a06e420e8409080e1684054804d094d06e697680e501ce191c32486a9129221740dc41ad835a107420484070b3202a4aa841ada5da039407386470c921aa44a481b9126a2b24060871302c206b420380b303964ca20dcc7ed082210240d084350e2605820aec7ed02ea1b6c4ab815d044a24ec6d587150372562a49dc08101ca1fb44a48e010d5a1d44346868f157224ec6f5415d82ea1b6c3f682c502ba3d6c37b8dab0e2a1d442858f1c9b571b6c3f682c5277636aa0aec17501ea1fb4a5e815d1b6a1c543a88df10d5a4a442508de5094d37c60ba87ed058a1ab4347829e82bb1fb40ae4db58fda36d470086ad2522128425387511bcb1a3424d87930b1a10426dac7ed0d5a27dcb1591c48db71fb44da819992be1ab20aece01290903d60ba819902ba18ec07a8d6d148236d46df86da9b6b03d40ba819902ba18ec6b68a41044a2d3459f894904be36d41c48de5167536d63ef842510fe241439785a90dfe527c59d4d6d969a2cfc3ef82c5166e0e84212887f10f6241442994a9168a547c59d88631273095c37b80c3128e2d0a12fcb4d167e18ec4a482c500de039c072939d127229046b683891676097c6f384a1168135b631d8b3f169a01bc162939d1272290407280e712922d042508d6d04be379a6b6cb3f169a1f7c212887f120a18ec0578b3a92730e843848e050a2b2d144318b3a81eb057431d819902ea0b1407a8dbf0c16096c3289339128e18a473a86db065614540bc87c999fa0dda36dc50d18a91456355937882f305e474240f5833205d43e480f50db60caa07ac7c9127206640ae81750a2a1b6c20f86ab0d5225241628e2d10c61c7c07a8d6d0dee4e540fd897f189a251c73e45158f9205d436d815d12721aac9bc819902ba24e4162863b29d239cc28a47c9927206640ae95ef02ea252416280e701ca4e745ac84a10f92097c43188a9128e36d46f3c6c5014a19826dad4bd0b0a126a3e4c1990f9236068688beb070a2f323e4c19902ba24e45ac84a108b2020403f856d01ca)) (q (ReplayFast.packedGroup 6 0x3459f8949058a29040988b4d0fda03d4354939d0c92191ca5e815d070e2cec38a82071a7e24b4335804309420a7a0aecdc31c761cdc0a09474826302ec037800d167e0e843ef82b32ab238ec43d8b451676214c08f886281eb003459f8a41017601344a487ed01ea0e4c2dd8b3881eb01bc8d58e3b08e22cec8d18715290902ee0c680bb00de1d3c07a40bb831a0dec037800d167e290407a80bb1b46251c6e18b43028e13045a28535169103d60068b3f06f6290410a842310f6214c08f886d009a2d341da83b70fbe2384aac814103ca2d1438f88a715520b4c1938b3d078a1d4c3ab8da1169d02ee0068b3f06f6290410a842310f6214c08f80e501ce01bc02687ed25da134c51189f71b8638ec0a08b3b06f2107c1d382071c9e0c0a006c04d058a03d40bc800d02ba089405d8131037236041e7958b0dee143465e41b981ea00340ae80bb02621b6c112804d058a3e7c8768c5b04fe44fc286823082bb00340bc80f5009a0cac7cf80bb18b64ba430590ed04fe4ce489f40bb837200360bc80f5009a252416280e701ca057403f808108b21aa4355939d130200346c080bb029e1b1499a8609020e060c35f8353060500360bc84591b7e26040ae816301ea013487691a308ca46940c1800d0c5642048d38457121e46ba22cc15d01020394073817901ea01344a482c508b2360420f81530d8a21e4625894709a64ba40ab93990baa177c5128dda88b303d402682c5235611c48d192e902ae1bdc19fc46b23490576037817901ea0134162869f01b20cac80e833f273a26046df91ad02ba43b48d185ff094200f44189169292e49fa19fc04d01ea05e419591ab08e2468c97480431032055a098c225011a490c48e81310dad05e619f81790c8e192435487ed01ea01344a482c508b24ba425683cf26164e5438a8d3f003a10d40a8852a879f0f3c1448283218d12b619f80f5009a0b148768f9f04fe44fc37b846388da469222cc33f02f21aa43f680f5009a25241628459011a490c9608cfd00220054022939519721d0c39b834d086a109a22ccc5b197a1bdc31283cf9ec609f47bb433f8a7e05e419f80b91b46251a19fc17925da52f44c082c5273a1aa43f680f5009a252419f80bb079e1c544968c6f086a00fc181874306a50f3e0268179130203d419f80bb297a191c32486a912920f3c4a3844f14521284b1540bb817609f46f443cf809a03d40bc898125da01bc354863b0fda252416288a91446018c29a8435011200fc3a1835305da0be45db8bad173217e45d4433fa34611948d28531115105e60dc87ed01ea01341628179132e055a153c2a7067e441c1448fba867f0a2c1478f62854f46ac876828d1f3d08fe11f8fbb0506454211fc28f050a3dda0bcc7ed0e4a06620abc15721da431c142910682af3944145827d22a103d60ab804d058a03d419f845902ae0cfc15380f506f605e41d281850a7a14cc11f89470d561aa431d804d079e1eec1cd943d197a1414285879d10661144890846312162434468888305662f9c5f68d5115a5118e397872d0e0a1b4460544519806130460b43cf883e57bc4a481fb079e1c6211fc41f0d561aa4112823f08a2001c26d423f8c56118a0bcc33f054e089407a804d02f24ba492192cb00224c3465e417982ae0ebc19f863b054e03d41bd804d058a08fc0c284ad03f614544a3853d02f114563d282250c56115c1a884db003a001c1ec82f489b74b3498644adabde1e9402689490c521c8429383cf09190a9e07a8157009a0b1419f82a708b31bdc99c83cf8c1632f2153c157067e57bc3d283b5083e0edc07a804d079e11640fd82a728ba16442be85070a1254fc3b642a7876e0bdc1da841f06f6150c15388a704b6149419283270a3215b47398f63094b26147d844598c520d9438f845716e225ea1e7c3b7076a25243068cfd0e32383219fc0f5037301340dc42e99e92417c13f904e85671f7c21241218262048401341518a1a142c86240f582ae0dec02682c501ea1aac9ce81511a0e06341da83b7054e14bc7168e6e854f57bc3d285432a9637dc38f815f270a07ec554876c82a303d40ab95ef0f4a0b149ce80e501ce519c31588a91206341c0c694c90a4e02741da94bd25da07ec55485610eda02a40d740f5831a52f40ab83b501ea251c026894909a6010c73a81510f0d03d60ab804d058a1bdc0c683b705ee368c03188db01e9055e02682c502ae1d3c29c818d187a1bdcafe92cd149d08fe05d8d3904fe37a20d2c1a50cc1055e3a7804d02ae06e60dc804d058a1bdc61e41b9abfa05d697495f282e32eb45de95371599055e3f6837b009a0b1406c806f01ce055c20f83a7250e1d1ca5e92ed27764a44356879713ee453c68c8e6b02e2010c2868089020205d4a2e853527ca15fc24e81af03722be4406831f047e24f47fa87fb212506e65d68bb31c42294a0bac06f11322be428281db02ea2f9c56e8c1914c21f6415341759d0613043be8c0482e3013426941578fda01344a482c525221ab44fb84d31cea14ec97487470fda4eec3cb86ad25220eb41bd926d2a3614c427a83a90a8e20b4174868b127e3a0a07acc2508e2261488340578d5a1a343478180809b05d407a804d167e2ce402b8157169a1f7c1ca842510fe21ec4828853023e05c431d80af0e5e2cec37f939e82e305d4026805702ae) (q (ReplayFast.packedGroup 6 0x298462e8c16809b03d402681790aa22b4c2dc8be10b764d8c5f645bb94b2082c6a682c5173e00341fd83f3175a2f4429d832b17d61f4ca9c856917c6550c5e045b9900e05e22a8d59302f3013452c80f517ce05e4569844b17da14ae3fc96368897085c162800d07ce49dc1fd83f30982233c5d68bd117c2208c4a3924d0dee0ace3118bc082f301345f38179037302a4b1b4179809a29645f382171a9a0b145cf80f5001a2fb43eb84c117c2251c0bc86f717d615a44c88bc110c62f8a0bcc7ed009a2f9c6a68a5901ea00341f382c5128e14c422486f717c605e41c5839717822eb438a8e3882f3085c4c58bc117be1c541bb859d03ea515a026c04d26c605e4195804d001a0e6c0dc826182d20854215887f104601ec0b681470a5e112a0dcd593009905e629d804d81ea00341f382c502f20cac0dc804d0aa21fe41188413182e2e8c4798add0fbe15a41fa8bc9176e1c7c130404d837228ec0bc832b01ea0034162839b0ad614ac026842b117e21fc43d890510a616e4159871f02be218c37b954f1c0d16e619580f5058a251c37b8f5b05c34ba470341b982f20cac07a800d07ce0b142a881b9015208c42098c1717461f7c2b4807b0c8a2f247d5815f05c1104e20988be846308c453041b9844205e4195800d0736111426d8c1900f606e226dc3e7117e15b426d45518a8605e607a800d129215440bc8531009b05a41ce856b00f601322a8c7ed1c021d4436e86e907521ab20bcc7ed001a0b140bc839d07220e1428a8a530c6a29520bcc53102f1136e14f9457245207e426d4179801a111411083e71bae16e42b6855102f201bc14f45b9844222fc73984ac8aa3306403d83f70fb20fb426e8bb717ae043c386444587ce298428a88bf034215b4a2b41df97c629645f3821717d60b145cf914d03be233c5f088b3128e112472e44138ada104a0efca5917c6051c5f3821717d60cac8a681df119e232c411885302da0a1c06144138fd237b43de879a85670acc2098ba7180a38d45e7441387f21e046598ace85672e945e68259158506465db83f515b903d607a83b706f60acc5f58a5900f619140c8841317da1f4cac98ad304160a4e930852f17c5064607a82b317d6191452c807b076a107c1db837b17ce1f7410b926117c61c7c0af81910b722b4a0c8cbe717d60dec00683e7129206440a184788323088404e80e50889050e03d82170c8a1f74930819103462f942b78cb50aa2233c46587011046212448288b7272205ac149872d261e050c69488f08b7311e42c5c2c5173e29645f5800d100a0fcc4658bd110a62aa412b86f70186251c5f044799b8e2fb2159c2b30a5e11e228aca6707da295a23cc0f505660edc00682c50a2a371c51d837b073605a4215887f112614ac23c88bf0ad747cc60c4479876a057c38f856d08f2553c78e4479876a057c38f83b708921bdc29288a715520c941938bdb0a3201ec322843d08f114ae0b4839b00de039c26e84ad117e06fc5708ae30c8a1e04ae2451581ea0edc6e3822101ea0ed4159815f083e0edc1bd800d07ce25241cd844509b708841f3806f01ca02740d184ad117e15b452f81db021e1372256ca6103723062159c0f5076e0dec00682b308260e6cac98169042a10ac43f8823089611660a3961a88972b641fc8c0a888b33f405b80e903a608140628125026e009a209c7f11ba10e6e3ef87d9183d0ace07a854284bf08846ac813b0e1a104a026d2b310fe208c45f87e509ba01349c840f581ea097c29d8be681eb14c407a41b987ee0fe43ec83ed176e2b7426e82b317ad03d60dc894704be003429d80f482d3299c1fc8a3081eb1d1c5308c0717fe085422580f5183205a4aa841b98a6206e2159c10f286d0a7e05b945684bf14c40dc89472c6e0dec0dc894702f201ec11841b98fda1ee40dc4231898229720dcd3bb0f95064e1fb83f515c505e6959887f1046130452e8bc717f9057660c83f7176d04c69dd879681eb0dec1fb87d9176e10ac1d3887f1c6e2f22026c147037e2b62006c00d01ea04c4026863b1ada29040bc80bb8a7a2d22026c00d017601340bc815c8263003409881798176003459f93710fca220426088d116822d0c0658ea326922aec4cc8b4682bb2d246fc95f281eb003459f837b01ea18ec35486ab02ba2d343ef82b310fe21ec4828853023e05e4112872f0b521bfc3828b3b07362d1420f81531dfa2d0c2608537169105e6006837b167e05745a682b310f6214c08f886d10fe24143ef80f50c7601341da83b729522d14397815f0e3e229c3d38aa905a60c9459e83c50322064ca23415d8e9e03d600680f501760134af981790176003426092cd168503d61bd80bb001a2cfc0268a41042a108c43d885310da047c07a8b4d076a30f43848b450e3e14a44538aa905a62cf49588b4702ba1ffc5a4415d801a13045a19369168103d63f6800d01ea04c629d8b4881eb00342609291168502ee0068b3f009a0b1406c80bb01ea26040988b4d1b7e57bc12f8b39072a39dc80e91ad21da36ec300950522d103d600680f5017603940738b3f009a25241628131169a1f7c0ae839507122ce459d8d21083e054c6258abb10f2134c1078b47085222044688c9702f337e45a4415d810201fc06c8e77203a46ac238863d02ee1afc8d1844525d245a4a8290ec826314fc07ac0bb00de) (ReplayFast.packedGroup 6 0x46aa149c1070139097ea6793d525050976540838514e5077e155819e8373077c0dc425996ee2a2a102cb6714a1077e5b483f907d62daa0dccacb157a2afa0c9c3d706a1064649a8da082f3298460b83a117cd05c638d80ac82db04b40954169926a03b20a1cbbd02862eb20aec3f1175504b60c9956317d904ae0b88bb6823f15ac5f34045808a0cbc44e40f58d263142061c39904c22faa05dc4f9296d02be0b48a58815310443618408809b0e741c28a54801b00341f3804d167e02bc054816d169e03d41f3894904ba04ac59c81a12b0902a60268b3f001a0f9c52080bb169e03d402680bb169e2cfc1628b37001a16640548b491686030c59c83e907262cf4959930702ba21ea061c04d167e02ec5a7859916921f9410a80af083e00341f38949018610ac2a7837b169a2e2438a84828187013405d8b4f0b322d2459f8215015e00341f3888110f62344429811f0186051c5a28863074e0e6c5a640bb809a2cfc00683e707ee0fe41f68b3915762cf411081a1287102be02680af017601340068b3f015e05b45a783e701ea01340068b3f015e05b45a783e7025a2ce41f48b3d260a2d02096c949025a34844b7931506f608120b6c22507ee0fe41f68b3915762cf40969436815f0134057816d26c62d3a0b6c04d167e00341fc9593157502be0268b3b1482051459f8387042a00341f38b492566220443d8853015e030c07acabb07d62cf43b083f505262ce2061c2c5009a2cdc00680a916860ac46b98295077e561a057c04d16922cec5208145167e0e1c026800d167e2d3c1fc8abb07ee2ce4959887f104608544a488bf02da15b4037825e809b013429e804d001a0f9c16280f517ce06e45f587dd015e2eb40bc87e90186107c0c881df15a60fbc5e887610402115c6d041df801a0f9c4a4812b03ee0674aea4191858a003402680f503722f9c5f587dd015e14ac0bc40c3858a003402680f503722f9c5f587dd015e05e45d68399173e0f9c5e082590322215c46780c317c202a456983ef13322f443428be483231c1c433890506b60c143954179975a0f9c4a48bed07e20fec56981a102f204ae11286c501ca04ac623417997d62eb45f686d1173e05e42998be2815f03d4026829f03be18ec07a819117da2f9c0dc8beb0fba0b145cf800d07ce2f0405782591216240446888530826030c56980a917c1104e108839b882e453214fc53317ce0e9411284c1026a2f8492a8d0d128d09760a98d210b69077e07a8479032303d40dc804d001a2f9c112819103be04d492a41df97d619143ee80af121613044688be11aa23a8c569419187ce2524072807f0102348435f877b15a505e65f587051b022f0439582590d9502be5f58d81015e2f0207ac00d07ce06e40bc863b0d56077c13080f503221d8412e829f015212b212ecbb707d22f5a0c8c26107ce1e6c2b688bf0b3e06420efc1790d561aa431d81b9009a089400683e712920b14af780f504ba02a40968d2124aa36042568ba3182e2f240ef8bfe84bb0f9c12e829f1b020e7c5ed82e32a310a7e10e88bf0ada1452149c6f91b4105e60dc800d07ce03d4149826102f2104c0c8417983720a4c13080f5001a0f9c054841302f10a4e6e380f484bb23cc56e8c170296083c1cf87df0c8a1bfca6841df84b216a442d80c282bb0a54af240f583720134006839b02ba15ac0c981df043a20cc1cf842b117e21fc48286450b521cb439787810dfe2b8c5e78c9d07d603d20aec1b9009a00341f3825d04c204bc47c8293117e0572149c3e70ada23f434481a107e109861c8839f177509760dc804d044a00341f389491a4204b492a8d8104ba30641f6943717ad09761f38205917e15b414f41df95c20fe460f409787d6025a0dcc53f009905e65db83e917ae4c14aa8414387f22b3207ac2e317b9013607a93630286296407a804d0c762fb429d832b17d61f4cac98ad304163534149414381ea4d8c07a800d02860cac1cd82612b2603d20a1c53b01eb0134354863b001a0f9c4a482c501ea29645cf8be7042e050c5f68d4d09b60cac5f587dd0ad249845e08be30e3e052c5e8817915a60fbc5d693850b362f7a0bcc0f502862fb40dc8be6828703d45f38a59009a00344a4814315a615d41f98bd10896398c1da81df0e3e057c2c5414381ea2f9c52c8217009a050c0bc832a828703d46a68be704421f5c52c8217058a2e7c026863b001a0f9c12e8beb028615a49308bc117c6107c0af809d040a3bf49868cd52441097610b8179ac6e192435586a91292240c23d8bdf092a4da470b8be517a215bc51688b9196903d602686ab0c7600341f3894902f209742228a3b09ba14542b688bf01ea23cc36785518ec2368228ac3e70f361e743b086cf2b8a2f6a26ec3e709b724d43a18da084bb0cac1ce83910c92191c12e8a52888b05e4054804d0d5600341f3863b129211141188215095a305cae286cf27b112b645f856d2aa22d6414f4445926a1e6c2d0955082f300340bc856b02d201ec3f2839d09ba22fc0df84c115c62b5456b9369287d05e6026800d07ce25240bc832b073a0e441c2851514a629546748b8482f30884006844502f201ec256417982f20e6c26d800c82f3013435586a90c7600344a482c502f208542a88ba3183201ec1f687bf17ae2f2467482068aa300343f284da82f3111400640f5917e)))) (q (q (ReplayFast.packedGroup 6 0x22c00686530592039c07295ad01de1c7c0af852f013a1fcc0848da312064fd448780ad1b3e1e7c3b1866b2a3a0652084c52f076a057c38f83b725da52f46fb954b1de656fc0d78e57155103be02a83b7076a022c00682c901ce039497694bd0a861c6c08487d10f621ed42df80ef285e1e7c6d1834704ce129c2ef82c309324fbc15240ef81160034164837b0eee03bc3eb410992024d942be850706a20b8c1b189d681df150c1db83b50116003432980e5297a56b442b951b0fb238b42c780430b961ed425181c30b5a0b0c31c932280ab04ac08487e70dd603bc1d387150116003416480e701ca4bb4a5e95ad12fe0154769859f10b9015629887e70dd60e9c38a8d05189a01543ad9417024e0b0c2e58518825704243f386eb01de1c54045800d059252f4ad6874f0a621e743cb85050b361ef443294b50d321c42093c03f01f621d4197930705e5042607783a7011614ec00682c901ce039497694bd2b5a01bc08483e7082202a40a081f502b606d409387a706f6192c3cf87870931042607783a7011614ec00682c901ca52f41bd87470e9a14c4084806312064fd41b3869911b60224406820729a64f6c1eb8665025504261d3853b001a01bca1781090a1a1414aa8816b09450426a1789172aa103be04580e701ca4bb4a5e83ad0de603bc3f38d41021210044bf81af0a620582084d2ed01160394073800d059203bc1d680190e2635043f386f3297a56b41a881b510ea0b0c4bf83db16c903be1d686f30116003416480e5297a03bc19b8109246e240c0c94109875a03bc19083370116039439d86f30a76003416494bd2b5a50bc08484f50b96064c3de86cd0bd2110490f4109811652f400682c9285e14ec48b921e81df022c07380e525da14c40b0874d075a1bcc00682c9297a03bc084890327ea064a084c3ad011614c429d800d05920dec037942f116e1414adf8231119e042245bc08b001a0b24a1783ad0de61d3407380e525da14c40b080ef0e9e14ec48986f3011614ec07294bd027622dc15c819281df21d407784dd06a1245e1f887870941244e045800d059250bc46784d28327064c660490f92062a94045800d05920394a5e943b2bee177c55495689157129c2508559115521763de82b9057a1e5c42e840686cf0eb400682c3258a0d9c054866512172ee42668bb69207176c92248b78116039400694bd116e0b6490f47138fce4d1c21380ef015a0b0c38983d502c12406284936491c347e44c2912a901b203423048db8116018c6d1869908c2288426c48cf991a1a141fc892719ca133467048cb837a27a245cc1b91326190457d48b78bbe4c6434b48b387a21022388c71101811fe63fc82d087f70fec6178ae707f230e2449c00d05912176a58836307960272180c85d06360c048c9485da2260c148704665932a19921fdc85d19120fec57f485d87ea33aa42dc5ab220d215e2c784a6905b20b481981bf1fed214e57d8b06905b07040dd90a4901b4b9c26c4803a9a61e7a325d5a11b86192a0c9c19305851ffe00687f9a72e0b1a2d4c1f50b51073e0e781cb01391f663d9871f1c591f5e3a88a5b17de2fe4a948bf08f971e2c10042938baa4d42081c10305251efe6648c85152a387465b47b9948a0df452347a78b122a721cbd08b21ee0c1c8c04381872e0e02388c2710e21132e26587a68f6f2eb4529839d16711e9e536839d185d1d467c68b810c7e2e0a1c8c397072229621bfc39707220dfc53846678fce1d42265c39707222a02264c66719b5108e26484ca82d70dec3c38c8d120e126c6e58a3b0d0a0fd4211887f104605ac3cdd5b3153e1304557416b822205aa3ccc8ff0e2d1e1e333866b19811dce32f8a988eaf2de45c044c9a586283c2648cac830306044af4745a95a290221dc43b296d1cb66d1852a8d331ddc1a386990b011cae5448a430e560e84a9a472b933a2dd238ecd0507591c6e2c995be8d9700f43654701873a0e1453d4205840a096213bca5b04ee2d02026c04d123517e61ce8b4a8b672a541ce8c8485bb177c2eb85e70b650b6e16d8a4d0bf22dca16dc2dd05b51ba62ef85d70c9d1b76a5e8819056101360268bc107162962368c3531aba0d3a0c9c66d282e064c15246cf806e3252365c03500723fda265ca0d1956132c66141098212370c5f484c317c11b0e5fb84cd17e91a9ea6988c11c3d1a2e049865f19bd1a265258b61070e2dba342cb1d12262caa12ec25d16bd18f63cc8b310c8a2b1a31ac8ff097918c627085430e3e52ba2fcc3a1172517c6589864116290f8617183e10f762aa22ddc1ed1a1116e66668c8707f22c522dacb1319960fe464245ab8b560c64180907a8b574624183909a8b5307b40e944358fda10d200fc5f5003d166618a8bb48b17054c519456b860a380a05ec037017915a610892768a571edc05c4515864e1d1226ec6c91c95136e0068372895b0ca41e485d90bae569c152449584ae39fa241c5ab2809080e1178202829b10640a6447b93f633fc6414479a5ae2dfa225c3a3140510ee93a82710875111618c831b211d105e19596248827378c25043f18942126c1f6c585094d0fa61a786a706a50efe0098e6487370ddc3a78d0884bb4a9412e432fa95e1dca162c2c5065e0fdc1fc8aea86b706ec572432f98620fec58142c5965e327c1fa8c4885635404496429f988a) (q (ReplayFast.packedGroup 6 0xe940c94701a20a413c0de900687af04bc98a43839e4a0a3c806426184c20e0a126c289051e44aa0e3c1c72641030e33683d7049a109a02bc0c30a7e015a36dc6a9086904c63f481308c83087c99081d48a033b7c24040c38186140402b8e010b7f4e7c38045018186381a237c7e90ffd0d5e1ab8bbb18620e2461543fb87f60c5c17f907087f7427c17e918a872b1f2c22b4383967e2d341ca8b3886fb001c04e8053019e009a1abc38306fa0e5463140c380ae14f406141ff8932033c25e41f1a94a171a061c0c302db003442e409f813e1402061c05701861aa40068afd031e4c8436b81ff02aa192c320406b8b8e4a6403540c380ae087c0f786a901de1e9416183fb0186101c2088f5502964cd42998da681870fec35481ef01de0b0c02b821f0d5600340f8816d138a4e7c3dd8da11066030c593416d801a05b46d087610bde1e7c4df416d82da316a0f8c1ef03e2115c6b5862b27c20d5a1fdc6a903de03bc161805702fe087c0f886ab001a0fec23785bf0c1a490c32880130f4d16fe077800d03c217bc3cf84a1240111be22b820107a2374a1fdc1f102fe07bc1fd860d24861944009862b040212f444943fb86a6115c315864087b7133c5fa4357897a4802195c0ff060506be2308d3d003606ba060c46f1976333a02bc0c10e36015a060c0c10a76015a0ccc3570b7d030602b8199018214bc5c18b6d14921c245bd420988ca3d320ccc1990182015c9c6808d0e561a7c7c089f51b5a260c44488e50c4a171c3b783fb08223e7a0ccc0c12bde003434f80ef033218349218651002618aca178497004231e445d86da8333015c3f880c10a5e00340cc83e70042189473041998a5e18ec34385c317be296c5f888bb065608245fc87df24c1030642b805787b603043f6819907b603043f6800d06e6015a3c0d1cd23a61e048e5424984922982162c3d70f5909265f383871791047642984cf058903061ed87370d521fb40068373021202b407780c118de32e40f981f503da07f4495866d023903061ed8649001a0dcc32386a90fda1cdc08480ad09ce030421a874310ea0dfc046840908fa0be40ae88fd049121d643a83da912722ac90048758e6e192400683730d52191c08480c1086a1fb43a180ad10ea1034aaa885c90eb1ee49218149002a31b23dccd990f71219632f844a90a726b4ae189b08db73e84796941b1f490f6e36d83da8f6f0034948920088df46d42378fa08b9b00dc2e64763806e123632f85cc87b7381c1ed95ef0c1a00341b987a5032a18ac2a1848d0d52490c009885d094e0fc4279819687b70f6c36dc54310c624521edce0710a61aac354800d0d3e3e044fa86db1b5a57bc2a185ff006e218c940888911ca49fc3db934d117626fc7b08763130a115c17b83da90bb2fd426789d490a7003431947d98b3a286a3ebc0e113750c16182831d20dd1b8e2b98cf68d0f142428383528cc71b8c37a819488971804343824a87473ebc18f8f4686af0d5c1ce844a82c305841d186628fa31f4418a82ff1ebd1f467ce82fb1ee51efe8be90ef061246e23dcc34b1c820d4a1c0c60112ee091a1bfc37f07022d420d5d47f0355198e3318da515160fac53f47b7a1ae44dc13f8f8482c32bec0b047019b0258a212cc6431835081612c870104091eb6336876c8f4f505c100478781de1d160648e5288b757dc22d472182060bc238dc0ef0e271fc49cb471184de03ba366c9211399192e3158d3c8c8312f44df46398c723cb2130c26101862eb231cd025051a40122b4d26b0ad118ce5a484cf137518c625e80d32729116e431845b145618cc1bb45cb8d3a035416145bf933627341d089c08b730ad407744d9815a136439045b581de0b4406482c28b0b50bc165457d8afa3db413e8f7c8afb0a2414190ce8abb0f540d7442581de0324aea44218c1a4cb209ec5851ab504a609e812887030e043dc43f38572566a1bfc37f07e629ac1c28a6887e70e741c58c2687b73d847d78309063e3e4c5748f468723585487d436784fa3d02197cfa90efa3eb2164cb1b21d90b1e30584a68463040c17941c38f6e0e443a241b591fe12da0c9c055250e0c8c28180ef0082490c974817b06f6225ca178193076a022c00681c3036a138440c94af1b6652ec38d84d30b7216d43ed87d6838701549748857036b01540c983b5250e0c8c318419380aa225c02092430e9a064c29d80ef272e05020c9c74d00aa225c07784210a06175c020924325d21fe4a1780e7297a1384209810082d706e44c988b90c8205864298c6907e6329202ac05502131084077c893058d015602a83b7076a022c07380e525da52f407786f926c200642a1871f02be02740848337080a10046ec8c4d035e172c274851882130ed404580e726c2150c0af871f076e006437c800d0592039472b81092a5a0b0c487812b8bde1e7a077c055076e0ed4045800d0592039c07295ad06f603bc40a8337064204ac38f815f0a5e37646e6809d0fe60af42e580ad0aba129c28c8525028350bc90f412b87ce022c00682c901ca52f4037854302c2215c095942f0d3a11241a382670586513ca0b814109b21f443a887bf02d6321c63f898f150105ae8718425152e2a3c43f89050f590586ad6808b008614146e687b326c904ae045800d00de1efc2618127994e32bc546870918f903be02a83b7076a) (ReplayFast.packedGroup 6 0x50e0a68bf48283029424b412d8e86194a091c24d1c8d040e2b084988147028c08183d519b9043605183d529da08c203fc1710a59005e4c9810901ca01fc29e8ab9002e0672083c333020e47f42fe91fa820f17d42fb91fe818f17f433d927b24e503160968142810302047cc84711f2d020623b8473231d01fe48f8107055601fc0fe80c5018e17b4072933c80ff587408382ab00fe048c48f85331a1a00340c1853d081e0204392834d0c7a12840a080ee81035874083807f044a1b14091853d123e1a1c9c2810c80ff048cb0e8081020e0aac03f86bf123e060c0848ab9033e2b447248348833f1c94281834d0bb23922091c91f0a6658740918d0d0102227408381830a7a103c00680ef285e241c1648507094e487a091d61d01022274006853f020e0aac03f86bf0306247c112810905da194c4e281a7211646ac812839706b5041e091810701ca04ce0848ab88247041c1ac8109048a04cc0918b8b129a067a1acc40f15fa091648f8c54820f14f408341a7848a2372083c721026a14cc00680b70a7e041c1a182f7046a020403f82510baa175c1a38d8f034e14cc04082510baa0d1c2eb800d0ca608d403f840f02c6129c25084f3014a245c330960701d6157412283588abb194c46e83598be63f4c1ac90a7247647dc91f91ef22ea455c01986b10d150d66232840b2159096613e9156848b1cc412c410d801a07d429f82f703f207dc48f840f048a57ec43c810c820f247c3908107016d04363298b170b461d444704107810201fc0fc81f703ea089407782a9125e043443c87331a3e1be46b48359020e1e44626855d01a20db442a4359826a14cc2078d6906b21462122c40f094e128428380a51b0a09146b44721816e101c077810d055224ba2d5c5ab12aa216a1f7cbd107de2b4a125c30904951a6613382c30b965692207c225123e103c0c7808100fe04bc282853d18ee005e00b894f099a251a0c7c12f031e141450d440f91a60394207810911a60d142ee85d70baa0034040807f0a6614f455c8347034f069c90f4685a6521042207c8d30882103c04082508c7b0b944a0440f8a1a234c0bb853f0a66141429e8441010201fc48f850b044a0394084809d081e36141a781031002009a21cc93b1abd103e31e80e502ee0894084809d001a06a4040807f02c6376c052840f0c225744b038ed31246242c21c87c720a5103e0728177044a042404e80a5001a036448582c90d0a31ec20785e3002e0e6433087cf02061cc47b3440f814a1ed4925897f081d18f608480e5001a06a403f822502c61ddc686869904ce118424385e10e42242c00684390c7a414a469c225123e33f40c7c50d031d10e648d843911a51d9e084809c8abb028c2ae4563a8aa17bc15287670ac5264e1128991931203a248fc91f13130324077491f844a063407448dd8e622d32277d53317ed06a630581a886b30d64277463d8e62262431e47c78dc619143e389910c7913be11d88dd044a13bc48f8660927744ac13e915c91a743d48bf91c92112357c46941a99a1614aa0d2d441127504360d481a4819f07f408680ce932315cc2ba8b8c931f4ab41b288c0931b03844ea498b968e2d242b78b4e92cf27ec45f8a0c92c72c04584456997f62b544b1896717a615a45fa414d829a2b5243ad177012640da180c30110e9262660b85711821135e58f8498883b107426b497b975a22fc5db497793ca22fc4f5414d97862fcc5fc814d17e125d64ec89db0ade2782461c8c3146925ce2ba8a1284f7125413d4785926e1e124b7ca0b141919fe53a8a84849b09347f1828b1ed919a61618a3d01a118760508634852f0a5c33f44db89b6187215fc669057d235e05288d692c308ec555495786e600344c6495186e600344b9494786e600344a843cb8796359216ac7b305a909a61858268928308946f3467f8e2a349a241c30b0cfd106620c8482927f1f9c709493d97222d8a341c3871c751a063408683106d24ee60c8c0d0ae62b72371c6e3165a2cd42b78b2885f30b2495a82f8927324b40e081bf1fe50fce1f980ac8dc71b8c2ba857119f524b684091a9037a4072494c0c30159200e40185ca91731a7406a88b8924356045d6435bab020d6a15fc2bf2ab911160708f7285930b2449084451562413a222c311061e416a164c2c9088a43ec18e904c924f0c6c8e841718f6605c210dc21b2abd2486189830d062a427a1fdc3fb19310e361cf838d13dd0bb608182ec87d757344d789f907d626e248ed099220a0c7c8f3467d8cfa40b248dcb9b217912e60308cec834f07dc0d384b881a71e7c37b80d2922f07dc25e8de09227033c25e490fa1220c7c8ed441d883a0bb2481c027019e350a480cefd1a2520ce00388328217042c23284731a8911a68ed91df08d23efa449c89308e211cc7f548fd81c25412371c6e31a01236e6c583b4919f0d8471840d3897212dc069960883a707dc0f781d291730f644b2809c916f3fac13f916291273f3423b91fc90fb133c26689ca819f033c4ba40bb8dee02ec862424b9d821814125946d10f921560818426839b21541d741c9839a072404e4875a1fa461c18491da87b302741ec823090a706ec81f48338a6a11723e5c0e1200d1f1e5cb8b9488fb1d8423e47ad9ee644cc14390d480ab0eac02a41718f761f0c3e381708f4f50bc91b85ca8e37))) (q (ReplayFast.packedGroup 6 0x3460a43eb801a1334600426d843e31da12cd091047311c484d418f97ce30643368bd682ab096488740eb87d6133c57b40e3a5d20d3a06ed0f708d643c2058c21f031d009e01389552155009e013860b0a7202c4013815508da3d62058cd0b215d009e80090c3004e42cc3eb8f590966416c01a90c10bf61a8c611825f15da03644b14027a18214e486186a3004e42f424e8bf6804f43043eb8f590966416c0218027050218f48314027a1821a8c3eb8f590966416c01a8043193611ac248883b108220f4857865f0cb6196442288a51022228c472806320da171c11c80a70ef2009c07585cf0b9213d485c865709c61394254851b0ae615bc2a484d504ce02c406e80e320c6001420c826c92c71f5c7ac84b320b6430414084b920c51f5e23b90c08a73258c29c8f59001a1f5c800496392ca430429c8f5912c6418c13f905b25d211cc85549658a723d64146905b0a723d649748475215514e600689550a7242aa4b1c1551eb203bc15482b520da430c616900092ab11cc2388f5902aa430229cc5391ade42ba29cc15508d64302259c04102aa430497490ab08ce021c03190ae82ab05544c0905a82ab1f8485586072186258c800815520c64e7408282a920da0a6442792491022238c6b1891282ab1afc4b1808b115205542d18965132612cc11e8dd504ae4e4c29b85391572423c55687a507d209f417889550be5258e3f089632155264e86189650f3e42cc25487e12156181c35f92792506238c92794c5200125963f090ab28ce258e23290ae8fc31afc3f0495585f6007a4a7ca11134627ec3848a08929b163c2a14699897e4af45fa406784ce172c033869882b3056403f4947a72a015a4a0c50300ad056e0ad837092770b44077869305851e063c091af23521df48d64923806e2c6208dc03b1cb6046a36dc7370db524867148e2a923f005c1db491b9f5e0c247c949178c061b62122c2452151244e01a8e26921f1a8c87b47d585ee1f54164490b86524a1a483c96325e9238609d834e916b1e4c3334643a5ee18349af811884eb1eec3d9849504e911ee3d98365083911e63ef839f29a1107e03d82150fc6190cb16841e80b3016423d839f08f103460118013053a034242ac32306c22df2406c6a30b8d18f603080868a57005c0c941ab837612fa08cc6532672015a00fc1ab233e007c23b8f9c803f406c0d5919f0a5611c48c9804308d6465c042818d230a20348758855227a060c83f85fb116a468441e88e510822074189803902c6018c1b9813f003e46648b380a7004e03ac08c452b8356467c295846b232d14ae31e852b232518f60d58471233d14ae00b81ab233e11dc6d18f9c835714ac7ce81ab08e6464a0d5c50d035514ae42d81ab8a5618f44708f9d08e6464c305862b04b622b429881aa91c318f429586bf120e35bc250463d8a5641fc42a913d101a43ac31e8f9d0d7e35bc470463d8c7a41fc42a913d101a43ac13f84732326127480d91a1233a038430095a88c7b41fc42a913d101a43ac4838f9d04fe11cc8c9901b01c246843009503037a18f2483d07f10aa44f440690eb0d7e4a4c470d1930c0e169c4478843116a4e4c8c2452ba32e11948c991970a5611b47ce48dd8d7e0b4245ac27d1169215646e919f11c221547ce88f38d7e4e4a42ac8552035238680d918501de0ad48b382a910aa3e7403091a111c2021a46ed1a101de0ad48b382a911ba406a470c80d21d600fc80d907f06264b7246ec2992492238c00f48d38e2a199a43cc3a704c521560778879234102263548912810f021c00b8088901b203442a84731f3921e61548c2d0b72459a42dc6bf1afd215642a8981233d21569748471232502160318084901b4ba48c947038c1a18ac38148018e9e096a3f0cd6f0a55152e072854a8fbb1ecc0e64305860a319c84747cf8f662efa3e3c3b72a5e0ed23c8c00d26721dee04580568ed701dc4e147518a4e1daa399c60b0d8d1cc603d8a5286bb523c9ea835c8873357c8a3843887eb0fd425f41a983ee06840d4462383ba5154a0a42ed83ae0bb22acc01705a112fe25f8a31002e26ac29e84cf15b912fe39884bf15b912ee35980f11885107e1ce842a840f1fbc103841f09764d9438b855904ce203431183cd18dd1cc6398852f15b21c2456947318a762b8225fc4bf099e00344d54721801a1b0a374c4cd169104de09b80ac8d9f003448546bf8d7e22a400685310ca50fcea0b83f28d7f1afc077942f09df003427744cb89962db4524839316a91afe00686e9002e52f4330872d07e10a6e32f829a8d171b2c367466d98e64a8a330d42f01dd193e3028607237118f6282919c8be72d6c26789bc8bdb0c2ca0f45dd831a064a2d1c015003a021a067c1f7019d09d61b482748b432f842638be8854716843ce41d98fba168a0e8c4cd11e504de33682a2824b08840ec8125026e07422d1c7e118351586305844688fb1f9c466847d16ad1576589852d899a2c4225fc4cd15bd103e48790fc87df11dc8fd43d58a5e36c204ec363021a02721add56b17d10d66ac083ef12410bb61188378858b005c006879a83e707cc16280ac849b1dec5f64245837640da0efc315190107460e881df039106a66c482c2820706a4a4240a5897e02940818964844b49f44c1419f8bca1774327419da38a09f46a5412b82561e9a0a6cd712221) (q (ReplayFast.packedGroup 6 0x7e2039c33d066a01cc97491db012202fc23a91ea817f0cf419a807325d21774381846880e7177419a92e9197a0bdc19a8209010202440d992e90ab607140398449017d01ce359802d01e2260c460840b0236221c445877525a623b428f85ed28e610b423a80732a3e03e49d041c5a5d2024419a847323b106ce04c8091036611cc024884a83674ba445e40bf8122026419a84770486475438191d68123082404080990bba0cd419e82f706f6090c2bb85c71f7e34ec69b855b1f6202fc14a8f2f007700ec21686b301e223044c1840b02361dd43b888871116082c0d992d311da147c2f69473028a4f14383887110e621bc43381e911be0d7c048865904d102fe2ee809904860cd42e38fb10aee0cf47df820900760bdc04086b309fa10b42ad8d371a7603c4119837b1f0e197c939840b0236221c445888904164924969883711da239428f85ed0db251cc0a283c307821dd431081c501f249fc14c80bf0d022512310c70b1056209c43388d90c420d7a2e3c5dd067a082404c80810aee206c44d82f704863f34078876d0b8e226e17b85fd0efe15ac2fb8f289037177419a833b10364cac0ed84be903715dc04c82430412020407885dd067a0bdc40d8fcd0bfe3cf40dd811a903715dc04082f70d6617f43bf881b11ea1b6240dc5770132090c04085dd04120bdc452881b1e6245c444d8fc490371dfc3598917118223dc47293331e66534c2aa854524d23cd22bbc099048602042ee8209066a0cf47f68fbd1f96236c464881b0aed236e0dd8f3a913715541208fc28edb17fc08d45f7806606ec25d45c783763cf2040c0990bba082419a8323067a0bdc04085f70eda3e54024801f0b8e3e5a3b6c08101320c8c121847308da1c0c8c645558aaa534a2fbc081064602642ee80490e0635d22e3c77f018e3caa040c3230bba4ba404044b18a3636a21fecfb9093a3ed2199c3fd0bd9090632e809525be4f54258410b83764e0204cc5dd067a090404c810b25d23f32085c4770216090404c833d25d247f204cd2e90132042c45e409986661dfc10485c7005a02642fb82410eda0c8c17b889b0976406244dc77f0d4658cc9c045c786660264120810b0bba082419a832325d23ec47cb877f0d46171c47192d30bda0ee41dd942d1f110cce97480990482177423b8fca81330904085809925d247ea04cc2410216177404c92e91f910266104802d0bfa09043b6810b066a0c8c17b809909761dfc97491d6813300b42fe918f23121dfc04c84f5233509063b6810b0bba0824191889b24e6223c40f88c9048211cc7cc42418646082444d876d24e6223c40f88c90bba090423a8f9a8483236c104889b24e62224472888b11da042c19e833305ee1dfc36c85cf0d46090246dc10b087a22f62ee83352be5226e085833d087a224e2ee88928edb042c2ee833506764ba43b6847108e64cba0dfc89b037e06ec820489ba05606f48f248538efe1acc36c885311ed1db63b6810b206a1db423b85dd1e61214e47285c690970cd4813476d821617741048335037657ca2bfc57f037e06f4814457f90a6478a28ec12b01dd042e381810a83f3005c67e88da82174ba430685dd066a0c8c0fc94b90e9e57bc3d286511096571c3f884a70942042c2bf82010a3a1db2425c60d06461d3c99c884b18e2150a425c5dd03f21d3caf7810b089a516433083f08c07086438384788ab717f430191d88a3b14741ee41f9913607dc30681f90bc2179c20984bd0d22261a0fcc60d03f2129c250855b03ee08d431a924b115603b420985df0ca1031e46085cf018d2036359884a8faf14ac1684209a5d21f5c19d82090bba33ba024c60d0092111a104c33b11e61c0c104880d08da258a406d2e92141082638188f3067611cc10447d7867a0cec01382f70fae1dfc49c880d117a23062fe86d9269e260a45ec80d12720cf419d80270fae1dfc2fe82f70db211c447b8ffd11ca11cc2e38f230d3e506432b480da5d224e419e833b004e1f5c3bf82f7117a429c2fe880c917b0cec3818909067a009c3eb833506460bdc45e851d8bde20c4460851c92c74ba47a54955a9a623042f74939867a0cec01387d70efe17f419185cf0d661ac47f890790cf623a4446898309ea41ca484c33d0676009c3eb877f0bfa0c8c97489090b9e1acc33d8ff120e623a4496c037111a10fa484c33b25d20cf401387d70efe17f417b86d911f623dc44688e50cf619747fc8983214522f68398e0320d1228e92492d30d662422406c6d911ee239440647d786760cd43eb804125d24244043806308ca424a422c063010d1f5e19a833b1e924ba423990908f834ba48484779801a52e2387d21f26b6579a364c0430c791af607886b31af51a2e00b8e2c88ff11fc66243d98f820f62061c7b1018511ee3e1847a810b010c042466d80ca1af232dc43d0d15195e35f808a843708742db8a3b002e086a1e5c76907950b5629f82d487c3254c1f043958f1e0e521ecc6c907b1030e3de80c2887710ec431461d9482005c4dd45c99ab203941f592350f7a38fa2a4cea30e2e368c25344938ec2167c20188bc841f126430e8492841b082c106820f134114e629c91bd08da3eaa29cc46b08ee3e8a272c017075913561e78c8e896724e4496902303764222254c1710e1e150a248c4cb004225a412e4419aa2e38221f5c3eb2a62) (ReplayFast.packedGroup 6 0x142c061436386fa1e72061c53d01860eec1cb40c3877a16541b18441276e0dcc3f583970f2a28bc2e189350c5a14340f783b525d224ec061834e878344940de9054877b11041cb93b706e616543f583bb0f3a1e549948a2f0b8618b449a85ba877753046f64397a76e0b421cacd17072a009c183801e872b0c246fe4363a6b616543f5836306fb101c3b0879486c716543ce419d833a45621aec35d15690556715892102a90d7e1af827d051645821aec35d04fa0a2c80a435fa2620a14869435da01a0a148014109821254ea1a8c1090ea10cf60848832867704242a542ed82120bb219ac10907e5049608481248667042423e409d82120272051c10901450436084810c83e704240f9432b821222e2191c1091201072608481c8863b0424195430382120e520d7c109035d0ba6084837c8187042406142df82121362118c10904610b5e084864a839f04240e742d5821213220b4c10902d10b060848c4c857f042416a42b7821235aa150c10909090a6e0848734850f0424591427582122b2207dc10901f5014e0848052800f0424003426b82121132134c109084d0966084830284ab042412a42538212094a100c109040107ee08481fa8203042408040b3821202ca056c1090159093615e914e848f00fc40c424582121fa43af820084834adc97b8011128d08e64e084c516dd083659284cf1fad082627c945482fb0c5401341378e8e1e72085c87d139213445c74097897e025c12640ff8212113a076c20b2a49027e08480ff064a11ec04f874b02fa04dc49480ed0656042c1b18d2e82fb0ae4077410b82121d2c19280ed06561d84084832501fe11ec23f832b131e07ca04fc32501fe11ec0be809f064a0eba04fc10906c6027404f934d056e042c35582a082fb05f41db41e789a2130c50340c7a8aa17ba05fc043108901f618e877f018d01461a8800b06990016348942f0c61000e0f3909b038a42447fa80030fc23d22001c1e72136082484e904f0006326c1449081038a42440028801212500160708209209e42740018c9b0512420403782e9250a00d40e2909103ce426c305805120ce00143fd9094800b18b4002932280a3014421780e1213a0824827800319360a24840928505ee01bc17480350cbe30cc61680bf07720aa44679070800b042431682b52616387c13a83610eca19940fd92b880072104408909d25c2419c104904f251e00143008035184642540708003270220f4472883f11da202441d88a5038a42440f3909b0c16083403e846d0416424c31593230d5e141428584f52132009c84b86d30efa026c27187db0b3238f2119c06d0f5d083603781c52122079c84d860b0412413c155828905d2420499c87330e7222b421a85ee83cf079c23b8f4883cf071484881e71ade11ac84942098f82071611c81e708e63d240e2963f209e23cc96382c9130907162398f49041226042398f49041201040f3909b08ce0712104d04f20be11cc7a481e708e2426c32b8465212622a431588f30a6e115c84082c906a609f42f9413782121ebc15a801b04ea04da101c60b1a15079e0f3909d04063d2410486a32136182c106846d212508360068d0a8413005c0068a6300f62d2a101c1e7002e1afc84d846b1b46424a0f3c1e7212107e6a8589dc83cf11cc12c86bf1e910716a86909283770af49ca41b78de6575a0b2c64508f1045e01a860106b901d60de831f103e204c42186e5022e01d441a411baaae32f2085c109057e04da083c2df1de903c61068d55118502fe54c82d712b50266303803d048e24b44204091802e023e35f8e2b08e21afc97680d91b9243dc7158ab5006e47149fa808f29fe47444c2808f21ee0bdc18c8397036e055c1dc83c90ee645ba047c26b20b902063f6939680e7002c046404980f201ec4d1400b8132023c0248073010202fc005833b0489020605f800b011e0204974870323e10206974809100a210bc05f800b041200b404080f10466026419a832305ee363481b8875012a25548fa40bf88e60242005c0bf0412046c47d888d25d249cc0408073041202fc08d88f711ca23ec40882f7011e1834083869f001602442fe877f01320cd4191816501fa042c4aa902e82cb042c80b411b85ee020403980bf0bfa2032005c77f0bfa1acc1dd865f0bda228c42f88f5109a1b5414d87230016193430b8482820f01cc05f85fd01020bdc429408f811e0bdc1048081012201cc974833d020e0fbc0b281bb01e2046a0b2d04308ea40da047c073017e1dfc19e92e9020e0244040820905ee023c2fb84732069023e03980bf067a4ba408380810122082417b808f02ca11d42b5901682cb1dfc2fb408f867a4ba4083816505ee082405f80730efe02040dd8333077232a43598091005a03c41198099066a0c8c4aa85b910c20aa40e2804f0c3e0a1c7e8894b108e080c41c808f05810716120915482cb01cc05f833d25d2041c04082090122026419d82f706f61dfc359802d01e208cc25d86bd0db211d4416816511ea23dc6c38d8325a6239428f85ed077a07148188555205e10c432e8675106e1a84340861b0c3e532a0e2c8a50d6608cc21981e728de1514a69902f0cba19d441b86a10d02187c43540bfa5d202fc0488099067a11cc4c69038817f4ba405f41b38bb6160205fc33d112600342ee8323046a18343a782a1265a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf434f84ab04064212181c609089d02f67f980bd08e63d1a05ec47121162604846843d209a0c0c05e8984860711c4845846508164212173d2e9209908961e48394817b420c013904d0c0a0b241ca80bd20ca0f242f790871306025432e8889124623940d8867b0ede1f5205ed083209a009c30282c90cbe089417b876f017a1fdc0d88ab284ef1b5c2868056806300dc018803d1e4907ce0f980b5074507ce7b092671e7d06de2dc8dfa81630dec0db891503e6218c32b80b100ad0816006860b0ef507ce31681b70d560dec0f989150d52085432886090c16081438f9543015a4b942c1954b027628844b64205a71a150a0f9c72b036f070c1bd8215001a1aac354864906060dcc32380ad09ce081417381f30e8606dc1b5834d02920d2a0dbc37b001a1aac354830306e602b410282e71a1e24ac33581b725d2128413b41f398de32e40f981fd12750b9e102800d06e6191c32486a90d560c0c05684e7042a0dec07782e718de32e40f98d9c85cf0dec00682050c8e192435486ab060602b410a832d05ce0d041ba87d90a764802196c5b90cda03bc3558481000a0b54711806685cf1d0c47086470cda00341b982e706d624ac0e7866b27ee12d2102c6a9001a0dcc181843506f60cb4077812b07ce085410286470c921aac05684e70a7609241068d93142d0cb637986a9001a0dcc21a86ab015a19243dc92e926862502181c6a90f7603fa148c7cf0ccd064600683730321085610a840503850856a06859f12621caa0f2c215065a2b040f28b0d0e0a00344d9816515fd08565898215065a079458687050e462b042f88d79121a220c57f82151b7232841ab89b2842b391419641e583ca0df458841e5865a2bfc3ef830315de1c7c0af87230a6e28dc10a83a1085621fc43d8823109221b41c7800d0fe226cc03b8dcf098a07945858691015a1d4c56086450522095c4538aa905a62bd4aab83c4871f14dc1968b130c7e2bfc51b83a106062bbc38f815f0e462b04329807b083e095c4318d091552064caab8fba86070e3c51b8017060626ca1c7c32d0e0e0e3c1cb8b130c7e35e4486888319422bfa1cbc32d072e1f7c57f4397865a00344d984550c8a2b021bec4cf0a5a26cc0068b1286af005c51b432d865a16dc2ae800d1366133c1964349926a03fa196cb150a762c42181c537099e2c4217acfd523a1020e3be808285e30a1486a419d9a960554145846503390b7e29e83b6857f0c8463842af907e173c3fe40b1a71a02c42a1423b807208ea156c6b510160aba13dd00f1ffe411c90d903d047720d4420881d1076229418f843724d215cc937417d92de49c44d989731419053e062943102b9050e4f184cf06ad02d6189817c8113143c28392c711e6142c3a1860908ae1e943c8814f0a7a08ec37e808905ee18a400681fb016a4b9c34f83ed164215a205ac3d101de129c3d3920081131d0c3d2860904761bf428588f30f2214f427b84570a664b1c0a7868f001a168c287850704f602241a482f528aa1aac1f78133016a129c0a14089808218243a1850b0a0e115c47987910a7a18ac00685a306e60224253920084f723cc3c881890c5223e438692e703f508ee28588f30c121d0c3c892c7029e143c28386f9060627140eec1db06f9044e00b83270559035e36087930f1e1e2c11d80d70226005c9b286f503ba1c7c13088ff0a164f84aa841dd9c22150a089c78f06061fe206bc11308ce035a089c32d2922100c3c986230f1e4d9425f845d0a16129c34c8bf5175e2f7c4888bf881af1b0411d86f501ae1d6421740d78226035c196949107921b04178801d298e008c0ee879309f61e2c3c7823b0dea0e5c13083cb0586198c1008e010599035e360832d0f260bc4011801d29221e3c3c5823b03de035c2e187590796108c33182011bd9044e360832d05e2007401187930c4648ac285878f0f1608ec37a86eb11fe098416f942f036a09ec24c85df057e0b3408983b100ad0b7e29382de88cf142c3c984a688bb1e4c3c58e1088b3125495d444f8e864cb2226c50b00ad0ea60068373075110be1d482cc885b0aa449785e880770ae4ac74029805200ea0f4c02903d109863c7878b015907e60fc84cf09a230520e1c1c30a7e0982213c9db002e2982212d207240636a485842558c1209540ca440b8c56115a1a1c34325ed0fce0de88f1063e28521f7cda709ba02b212ec4cf17cd081e29e8656800f0fbc12e8017084a52f41bd840b000e010c15887150041001e20583ef04ba109400b837b000e138402f8cb90041001e1bd825d0816218c1f983ef084a1afc110801702aa0084265849108ca11c465c819d03ea017ca6480070c5e081c5fa440b87e60fbc12e84250d7e005c006837b00c2581c01084cb0922102c261842d073a31f421395e8885b005c5468a93084f14d4103440b802e00342d943f387de005c00685b72bd213341ce8a9487df0974212801706f60fcc20588630a86005c2cb87b307dd102e212801727b620621f9c25d002e10941bd871507df4f6c36e425d802e0fbc48a825d07e6133433f43f38fde165a12ec01704b908c60eb823087df005c0068a87002e00341ce838514ed0f0e42d8118877b4eec94d4007800e11720b2c21902c90eee10a814708b2208441188b110fe1e842914397892a09ec0ca85e90ce10df625984be8187) (ReplayFast.packedGroup 6 0x1ed434880550a7a4de404540558a1614343f08043010e01840fe879d02161a2c081805513162474367420180862a9c04341fd8bba055a0f3c50d0005036e1ec81fa8107010431e403d847a0f3c144837b054e020c31682ab03ce182401e831305f6000c7ca86c101b648ac1b681950ed207ec181403d9f7a0c0c34f803c83cf0a2411e83cf06f60a9c0418fbf062a129201ecfb1007a219465e82331f0d020e041850503cd020e9638fbf062a3cbc7de8605250a20fc41e88ed11ca020c7dc849d027e3ed20f3cfbd1f720dec0f38fbf0f3a0c543be834d1871079e28b80d183b64cac0f240238046034417941d183a2573a0c9c21b14022c0a0bec803056a1e9a093c311061e009a07cc7d324c103de305933880d323bc07c80690cf207f40f6862d046e05f4006939504f21a4c1aa815f06de0daca648657024e183492192e900261aac0fd82a1000a22ac22b865100921c8c7d78f931f4203dc7d341278c5a5324034817d04f20dac33c800d024e03e40028457069e273c2628bb082fb23bc32b81fd03da03a4168412782fa194c4778069272a18b413c82470cf2143c28681490e4653241b5835505521ebc07c84f9024d05f6316850d299207b400686ab000a142425385c32401049ea4e942718c22c1496e916b22ca03dc8b6411592363d8207cc679022a01a49ca82b505ee023486b82a90c5a231c80280f90d3e43e432f8c2d0b9a3d8439690ee81f319e408a82f7011a18b446386570d8e3d8430480f8822b18b4034827906d60dbc9ca8679057a045430482f70a1e1d0c05e932d060e0c6435581fb22f61e2c15b411580d208f4316827906d6231c33c8395048e246c07cc62d00d209e41b58679072a231c123939503da588445d404980921dac52440f3a5ce0802063c0ff016b080432840ab9522076a04dc99f2c1d01de03b800d00120216aa8852f0a7a14ec4a784c5024d0026004866080ef01dc00486612aa101de28280090a5e14f429d8077010a4d949f687b50e2e579c19d834109862a346578c7d0d6e329a042c0090b0a01d203bc53d04861414286850b03b64d6c6a981a108120b4411185c30f66390c02183450326176436e83e880eb079c19d404f8d2255ba007c0ad079a0962004c505071a143427a80850a16013c0079211241a002405f8fde8013090c894828d048644a4302903d006a42dc0de831f106a346c420800910223082007c08504860e3400782cd00ea44c423b8f7080eb143412180850a16013c00782cd09ea0e34133960b06fa11dc11d400f871a143402784f5010a090c285851b017e003c03a90431e760a3413d40758a160214027850d0a3602fc12184f5071a003c03a8f571fda0c7c07986b1102e153203ac07508ee485a03ac07508ee42fa03ac6b101e601d4417400fa436403c82c8f71226a06f407986b109c622bc40f8813022a01dc891800f0136436a03bc09500ee02aa027c4f5010a090c2859041225a485490586b10a1a0e3485d9213063e03cc027851b09c622bc4218ce30d723f942ee91ca809f03cc2198243225a00d41168267059a457cabe8fe5009e20d441d88a501f21fd49349179012a1514a6992048137029c2b194d2810b090c28584f50a1a14141c6809b018e55441c0907525221fb404280b504ce150c0b1921b20ea0ef49dd826d070a05f43c1877d055a0e3a1c2c3852afa0e5c07089c2872f3db47f387cd1ea502d683a83bd2776146c13680b5071e44ac23b8f6c871f05f43be8445202102d683a921b04da0ef49dd80b502fa1e0c3be82ad8cfa0ab482284771e790ab601380f30c021a7c0de80e1044e4f3c1568d611f2253ac7ed40b5a0ea1a7c1c2838f016a0f6c4b3438fa50a04fc22588651076173c452842509be138c2a280f329a641aa1c2cf3708ee40fa042c0850a660b321c0c721018f14bc1ea80c70196394c166c3450baa0d1a063c52f071a0e0428283d509ea0b34133879f00ce031c4014381900e0f5219dc52f0a7a14ec65b8c85152a1c24664426d801a0ef450984c5099e32c44038cc681370e34282850d09ea090c285838f0136402c7fd8039017e0e041468f348137142c12184f50a1a14141c6838f0d46255c04d83c103ca0e1450d804300c609b449b833b0109026e285824309ea1434282838d071e11dc04d80bf1fb9026e285824309ea1434282838d071e11dc351809b017e3f8204dc09b11d602fc42188f11ea10e3e893903b216a48241f9920e871b182c31585610ca200442989480870b3dac23b9126870311dc3518fdd07023f8211dd217047642fa1becfdf1eae3fb411d8fe486af1c741db402d806600b4797427f8d9a0e3413f434da5d236ba1a5ccf108190d0619684c3156e328c681870919e50cb65518c9319ce1c2466b42e78aca12da13fc9cd14060e144f94227844e49fa12fd27f12fa0a620f1c88d0b4d02f67f9825f2116078c7a380bd210602fc235908484bf078c7a380bd0fc2420a0f1d08d05ce4134300825f210e02f484184772116182c070802b065a419441885ef0552078c15a905d04fe540c5a0849d0965078e45685b920ba0f44027827f03c603fc30b8650865b4234173904d0c0202f484184772116182c07092e12a0a204c13f88eb20ba49fc34f86c685cf02f4974908284bf423405e908305ce11dc84580e1005602f4841860104be)) (q (ReplayFast.packedGroup 6 0x341b98169035e066c0dc87e912d615440b793d90e061aec315800d272614240258373076e0ed402882e505d207dcb11893a82df062c299862b0b3e05bca40419b837216440dc8509001a4e4c354837302d20b0431493df009606bc06681d903360c8407785870a1257bc27988030cd248cc1528d8f003609ac9868df707690766354800d06e605a4160862927be14243c6856d272657bc1bd83af06ae1c7c1b2818b03b23f3c61b41d9857a3b7ca8941b9835e0334354800d06e605a4af781770fd21e54994879d0ebe06e40ec83370a410766354800d03b218ac28c852509ae544a0ecd55103fe08ca0dcc53d0b860ed40f6839a835f0334354800d06e605a4af781770fd2182412a82450c56083c37c86a92bde00341b982550c5618240cec2e705be5542066c6a9001a0dcc0b487e927c2182c05a87610b36128c2f7875f04b657bc077893b285e033424d419b880215420bbc5e10bce176413a87a482df00740d741338e9a1fca05cc3730b3e0c32040d42f0a5e099a032c27300ca02e202cc13d05a2198478e8e01027a022c0c49393238a016410981332b3a020415d85be80b33c7409e808b033601642a0920080b3066c78e813d01164e4c8e2817702de33d435687f100b1066e78e8e01027a4e4c8e283bf0942104c34682d51b7a1fc43d4820d1439058e09e82d102c604f478e808b031201041098083272647141df86e11c024e7c0cd86910d1a104c0b7419b9e3a04f49c991c50116020c700939f04fe1ab43f884cf1279058e9438f1c82b734740c1841a828f287c1a9413d9e3a0034295813d083214ec78e852b028d04f638b8f1d049a471409e815b033a2d020adc4a702b61c5a09ecf1d027a1c944af415b84b2051e00b8147238a215c010413d828e005c8e28f1d010601040b193ed09c21b7402f815b0f66242c9b28593050a04f20b1c1632389051e8e2814702c7005c48a4147802e150c78e8863049a09e2088c6f70009042e7b689851f8d013e085804f0f5103ee91b85b481bf0e0c14582891e7100965fb8be901be156453180250e12302206fcc1b17d203ec60a855914c6037c2fc88be81bf037c1f3811117d20094604855914c603ec60a81470ada066c60781a328ae058a0cdc11101f630545f487e5004a30242ac8a63028e15bc60e8215020e043cab940df822203ec60a8be90fca10540128c090ab2298c10b8147264a10a42b688810372303c2b78c1d092608545ec810721c6066c087806f03d2390c06f89dc83732fa40128c090ab2298c07d8c150222051c4a885c902c727744128b4a822303ec60a84bf022215d42b88c1d1a4a303a088cbe9004a302499281b9117d03ee2ac8a63004a30245f487090a76306a012c0250a66298a012c0250a5e07e2012c52f004a058c5f48c151696001c45f84190d8615b42ed8548804b04440128c1d097e2fa4951888111a2201407d41118a62306a012c531004a03ee2978c14804b306c07d8bb9097e076401288d51106153c5f44025841616f464b8025181d03ee2978c15097e044417b816317d20e4c1fa88bf0ada15c45fb8c0f0ebe16c427484070ace536400181eb03ee121c07d80e9143106e65f483f51772573c1ad8be9037207d42ac8a630e120e1c60d8953179506e65f4952f17960e1c1c48c1b0a7e298a00fc395003e0c540dc4127824e0fea187c8b70f590846108859b1681084625f8b4f169208442b68cb511aa220c9518b3e84c31d0c22b82930c52189c130430d8dd64a6c49a83bc8607101c1818410860b1ca41d8425d874a0eac1bd853d002e058c182830d04ba0c3c4ed89df18ea2742187c4cf182e180c5e4425d84ba274a186c01702c60c143228c17099e277a182cb49099e1872181d32902950bf617e8fae85ff1df4b1342fd88ee4742106c39f04190be6306807325d2046217ac33706721462179c60124fd0af63dd82bc824f049c182426d8cb609b2051c1f7014504360fb810c8187030cae342f18f22194a052c1f701490b361af8dc8857b1ecc1a84125824a50f2158c2f705f1028e0f580a2821b07ac08642858e562454112c2e306e1080611282c8801f10741b6800e83730bfc18b904a82c30bd4158828b05e1009e05e802705160a148244027a0ae09f4830401f804e007c17e8394827b134c0b081b8804b1d7c2b682010df24a6c2db813d003200941f5413d8ebe0dcc50c940709da04f498d88fe856f243c87c42b5868e099c02b4201899a133c10042b19c4a44ca056c2b9054a1d7405642ad8a261992155c7c51bd90a86aa8871720e90716189830d03890a7e35f8894806300c47608f650056402213dc0c50822015213cc71707d509b636590090066414212cc50712bd090e9ca96090d5908ee38a82b0846741d45a99200844730ec02a829e82b3133c17b81c3105212fc26685b7045a0fdc44282010ade0564111422d97d200344e94223981e00344ec415992a217240ac89dc84032fdc00689d482b3136c4df40b98dee314425e40558bba056444a815927a60564045805502b212e4282850b0f3a02e450c8e01273e174c3c08103820624f20acc05502b214bc3bb853b002e141405c804326ca1ecc100833f2355080636e891482b301541f54103899e09fa02ad2e900aa110403b405589ea010c2238201090e1224245849d055602fc30881590f86) (q (ReplayFast.packedGroup 6 0x34080835d011e009c00381ab03fa22d42838a1f0b6904f600686e9169504060068b4b01721ba2065c6bf0172017c065801701ca56b405c805f0dde1b7c31a83ea81cf142c05f805f01721afc065c95f04f102e629d805f80be029e00b841680bf017c35f813d00c6005c00680d909c2069c8e7902521ee46d46328959011e024c0828c40812b005c00680b880bf025407780a727da005c2e292e9001a017c13d85b50a1614340a340a781ce032a02fc01701ce010c043810100be03942e281d7014e032e3da8c6a814f00342da81a90bde377204ac0170086021c02f80bf04f21f0caa7402ba00e00ac042805508ee3d8a015c07700ea442c286800300aa3d8c884802b093a1f2c88281db0e021e743be89b9001a005c51f94b902ce43b2015c075221644242fe850d0006182c02a8f630056440427a8431012a197488180a70ca203dc12d8617218e58141178a38814f01d488587230e9e34ac876402f8bba00ba042c02f00aa475c0ab9107019602142ee8188810b0154042402fa3d2055c0b695fd03663eec0ab91070c0200bc81480e1014e326c61191e082db05b47dd80cb205206b48b984ff059506ce8eb84731f7506b6065925082db57cc8f48fbb02ae05b40d6865d23c2169481495fd01c2029a0d6d1e902da055c34f91071f76317c0cec5b92bf905b60b691e90d3e055c8838fbb005e45cc432850d0b5505b68f4869f1f76055c883816d23c240a407080a72bfa16948b992e127aa0bca0b6c157220e47a434f8fbb0cba317c15395fd258a30fa053d10723d2180406580a71386540c24e944282af4ba4af9819d05a2032e814815700aa03640b6910723d218040d680a712ba540c00191e10afe127406541ad82da441c0ab91e900aa005c06c82a72bfa06b400181b3250a210440880010a0a15fa0d9c2f7123216aa0d6c50d02ad05b69748157802e57c47dd81ad23ae005caf88fbb0a5646ac883816d02ae029a0d6c89702c506268d5816d838a26120abc24702ad029e88391e90c0240a4053917311fa02647dd805523ad029e814910723d2326c30080351846478428685090bde19bc053820926ad02166ab80588107020c2ce8083001a0214348956f0086129a042c00d036a26fa041c1b502d9017660b8be716921f7c32280850c3101060d981830312020c020800d0e4a140c94380870426175c02e81ad001a24ec051c0a31b1e0142081c00d0205068e57984c115e105a60b482d92aa105a631688c7000a03540b481cf03464d5a0ecc53f138906e606a80ee836b14f40d9c00d011506be1d28df6818f1aa4355860b018d0686006837305550676974800d112201620cdc0ef057201d419c819b0f1637b42ac835683370ce407782b9081222cc20881a105364d7440a419189ea129a086c0d50b960434362418184ce00120bbc12f0c81007600e853108c105be93a8d910a850196a17806482d3087c14382d682cb09f47c140cb8e425864277409181221c84114800d11ba2642048c1650122016400695fb2bd2554406592530d2a18bc0c0801714b60034a1483a11c0e150c037824d0d06218c62c84cd18ad02460b280910a5e154a048c05908b608a400b80910e7e14d419e8777016d024602c95f7002e0034703889701221d5a0b2c059001a05943eb8229016e33f4297832282cb06ccaa8415994b62fec0ac8bf482830a7419a412d85ee3eac7f48f391fb2002c1778f6e80ff57bc12d807e824f10041ab411b819202a2055c0ab0821037e6888f5a80530c2c01440b985b613340bc40b5926643e2059c31305f641f2058c0df0c710296b098390814319bc34b40898036004c043403980722192042c219043a276a040c00b076d01d628587a300ea003409640758e8601d413083390102194a03ac0750a0e143c0ed407588ae189c3a195ef0c52102c2858075025a022435580810a2a02145a9942f014a1a9c1ee811a810b1d0c09680810112143caf78507010a050424b80d1014209ac45d4085825a0224287850708160344119853d009101d622b85e50e8657bc2f085070816182427b808500ea06d431a93b5041d01d603a8422810b1be43a184570bca57bc2f0840b0c120914040820f0339020622b862d024d012e025862d010a19b404081ed275e231c0af93610a8502160068373126a1aa407f408180964ce430593e101661d9c02580b1001a03bc04282672bee0204299822a810b00340028084816707ac006936110b902c6025800d01724d6c99c860b11ce2172034c62d118e02c4034404b801a0dcc3548349001a012c05a860b00ae168c10286a9019a02cc1b981770fd205944bf853309e1059602580b50c16015c42d86a9019a02cc28c80b50c161aa400680cd27c20b0437f8bdf13aa2fe40b28b40816b03343f480b50f1a05a425387e101861eec354804b001a0dcc0bb89bf09ea1944315800d06e618d40cb82770a8505a6328862b0fd202d43af95ef0d52012c006837302ee083c03b82f10a7a08ca059c7e90c1202cc3c580b4819b012c066812781121132059c00d06e624d405940cd92e206443e7879d0fd21e5c025800d0a0a015c2d1808b10b64e7c9a3812700a22d5461489e7177630bc38381648097033403b800d272606bc066819b0aa2012c65e93d92aad012e0d7819b0aa21fa44b581b9001a05bc9ec85c10d52) (ReplayFast.packedGroup 6 0x1c0098075001a194c5ab8761119a024400b80d905421c5c2f182a30f36018c03d800280c7024400681d080b715b40098091001a067c20c86c3058e01c2009c01301222d240068013099a2d2a009c01300ab088402d40138122003402a8063004a004c91b8065058a0e2c0554013814e015400381c312d2004c05880af012d004e053805501de070c4b4806304e2004c20680bb12a60b8c0fa8dfb11421ec414b40a7814e0152058c085051e000a057ccfd12a5018e02a8017082e01540038f5b002608fc00b8063018a02bc04b839d07160aca02ac00705c2015405c82b7051a02ec8b780ef01720adc14691cf000e0aa461680b08177001c00680de8173001c7d586a31f5902d62ed871681670034257409f802e003404f87170f3501c600680711a161e62052d0ef063e46e204fc00d01b2178c38b808d873a3232045c0070f9101167ad8075008a3ebc0b28f72808b585405240418e8202cc05a403d898a3242016c02d0073001c045402d93020634020853d0832001c44885848023194c35583af0f4a195c0c388a7065603ba001c011000600e47b18075011a05240284011807205d47b1400380723d8c02280112be6000c01c92f71ec5000e001802d00223ef417b80391ec60cc47df80852be617d4001850509ea3ee47db82ff1e5d004603a803d000600e47b18fb11f7e49cc44388a50c1a09440088cbd0c56520c23084b11f6d00f601c92e91ec500e601c80bb1f6201d47df803d1f2a0c244c2403d807202ec7d88fbd007a3e7c03a8fbf29fe000c79786070172221c44788892492204c472809f1f0e244c06c825e817302ec7d88fbd13063cba01ec039017200f405d81df1f6102ee7de803900ea3efc05d850d0a0a034205dcf2f0c0200d4286800311e20c7c4208c2301760ff201cc039047a067407380cb01c9039e042808f1f7903964dd84c50c66201c5a140cb810a3ef43518055801a009201cd5f31f7a3e1c04286a30196143c02a80390005032e0428f870d463efc2fd865f0cee23ac42188f103cd015602a85d1063e079a05dc8cb1e5d02e603a8fbe815300341b9834880d70c1c03540a18b3a554204ac15301060f5a043c7e90d220b0429e929100ea57bc1b180ef043e1e7c06a942f05da114c12d816880bf1bdc77980ba805f017c00c802f000e33f405b8125097e003401284cd0142586408f80a9010e0252054c10f0bd5028600680250986106427793b717c20fe46024095801a0094266800719fa0364b0c842703a22f9c11287e317920514083405f803200bc00384d500bd021e0068025099a005c04a8cb90491017e00387870279006602f80190e9e005c1da405f803200bc0038cfd016e049402f8091097e0034012837b000e005c043960b1482084459f8145037e3342043c4bf001a00941bd8007002e1a8c3528085010e0dec1da80a1173a084409b93e68143051425f820b035607040768107104655ec5f34087800e005c06c861d084e2e740e088bf14b1017e00380190f0e003401284cd17910066017800719fa02dc0928017001a0e9c4c883e10452021c00c803b0bde017c2c084ae810f0e9c0068652803312fc0068025000e264411481ef002e33f41d38ac501de0dec2da85cb27960064216955105a6063c22083ed098e1684a208bd50de23012017c00719fa02dc092800d010e48dc05083a706c21bdc08283dd0e8a194c0e881a7005d02860508007010e48dc00686f70e8a054404a86531c0d028659980868123001c3c3408f8d460092043c00701de1d14077942f07d5017e00380b7002e33f41da83e1024a0034afe95570942128c02f859b02d5017e0038b9d2c160dec06c82f7025a017c09f8e6680bf001cb058df30cba0b3c40988eb25be1444187404d801a2d2c00380170986133434496190491004e026801325d24d0c91b816280270134009800b09c9004e00992f7011a001c026801706fe381a009c013001a0f9c00c840125d216d42f784a10121016e0038990809b005c026800b00e605ec97488510102004449285d5011d013600389b5010e001c074822119fa004c006804d011a101c469805b06e20ddc1e487c30b69016e97b808d015202e2026c00719fa0ca41ba887924ea0dc402d87b30f76017c22c4013800e039c67e80b701ca0ca44c480e9044210340098d2d036e0dc2009c013002e0132043c1ef1321016e38883708027039c065860d000e00341f380ef25d226443a28d0b044250bc20680130942016cad09375161e2fd2009c00d000e1834685942f2486004c00880c925d233f404380a107e2125a073c00b01cb001c0778cfd0235032e97480b9800e381a055cbc9098e2f12054c0071322088405b8cfd002e1cac1ba80210f661eecabc81b6811f001c4c88221002e0eb438a84110fce0d8c16085db08be0162043c60d011a08d4006862d268610840dd80ff1a1e254c2738dc480a7001c1108ea3016e014a031c2910dda4faa02fc007002e1d142a140078a5602e402f86bf002e039407380cb1446018c44b8087007e001c0808667011e03bc1a7835307ce0244a75853100cd023e077808f02ae02ac05484090ada14a461b820100cd055e1648bae8203001c00b805f01721bac3798159175d023e00b84ca800f032c02f8b330196039c2509153094e005c0318087007e225c02f8a230d7e)))) (q (q (ReplayFast.packedGroup 6 0x17fc7b0811d008a0cbc44f824b130a22247c9831b11ca000c07e83c90bde3e9203ec509005101167968f61008a0262014c43d024a02f40148faf1e5a26d400193eb0356141c61a4029824a02f47d08d3100fa000c7968093052a00a47c98329095a093a03ec0bd1f4201f479641259ec202f47d08f2d023a0264a7f804482433ebc03a8dfe81273e147d08f2d0126197c2e684d112b104767d08f2d023a1a7c6888f851b2e0a640f1884e823b3cb47d087630b723e1200cc11d003214f452d40198032321c29d811c803300640908c7f098a31f45b6811d0c8a2d741f18c850fa6201c0258c88824314bc08ecc83099e006202dcfc100b5045601682f880cb48dc03240298bfa00a2088c50d0785042e3e8811481e30e741dd40a18c024a14157937e810f0244038c08700e20ffc1d2853d015a1474aa84071815a01c410f80870a7e072c1d780a10d89034644284cf0459028629e81b92aa1021e04380710a7a02843f6874f2521021e04380710a7a02b4aa883a501de16240be40ad8b3a01c2043c0710b3a021a04fc89908a258e404f87550a8d021e09781d3188e14f4aa880710a0204bc2d481d3010e14f410f85e72bde08c43db853304ce1f72043c53d2aa21a4409781d3097901c609781db00e2021c0d080ac810f1014068407184ba01d4078812f0a7a087c29f84090f4a0ebc94d932902a6021c0ea88d700e103c6097821f14f1034612e80ad825e087c9c4812f03b50136056821b009a03c2024c3a5012900c69af824080430084434850d10b600c40688075029a148417b8337064a142427c813b094e01240f280030216555c0e083b91e563c946bb8f3481b701a40e440218042216c28680570a1214ec59984a7000a5542010c85b0a1a015c31680d100ea1a7c328860d0a12129c024802100623eb47d78fa1023a3ea2068c85b0a1a06140b9817f00ae18b409080d3000a044406a82b500da48dc229871f24ea034406d41218a1a142429e84a72aa1047e3f493970485013610c804c823b1df40f84007800e217202ec00700b9046e003897480ff252403f4113929205ba084c9490f09026e003809a820f001c319404f800e013a082c00702b50406003872681f7001c4bb40f1800e064a076c007028503ae003823881d3001c07840e7929212a2072c00701d5037e4a486da81b3001c49d40d192920482067c0070b45032e4a480ce8193001c08e40c5929205c205dc949025102e6003827e816f001c3d44049800e012205ac007033102ce4a487188163001c4df40af929204e2056c007140102ae00388ba814f2524273409f800e285a048c00705a1023600389c68117001c4de408592920652039c00713f9018e00389a880b7001c4f84055800e2692029c007134d013600389b68077001c4d0402f800e27fa011c0071405006600389fa802f001c4ea4013800e289a006ca05000f01540038779002500260628002800f001c00980170e8e205400c936c800f001c67e80130076002c0178321001221e40118091001a03bc20681330e7605043d383ea8013024401d804d0012001c009803b001600bc2dc82370642008c05b80590c2a18dc1a540098026002c003802f066e005c05b8cfd064213ac1da8369046e553c9a9806d2bee1414004404d8026005c01d800b005e024415f85428077008c062804d00461042015c003010a0a34015402381161bac0458023002600ec97480731666016201dc063119a1e7400c80230076014c0488007002e0034108805b0b020d6400186c30e6211cc24e83008117018c00c891f002500ee009801702260d8419983b28047014c03180190046004c00b800d01de0edc2da80c90d2e1ef434d893e8047001c67e8013002e003401d80ef1a220eb41ab87bb0f621d6c1bc80230159006600c801280c7018c07780530bde1e7c04580910b365542045c09100e3128caa84063802603bc02984070192347c00b82c300c60ed41b482c1002603bc06482c3002e0ed413782650122004c1908337000e02dc67e801709d60fac004c0130e2e345417a80090886240a031c01301de014c2038091074e04ac1f54053800e02dc00980170ec2014c07787c716ae049c34e805b81220faa029c761000e02dc009811326260f943c9819a809b001c012c00308ee021200cc00b0031004e026802500260244006860d2bf2342c04f404d804a001c009800d00b6024406c804d0e66080c2ab85e30a0a15f2026c025001a024400b804d0f360234059404d8122009400680130ca601342ed8b33013d01360128013001a194c39b805301160132029c025000e016c02985090af9014e012800700a6018c14182892091018e1b38f3e80a7001c022801300ea0534012800d0ca61c8c02d83170c4a377c939888b11da304c029827d1eda13cc7b540539efa13cc7bd4025801a024420c8053002600340cf80710c160094329873700b6029c2ed82c080a7004c006819f00e200943298749016a1aec2ed80ff07a6042420683d11a9203ea012c05300c600340488007004a10642668ea3023d014e029800708c6000a029c0630026003400382030156014c62d40ab80b6029e0038fa908e646ca029c013001a342c306862b00a61a1c062406380260034329800700ea02445ab876100c6080c05381d10362088415192cb0e1d029e0038c5a80c7) (q (ReplayFast.packedGroup 6 0x541a008c009003a00143f085af04b609dc347801a80130004002800d075e00246278087002a101c008876103f50056043841080231fa40048007000a0ebcaf787bb263602ca004c001001211bc2084009800a01c41db4001802e00240068005000200446278e0102a60de49cf80ef03160432008c0090002001400680071c0200440118131002a129c01280c903b604bc91483c6804b1b2401240158046004400a800d000e00ac24e80d3055a2262015c017002a002430a800709420004002800d0912044c1db804f00b1008e00880090002001470782930cda008c34884bd04ce49d42998304804700140048e0f002a00340038451113202dc1cc85472c720fdc01184a707da15b404f40238d9200aa008c009001a004436080b1000a001c3488ded0dfa183c3d14011801a04040008361002a0b24011800106c2002400395f700da25b42458961038600fc0238e0680130054002800d004618ac9b380090202008433292c505910026011862b000a00040048039068e50ec5528cf902a60042004c0cd000e0014011825b0c564d9c253856d002a003402b837b076e148404380c9001211cc813840f01c203ea011c00d01de50bc058401da7c2001a00ac005022a008c44e8015049e17642eb801d277638040008005010207342c59425031600da011d2f727d604c400e93bb005a21542dc83df02ba57ca00ed3bb25ee00b402b85b927d604c40a795f2800300740068001005e02c2000c03b004600141d7800d0002019407a80b71bda0a9c2a383f72c71000601d8023000a0ebc006805701da0004111847721ee142c493403b804600141d7800d113201940178f5b00632d6c267808a805f00141d7800d004603b43488ded010603241114023801a00143d283af00ea0ac4080401d800a0ebc01692e916fa015a00dc00d097a02c200cc08300c100160028017801a02c2002c7ed25221d3c3f6800725220a7c32486470d2202a407f80df014e005c2508057091200140328cbf0d76098a00bc4f50fda001c9488075053e192432386910152008407f80df014e14fc6db84430a62122424585ef030232fc11d85cb01c6032c01884bd003a09a4071801f06fe026c000400d8a760032009c49d16a50036003800d09ea215a006c53d0fe2001c00692912bde005c12d8013129a58c200bc857000d004e34880f704b600bc0cb400d8a7a00e400c853b000e4f9406188570b1e008c29780f70b5e4f0c00b832d0c5207b4262801b001a1c24009402f8e3e03141da82048047001c9f280e90072006431d853b0186215c2c78db70a5e03dc2d793c30c5207b40f7801b0fa6014c01180eb007a00ec0399529005d014e1bd96008047366c43f89050e5e1c1402980231536131402a4053811a13145c3402380f6000417585ef01b1006e5a68053010a008c1ce8001076a0bac6848afb0005006629d80070fe24eec38986ad0a7a14bc42b858f1b6e00e412984f508824f0c00c83a903da006c1218ac50b5a245429c4019800e4eec3f8849d1ce254f49e14017954613140314007800e14f400b800701de50bc2248b410032296c078852f17e101e620b805b81560002024c0b5009202e2026c04d2c72151c22889ed00b654dc0d1403d804601e42628c8b065a03e45414023807a008a029caa1098a014a042c07b00f2014a03ec5071de61b9c24f95f70912021203bc451016e0e7cb1c406b82f2133c05a406180e205da004c41100110116267811b01a1005eaa38016806f0d8404e80d8806b1a7c01a90f90caa43ca01ac69f18ca0b3432a80348053010c01b8029000223748db804522d6197c87780750c9e46e434f86a90d5619dc47188eb2492210c47880bd203e48b494283b905ee0c743df4045840e407c03a91b921de216c0038089017a0b7415280a507e607844bd4043800200a401b80450085013e2998266808b06d40228155020d01167008083036a00e4030863d023e00fc80f80bd016206ac0328e332345010e8db808f236900de016800080534ba40008029006e010c3f0804521ee01dc24e902523920fcc28680bc808b010c3f080bf0d921a8c03b846b01ba12748a1828101ba40844bc91ba8087142c02187e123a211ac42291c0806f36dc03b4035a28a43cc14091c2805300043f0804300721b24166853d009d000603e80011f4200a405e8035065e028201ac045006a024c01b8f611f5a3eac351809901fa19747d294eb00d63e4a07ec035012600dc7b080011f423eb47d586a3013217d433988eb108620d4050c50b1f5d02662dc8858812700047d0809325d23d82049c02900ea3ebc1978035008a3eb411e8f2d0142042c1e485ef00ea3cb404980011f42182c6e04093847a00a47d7832f1f5a07cc05040359e5a3eb40498f610c023e140148fa9006a01f405e81bd022e089c19786a31f5e01d47d5409380023e847c280450c26024c3c480bc812700a47d4809311d2204479681bd0066523a049c04500023e8404983431f5d024e7d6802929423ea2022c045017a01f6000850d1f4101160018029021e3cb40ed81aa805300047d0851100023e842898f2d005200de00092e91f4100a60008fa11f5a3d840f9813f1f4a127403b40019f5a0484796803700fa3ea421f888b118a223c4098029008a0cbc56d800303820004267857a808b10f40498f2d00fa) (ReplayFast.packedGroup 5 0x3400392e91b6e1414286850b03ba0d3ca7587a701610046005800f000e129c2ce93e1000600040778e0700b200e401681830a66141c0a38066801f001400681028017002c0078533000600e402d400f8016000c00980110026001c0c88005001a000c2a180012bc604d40a988771c2a0054133800e802b002c00185388027002c00185050026015c13380c08027002c00680050006150c00082f700de00b46868043130a3362005c005001a002c3f4929100ed002e0018001000a003400580950092133c0bc400b802e0054002800b001a001c02c801300ed005e005801709e652da00bc00b002e000c43180012a86001c22d86f70f3e103404b849d2be5005e29980388017002c00384a7000600e40a9800110ee033c364800f844a38042c5400b8016003a00ac005000600341338e01273e01aa007c00d020d002e002800d001e002c00a8005001a01da00ac007280e4a42007c0030246001c97484a680171b8c1cf8906800703bc3498007000a000c1da80ad001e0004005800d0162041c032879f26f650bc24e80bf04b637b40d2957c801f03bc0028003076a005c0c2800700060004032879f094e12242e580d50a0e028c13540098fd2012c3ff4003800600041d280aa800700041d28005001a001c2a1871f02be000c00783792bee06bc004400f8d2200041d2800b06f6001400680070006150c6db871f02be1eac453848b090e02ec12b800f002a03bca178525003210346f680f727c1006600393db021100561f38005001a1a7c0a5804500b9003e4538001000e017c028815104e21bec03e400380021c6c0068007064e0c841718971000649b4072400999a6129a000c00500020edc01c80788003001c00780ad000a0ebc0048369000203bc349880e801f03bc000800f002a002434985b9080e104400d80190605006e3b0850f01ae351a00cc0010822166c0034015800e167400c400f8002020c00787e90821003e0008009019e00b43648083020a09b470d806f001e0004006869f0386104401481010ede07c4020401180de00a421e84a7000d002600680010012004400a8101010612fc016806f020a041c34f835d059a009c01981bd0872141c0b0801f062e0c7c0148035091a53ac86b401580220024006805725d23d6c018800900ae142c28680150012015c000801b03b24e7c04a85050d09006e004805725d207cc00880bd05fa0c7c23b90f6802b00440048005001a00e42a1805710c610f453780ab008500460048005001a57bc3d28643002200e4102854300ae01d4073811110c610f412d954f14de512c014801f0135004600880090002001c2088083038e))) (q (ReplayFast.packedGroup 2 0x31c3058009000a0034003858d2b92128c247855f0a8602bc03f4009800e002c00680050002000c00480ef001e129c08a80750042166c368400fabde182c12d80f70876250c2a14009801203bc0058003001e008403a863b00020014006811506a6051c1f387a70099002e005800f01de000c008800b0002) (q (ReplayFast.packedGroup 1 0xc00580750012020c00684a700ae0464316866d00d218340e780db06a500360038001001601d400485790d5600142d7800d01e60ffc936400d8016) (ReplayFast.packedGroup 0 0x24400380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36505 : (runProg 6 (evenMask 217) (s36505,get4 s36505 0) p36505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R Z6900 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4855 u96 96),Z7795,(R u79 Z753 79)⟩,⟨Z1533,(R (R Z5394 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2548 49),Z6218,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z178,Z3618,Z7107,Z178⟩,⟨Z974,(R (R Z5003 u38 38) u96 96),Z974,Z974⟩,⟨(R Z1893 u38 38),(R (R Z5720 u38 38) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6460,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,Z7240,(R u65 Z441 65)⟩,⟨Z1293,(R Z5143 u96 96),Z1293,Z1293⟩,⟨(R u106 Z2171 106),Z5871,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3019 63),(R Z6668 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z605,Z4510,Z7575,Z605⟩,⟨Z1397,(R (R Z5282 u38 38) u84 84),Z1397,Z1397⟩,⟨Z2377,(R Z6060 u70 70),Z2377,Z2377⟩,⟨Z3196,(R Z6777 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R Z6973 u70 70),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4889,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5443 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2607 49),Z6248,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3692,Z7128,(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),Z5034,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5750 u96 96),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2870,Z6520,Z2870,Z2870⟩⟩,⟨⟨Z488,Z3882,Z7269,Z488⟩,⟨Z1315,Z5178,Z1315,Z1315⟩,⟨(R Z2212 u44 44),Z5961,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z6712 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R Z4740 u96 96),(R Z7632 u118 118),(R u79 Z647 79)⟩,⟨Z1413,(R (R (R Z5318 u22 22) u38 38) u86 86),Z1413,Z1413⟩,⟨Z2394,(R Z6098 u70 70),Z2394,Z2394⟩,⟨(R u63 Z3233 63),Z6819,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R (R Z7032 u70 70) u118 118),(R u65 Z64 65)⟩,⟨Z879,(R (R (R Z4921 u22 22) u84 84) u86 86),Z879,Z879⟩,⟨(R u106 Z1755 106),Z5563,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2665,(R Z6286 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z318 15),Z3743,Z7171,(R u15 Z318 15)⟩,⟨Z1174,(R (R Z5064 u38 38) u84 84),Z1174,Z1174⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5810 u38 38),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2947 113),Z6558,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z4170,Z7333,Z512⟩,⟨Z1331,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z1331,Z1331⟩,⟨(R u108 Z2287 108),Z5991,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3110,Z6732,Z3110,Z3110⟩⟩,⟨⟨Z691,(R (R Z4773 u84 84) u96 96),Z7659,Z691⟩,⟨Z1464,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1464,Z1464⟩,⟨(R u108 Z2493 108),Z6140,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3256 127),Z6839,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,Z7065,(R u65 Z117 65)⟩,⟨Z927,(R (R Z4948 u22 22) u86 86),Z927,Z927⟩,⟨(R Z1815 u100 100),Z5643,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2712 49),Z6404,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3774,Z7217,(R u40 Z366 40)⟩,⟨Z1260,(R (R Z5086 u22 22) u86 86),Z1260,Z1260⟩,⟨(R Z2105 u42 42),Z5834,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2995,(R Z6595 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z562,(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7395 u118 118),Z562⟩,⟨Z1369,(R Z5239 u84 84),Z1369,Z1369⟩,⟨Z2341,Z6026,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z6752,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4798 u22 22) u86 86),Z7709,(R u15 Z727 15)⟩,⟨Z1496,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6176,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z6873,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z6907 u70 70),(R u1 Z12 1)⟩,⟨Z758,(R Z4870 u38 38),Z7837,Z758⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5405 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),Z6224,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3635,Z7114,(R (R Z191 u84 84) u100 100)⟩,⟨Z984,(R Z5010 u96 96),Z984,Z984⟩,⟨Z1900,(R (R Z5724 u38 38) u96 96),Z1900,Z1900⟩,⟨(R u63 Z2824 63),Z6479,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R Z7246 u118 118),(R u65 Z450 65)⟩,⟨Z1297,(R Z5147 u96 96),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5890,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3035 63),Z6692,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4606 u38 38),Z7585,(R u108 Z609 108)⟩,⟨Z1401,(R Z5288 u84 84),Z1401,Z1401⟩,⟨(R u106 Z2381 106),(R Z6064 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3201,Z6783,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R Z6989 u70 70),Z35⟩,⟨(R u79 Z793 79),Z4894,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1630 u24 24),(R Z5512 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3701,(R Z7135 u118 118),(R Z268 u22 22)⟩,⟨Z1129,Z5047,Z1129,Z1129⟩,⟨Z1977,(R Z5791 u38 38),Z1977,Z1977⟩,⟨(R u88 Z2892 88),Z6530,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z495 106),Z3886,(R Z7281 u118 118),(R u106 Z495 106)⟩,⟨Z1319,Z5185,Z1319,Z1319⟩,⟨(R u108 Z2224 108),Z5966,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3093,(R Z6716 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),Z4750,Z7639,(R u79 Z658 79)⟩,⟨Z1430,(R (R Z5327 u22 22) u86 86),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6106,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6825,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7037,(R u65 Z71 65)⟩,⟨Z888,(R (R Z4928 u38 38) u84 84),Z888,Z888⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2684,Z6304,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z334 79),Z3756,Z7178,(R u79 Z334 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5071 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z2039 40),(R Z5814 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2956 113),(R Z6563 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7340,(R u15 Z525 15)⟩,⟨Z1335,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1335,Z1335⟩,⟨Z2302,Z6000,Z2302,Z2302⟩,⟨(R u108 Z3114 108),Z6737,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z704,(R Z4780 u84 84),Z7682,Z704⟩,⟨Z1478,(R (R Z5348 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z6156,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6845,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7072,(R u65 Z128 65)⟩,⟨Z937,Z4966,Z937,Z937⟩,⟨(R u36 Z1822 36),(R Z5661 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),Z6412,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3816,(R Z7225 u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1268,Z5110,Z1268,Z1268⟩,⟨(R u106 Z2110 106),Z5853,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,Z6608,Z3002,Z3002⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4280 u22 22) u38 38) u86 86),Z7423,(R Z588 u44 44)⟩,⟨Z1376,(R (R Z5247 u84 84) u96 96),Z1376,Z1376⟩,⟨Z2345,(R Z6031 u70 70),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6756,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4818,(R Z7730 u118 118),(R u15 Z741 15)⟩,⟨Z1501,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2536 113),Z6190,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z6881 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z6916 u70 70),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4874 u38 38),(R Z7842 u118 118),(R u15 Z762 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5410 u22 22) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2576 113),Z6230,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7118,(R u1 Z195 1)⟩,⟨(R Z995 u24 24),(R Z5024 u38 38),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1911,(R Z5730 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6492,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z471,Z3868,(R Z7255 u118 118),Z471⟩,⟨Z1301,(R Z5161 u38 38),Z1301,Z1301⟩,⟨(R u106 Z2179 106),Z5938,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3049 127),Z6698,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4634,(R Z7595 u118 118),Z618⟩,⟨Z1405,(R Z5308 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2386 106),(R Z6086 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3219,Z6792,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R Z6995 u70 70),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4905 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6262,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3716,Z7148,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1153 u24 24),Z5052,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,(R Z5795 u38 38),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6538,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z499,Z4018,(R Z7290 u118 118),Z499⟩,⟨Z1323,Z5190,Z1323,Z1323⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5981,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6721 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z671,(R Z4757 u96 96),Z7643,Z671⟩,⟨(R Z1443 u96 96),(R (R Z5332 u22 22) u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6120,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6829,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,Z7043,(R u1 Z92 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4936 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1783,(R Z5605 u96 96),Z1783,Z1783⟩,⟨(R (R Z2697 u84 84) u100 100),Z6312,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,Z7185,(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5076 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5824,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z2978,Z6568,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),(R Z4242 u84 84),Z7350,(R u79 Z543 79)⟩,⟨Z1339,(R Z5222 u84 84),Z1339,Z1339⟩,⟨Z2318,Z6015,Z2318,Z2318⟩,⟨Z3119,Z6742,Z3119,Z3119⟩⟩,⟨⟨Z716,(R (R Z4786 u22 22) u86 86),Z7686,Z716⟩,⟨Z1482,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1482,Z1482⟩,⟨(R u49 Z2519 49),(R Z6163 u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3264,Z6852,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3593,Z7096,Z146⟩,⟨Z961,(R Z4980 u96 96),Z961,Z961⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5693,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R Z2750 u118 118),Z6440,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,Z7229,(R u1 Z414 1)⟩,⟨Z1285,Z5119,Z1285,Z1285⟩,⟨Z2135,Z5857,Z2135,Z2135⟩,⟨Z3006,(R Z6623 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z593,(R (R Z4298 u22 22) u86 86),(R Z7432 u118 118),Z593⟩,⟨Z1388,(R (R Z5264 u84 84) u96 96),Z1388,Z1388⟩,⟨Z2352,(R Z6036 u70 70),Z2352,Z2352⟩,⟨Z3182,(R Z6762 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),Z4834,(R Z7739 u118 118),(R u79 Z745 79)⟩,⟨Z1507,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6196,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),(R Z6888 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z6961 u70 70),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4879,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5414 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6236,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3665,Z7124,(R u1 Z207 1)⟩,⟨(R Z1046 u22 22),(R Z5028 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1922,(R Z5746 u96 96),Z1922,Z1922⟩,⟨(R u127 Z2849 127),Z6500,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3876,Z7261,(R Z483 u42 42)⟩,⟨Z1305,Z5167,Z1305,Z1305⟩,⟨(R u106 Z2187 106),Z5957,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3057 127),(R Z6704 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4733,Z7611,(R u15 Z633 15)⟩,⟨Z1409,(R (R Z5313 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2390,(R Z6092 u70 70),Z2390,Z2390⟩,⟨Z3226,Z6815,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z7000 u70 70),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4916,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5558 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6278,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3735,Z7162,(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),Z5056,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),(R Z5805 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4106,Z7296,(R u106 Z503 106)⟩,⟨Z1327,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1327,Z1327⟩,⟨(R u108 Z2278 108),Z5986,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3106,(R Z6728 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z685,Z4767,Z7651,Z685⟩,⟨Z1447,(R (R Z5337 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u40 Z2468 40),Z6131,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3252 127),Z6835,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R Z7051 u118 118),(R u1 Z104 1)⟩,⟨Z922,(R (R (R Z4941 u22 22) u86 86) u96 96),Z922,Z922⟩,⟨Z1809,(R Z5622 u38 38),Z1809,Z1809⟩,⟨(R u49 Z2701 49),Z6340,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z353,Z3767,Z7193,Z353⟩,⟨Z1242,(R (R Z5082 u22 22) u86 86),Z1242,Z1242⟩,⟨Z2095,Z5828,Z2095,Z2095⟩,⟨(R Z2990 u42 42),Z6587,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4259 u22 22) u86 86),Z7367,(R u79 Z551 79)⟩,⟨Z1345,(R Z5229 u84 84),Z1345,Z1345⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4794 u22 22) u86 86),(R Z7695 u118 118),(R Z721 u70 70)⟩,⟨Z1492,(R (R Z5360 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6860,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3613,Z7101,(R u36 Z160 36)⟩,⟨(R Z967 u84 84),Z4989,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u36 Z1842 36) u44 44),Z5706,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6452,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z429,Z3847,(R Z7236 u118 118),Z429⟩,⟨Z1289,Z5135,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5865,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3010 106),Z6660,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u108 Z601 108),Z4389,(R Z7484 u118 118),(R u108 Z601 108)⟩,⟨Z1393,(R (R Z5277 u38 38) u84 84),Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6052 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3191,Z6769,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z749 79),Z4848,Z7763,(R u79 Z749 79)⟩,⟨Z1516,(R (R (R Z5388 u22 22) u38 38) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6204,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R Z6893 u70 70),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z6901 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4857 u96 96),Z7804,(R u79 Z754 79)⟩,⟨Z1536,(R (R Z5395 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6219,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3619,Z7108,(R Z188 u84 84)⟩,⟨Z978,(R Z5004 u96 96),Z978,Z978⟩,⟨(R Z1894 u38 38),(R (R Z5721 u38 38) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z6464,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z7242,(R u65 Z446 65)⟩,⟨Z1294,(R Z5144 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2172 106),Z5872,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3023 63),Z6671,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4550 u96 96),(R Z7576 u118 118),(R u108 Z606 108)⟩,⟨Z1398,(R (R Z5283 u38 38) u84 84),Z1398,Z1398⟩,⟨Z2378,(R Z6061 u70 70),Z2378,Z2378⟩,⟨Z3197,Z6778,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R Z6978 u70 70),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4890,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1627 u24 24),(R Z5463 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z6250,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3694,Z7129,(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),Z5035,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5751 u96 96),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u40 Z2871 40),Z6524,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u106 Z489 106),Z3883,(R Z7270 u118 118),(R u106 Z489 106)⟩,⟨Z1316,Z5179,Z1316,Z1316⟩,⟨(R Z2214 u44 44),Z5962,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z6713 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R Z4742 u38 38),Z7633,(R u79 Z648 79)⟩,⟨Z1414,(R (R Z5323 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2398,(R Z6099 u70 70),Z2398,Z2398⟩,⟨(R u63 Z3234 63),Z6820,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z7034 u70 70) u118 118),(R u65 Z65 65)⟩,⟨(R Z885 u22 22),(R Z4923 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1756 106),Z5573,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u36 Z2666 36),(R Z6288 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,(R Z7172 u118 118),(R u15 Z320 15)⟩,⟨Z1181,(R Z5065 u84 84),Z1181,Z1181⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5811 u38 38),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2952 113),Z6559,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4173,Z7334,(R u15 Z513 15)⟩,⟨Z1332,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1332,Z1332⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5992,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6733,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z694,(R (R Z4775 u38 38) u84 84),Z7664,Z694⟩,⟨Z1465,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1465,Z1465⟩,⟨(R Z2504 u104 104),Z6147,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),Z6840,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,Z7067,(R u65 Z118 65)⟩,⟨Z934,(R (R Z4949 u22 22) u86 86),Z934,Z934⟩,⟨Z1817,Z5648,Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6408,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u40 Z368 40),Z3810,Z7218,(R u40 Z368 40)⟩,⟨Z1262,(R (R Z5087 u22 22) u86 86),Z1262,Z1262⟩,⟨(R Z2107 u42 42),Z5835,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6596 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z565,(R (R (R Z4277 u22 22) u38 38) u86 86),Z7396,Z565⟩,⟨Z1370,(R Z5243 u84 84),Z1370,Z1370⟩,⟨Z2342,Z6027,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6753,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4813,Z7727,(R u15 Z730 15)⟩,⟨Z1497,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6184,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z6878,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3372,(R Z6911 u70 70),(R u1 Z14 1)⟩,⟨(R u15 Z759 15),(R Z4871 u38 38),(R Z7838 u118 118),(R u15 Z759 15)⟩,⟨(R Z1549 u96 96),(R (R Z5407 u22 22) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2570 113),(R Z6226 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3637,Z7115,(R (R Z192 u84 84) u100 100)⟩,⟨Z985,(R Z5011 u96 96),Z985,Z985⟩,⟨Z1901,(R Z5726 u96 96),Z1901,Z1901⟩,⟨(R u63 Z2826 63),Z6482,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,Z7247,(R u65 Z452 65)⟩,⟨Z1298,(R Z5157 u38 38),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5891,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3036 63),(R Z6694 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4608 u38 38),Z7587,(R u108 Z610 108)⟩,⟨Z1402,(R Z5289 u84 84),Z1402,Z1402⟩,⟨Z2382,(R Z6068 u70 70),Z2382,Z2382⟩,⟨Z3210,Z6789,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R (R Z6990 u70 70) u118 118),(R u1 Z36 1)⟩,⟨(R Z810 u96 96),Z4898,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1631 u24 24),Z5517,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3703,Z7136,(R Z269 u38 38)⟩,⟨Z1141,Z5049,Z1141,Z1141⟩,⟨(R u40 Z1978 40),(R Z5792 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u88 Z2903 88),Z6532,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z496,(R (R Z3911 u22 22) u86 86),Z7287,Z496⟩,⟨Z1320,Z5187,Z1320,Z1320⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨(R Z3094 u44 44),(R Z6718 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4752 u22 22) u86 86),Z7640,(R u79 Z659 79)⟩,⟨Z1436,(R (R Z5328 u22 22) u86 86),Z1436,Z1436⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6108,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z6826,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3517,Z7040,(R Z87 u70 70)⟩,⟨(R Z889 u22 22),(R Z4929 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u36 Z1770 36),(R Z5587 u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2694 u100 100),Z6308,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,Z7179,(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5072 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z2040 40),(R Z5815 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),(R Z6564 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7341 u118 118),(R u15 Z530 15)⟩,⟨Z1336,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1336,Z1336⟩,⟨Z2312,Z6007,Z2312,Z2312⟩,⟨Z3115,Z6738,Z3115,Z3115⟩⟩,⟨⟨Z707,(R Z4781 u84 84),(R Z7683 u118 118),Z707⟩,⟨Z1479,(R (R Z5349 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z6159,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6846 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z7078,(R u65 Z129 65)⟩,⟨Z940,(R Z4968 u96 96),Z940,Z940⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5662 u96 96),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2743 113),Z6416,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z406,Z3817,Z7226,Z406⟩,⟨Z1274,Z5111,Z1274,Z1274⟩,⟨(R u106 Z2113 106),Z5854,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3003 106),Z6616,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4282 u22 22) u86 86),Z7424,(R Z589 u44 44)⟩,⟨Z1381,(R Z5257 u84 84),Z1381,Z1381⟩,⟨Z2347,(R Z6032 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6758,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4822,Z7731,(R u79 Z742 79)⟩,⟨Z1503,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6192,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z6882,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R Z6920 u70 70),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4875 u38 38),(R Z7849 u118 118),(R u15 Z763 15)⟩,⟨Z1553,(R (R Z5411 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2577 113),Z6231,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,Z7119,(R u1 Z200 1)⟩,⟨(R Z996 u24 24),(R Z5025 u38 38),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1918,(R Z5731 u96 96),Z1918,Z1918⟩,⟨(R u127 Z2841 127),Z6494,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z476,Z3873,Z7256,Z476⟩,⟨Z1302,(R Z5162 u38 38),Z1302,Z1302⟩,⟨(R u106 Z2180 106),Z5942,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3050 127),Z6699,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4636,Z7596,(R u15 Z621 15)⟩,⟨Z1406,(R Z5310 u84 84),Z1406,Z1406⟩,⟨(R u106 Z2387 106),(R Z6088 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3222,Z6806,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z6997 u70 70),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4909,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5540 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6264,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3719,Z7151,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1154 u24 24),Z5053,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,(R Z5802 u38 38),Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6539,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4034,Z7291,(R u106 Z500 106)⟩,⟨Z1324,Z5191,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5982,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3099,(R Z6723 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z676,(R Z4759 u38 38),Z7648,Z676⟩,⟨(R Z1444 u84 84),(R (R Z5334 u22 22) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6124,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6830,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,Z7044,(R u1 Z100 1)⟩,⟨(R Z914 u84 84),(R (R Z4938 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1785,(R Z5606 u96 96),Z1785,Z1785⟩,⟨(R (R Z2698 u84 84) u100 100),Z6328,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R Z7186 u118 118),(R u79 Z344 79)⟩,⟨Z1235,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1235,Z1235⟩,⟨(R u40 Z2050 40),Z5825,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z2986 u42 42),Z6572,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4254 u22 22) u86 86),Z7352,(R u79 Z544 79)⟩,⟨Z1340,(R (R Z5224 u84 84) u96 96),Z1340,Z1340⟩,⟨Z2319,Z6016,Z2319,Z2319⟩,⟨Z3124,Z6744,Z3124,Z3124⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7687 u118 118),(R Z718 u70 70)⟩,⟨Z1483,(R (R (R Z5354 u22 22) u38 38) u86 86),Z1483,Z1483⟩,⟨(R u49 Z2524 49),(R Z6164 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6853,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3595,Z7097,(R u36 Z150 36)⟩,⟨(R Z964 u84 84),(R Z4982 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5698,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2774 u38 38),(R Z6444 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,Z7230,(R u1 Z415 1)⟩,⟨Z1286,Z5123,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5861,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z3007 106),(R Z6624 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4302 u22 22) u86 86),Z7441,(R u108 Z595 108)⟩,⟨Z1389,(R (R Z5265 u84 84) u96 96),Z1389,Z1389⟩,⟨Z2358,(R Z6038 u70 70),Z2358,Z2358⟩,⟨Z3186,Z6763,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z746 79),Z4836,Z7740,(R u79 Z746 79)⟩,⟨Z1510,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1510,Z1510⟩,⟨Z2541,Z6198,Z2541,Z2541⟩,⟨(R Z3316 u96 96),(R Z6889 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z6970 u70 70),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4880,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5415 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6242,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,Z7125,(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),Z5030,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1923,(R Z5747 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6504,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3878,Z7262,(R Z484 u42 42)⟩,⟨Z1306,Z5168,Z1306,Z1306⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6707,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4734 u84 84),Z7620,(R u15 Z634 15)⟩,⟨Z1410,(R (R Z5314 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u106 Z2391 106),(R (R Z6094 u70 70) u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3227 u118 118),(R Z6816 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z7024 u70 70),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4917,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5560,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6280,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z314 15),Z3737,(R Z7168 u118 118),(R u15 Z314 15)⟩,⟨(R u88 Z1161 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),(R Z5806 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z6548,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4126 u22 22) u86 86),Z7321,(R u106 Z504 106)⟩,⟨Z1328,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1328,Z1328⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5987,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3107 108),(R (R Z6729 u70 70) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z688,(R (R (R Z4768 u22 22) u84 84) u86 86),Z7656,Z688⟩,⟨Z1452,(R (R Z5338 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u40 Z2469 40),Z6132,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3253 127),Z6836,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z113,Z3543,Z7052,Z113⟩,⟨Z923,(R (R (R Z4943 u22 22) u38 38) u86 86),Z923,Z923⟩,⟨(R Z1812 u100 100),(R Z5623 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2705 49),(R Z6344 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z354,Z3769,(R Z7200 u118 118),Z354⟩,⟨Z1247,(R (R Z5083 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2096,Z5831,Z2096,Z2096⟩,⟨(R Z2991 u42 42),Z6588,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4262 u22 22) u86 86),Z7374,(R u79 Z555 79)⟩,⟨Z1363,(R Z5231 u84 84),Z1363,Z1363⟩,⟨Z2330,(R Z6023 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6748,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4795 u22 22) u86 86),Z7696,(R Z722 u70 70)⟩,⟨Z1493,(R (R Z5361 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6170,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6862,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3614,Z7104,(R u36 Z161 36)⟩,⟨Z969,Z4990,Z969,Z969⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),Z6454,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,Z7237,(R u65 Z434 65)⟩,⟨Z1290,Z5136,Z1290,Z1290⟩,⟨(R u106 Z2168 106),Z5868,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),Z6663,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z602,Z4397,Z7567,Z602⟩,⟨Z1394,(R (R Z5279 u38 38) u84 84),Z1394,Z1394⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6054 u70 70),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3192,Z6773,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4850 u38 38) u96 96),(R Z7766 u118 118),(R u79 Z750 79)⟩,⟨Z1519,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z6210,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R Z6895 u70 70),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3342,(R Z6905 u70 70),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4858 u96 96),(R Z7813 u118 118),(R u79 Z755 79)⟩,⟨Z1545,(R (R Z5396 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2550 49),Z6220,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3620,Z7109,(R Z189 u100 100)⟩,⟨Z979,(R Z5008 u96 96),Z979,Z979⟩,⟨(R Z1896 u38 38),(R (R Z5722 u38 38) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z6471,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7244,(R u65 Z447 65)⟩,⟨Z1295,(R Z5145 u96 96),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5874,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4551 u96 96),Z7577,(R u108 Z607 108)⟩,⟨Z1399,(R (R Z5284 u38 38) u84 84),Z1399,Z1399⟩,⟨(R u106 Z2379 106),(R Z6062 u70 70),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3199,Z6781,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R Z6979 u70 70),(R u65 Z29 65)⟩,⟨(R u79 Z789 79),Z4892,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1628 u24 24),(R Z5477 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6252,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,Z7133,(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),Z5042,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5752 u96 96),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u40 Z2873 40),(R Z6526 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z491,Z3884,Z7279,Z491⟩,⟨Z1317,Z5182,Z1317,Z1317⟩,⟨(R u108 Z2217 108),Z5963,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,(R Z6714 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),Z4745,Z7634,(R u79 Z656 79)⟩,⟨Z1423,(R (R Z5325 u22 22) u86 86),Z1423,Z1423⟩,⟨Z2401,(R Z6100 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z6821,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7035 u70 70),(R u65 Z69 65)⟩,⟨(R Z886 u22 22),(R Z4924 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u106 Z1758 106),Z5577,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u36 Z2667 36),Z6290,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,Z7176,(R u79 Z328 79)⟩,⟨(R u88 Z1218 88),(R Z5067 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5812 u38 38),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2953 113),Z6560,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4174,Z7335,(R u15 Z518 15)⟩,⟨Z1333,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1333,Z1333⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨Z3112,Z6735,Z3112,Z3112⟩⟩,⟨⟨Z695,(R Z4776 u84 84),(R Z7665 u118 118),Z695⟩,⟨Z1470,(R (R Z5344 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6842,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7070,(R u65 Z126 65)⟩,⟨Z935,(R (R Z4950 u22 22) u86 86),Z935,Z935⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5659 u96 96),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3813,Z7223,(R u88 Z385 88)⟩,⟨Z1264,(R Z5104 u96 96),Z1264,Z1264⟩,⟨(R Z2108 u42 42),Z5836,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2998,Z6599,Z2998,Z2998⟩⟩,⟨⟨Z567,(R (R (R Z4278 u22 22) u38 38) u86 86),Z7411,Z567⟩,⟨Z1371,(R Z5245 u84 84),Z1371,Z1371⟩,⟨Z2343,Z6028,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6754,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4815 u96 96),(R Z7728 u118 118),(R u15 Z731 15)⟩,⟨Z1499,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6186,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z6879 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z6914 u70 70),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),(R Z4872 u38 38),(R Z7840 u118 118),(R u15 Z760 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5408 u22 22) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2571 113),(R Z6227 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3639,(R Z7116 u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨Z986,(R Z5021 u38 38),Z986,Z986⟩,⟨Z1905,(R Z5728 u96 96),Z1905,Z1905⟩,⟨(R u127 Z2834 127),Z6484,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3864,Z7248,Z455⟩,⟨Z1299,(R Z5159 u38 38),Z1299,Z1299⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5915,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6695 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4610 u38 38),Z7588,(R u108 Z611 108)⟩,⟨Z1403,(R Z5303 u84 84),Z1403,Z1403⟩,⟨Z2383,(R Z6078 u70 70),Z2383,Z2383⟩,⟨Z3213,Z6790,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z6991 u70 70),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4899,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6258,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3704,Z7142,(R (R Z270 u22 22) u38 38)⟩,⟨Z1142,Z5050,Z1142,Z1142⟩,⟨Z1989,(R Z5793 u38 38),Z1989,Z1989⟩,⟨(R (R Z2906 u104 104) u118 118),Z6535,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z497,(R (R Z3986 u22 22) u86 86),(R Z7288 u118 118),Z497⟩,⟨Z1321,Z5188,Z1321,Z1321⟩,⟨Z2241,Z5972,Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R Z6719 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4754,(R Z7641 u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R (R Z5329 u22 22) u86 86) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6110,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6827 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z7041,Z88⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4934 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1773 36),(R (R Z5599 u38 38) u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2695 u84 84),Z6310,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7180,(R u79 Z340 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5074 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5816 u38 38),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4218 u38 38) u84 84),Z7342,(R u15 Z531 15)⟩,⟨Z1337,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1337,Z1337⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨(R u108 Z3116 108),Z6739,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z710,(R Z4782 u84 84),Z7684,Z710⟩,⟨Z1480,(R (R Z5350 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2517 49),Z6160,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3262 127),Z6847,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7081,(R u65 Z130 65)⟩,⟨Z941,(R Z4970 u38 38),Z941,Z941⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5681,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2744 113),Z6428,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7227,(R u1 Z408 1)⟩,⟨Z1282,Z5114,Z1282,Z1282⟩,⟨(R u106 Z2115 106),Z5855,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3004,Z6619,Z3004,Z3004⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4290 u22 22) u86 86),Z7428,(R Z590 u44 44)⟩,⟨Z1382,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1382,Z1382⟩,⟨Z2348,(R Z6034 u70 70),Z2348,Z2348⟩,⟨Z3175,Z6760,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4825,(R Z7732 u118 118),(R u79 Z743 79)⟩,⟨Z1504,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6194,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z6883 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3405,(R Z6929 u70 70),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4877,(R Z7851 u118 118),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5412 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2593 u118 118),Z6232,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3661,Z7120,(R u1 Z201 1)⟩,⟨Z1023,(R Z5026 u38 38),Z1023,Z1023⟩,⟨Z1919,(R Z5738 u96 96),Z1919,Z1919⟩,⟨(R u127 Z2846 127),Z6495,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3874,Z7257,(R Z481 u42 42)⟩,⟨Z1303,(R Z5163 u38 38),Z1303,Z1303⟩,⟨(R u106 Z2181 106),(R Z5955 u70 70),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3051 127),Z6700,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4694,(R Z7603 u118 118),(R u15 Z622 15)⟩,⟨Z1407,(R Z5311 u84 84),Z1407,Z1407⟩,⟨Z2388,(R Z6090 u70 70),Z2388,Z2388⟩,⟨(R Z3224 u118 118),Z6807,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z6998 u70 70),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4910 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5553 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6270,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3722,Z7160,Z300⟩,⟨(R u88 Z1156 88),Z5054,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2019,(R Z5803 u38 38),Z2019,Z2019⟩,⟨(R u49 Z2926 49),Z6540,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4058 u22 22) u86 86),(R Z7292 u118 118),(R u106 Z501 106)⟩,⟨Z1325,Z5192,Z1325,Z1325⟩,⟨(R u108 Z2274 108),Z5984,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,(R Z6725 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z678,Z4760,Z7649,Z678⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5335 u22 22) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6128,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6831,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,Z7047,(R u1 Z101 1)⟩,⟨(R Z915 u86 86),(R (R Z4939 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1791,(R Z5607 u96 96),Z1791,Z1791⟩,⟨(R (R Z2699 u84 84) u100 100),Z6334,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,Z7187,(R u79 Z346 79)⟩,⟨Z1236,(R (R (R Z5079 u22 22) u38 38) u86 86),Z1236,Z1236⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5826,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2987,Z6579,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4255 u22 22) u86 86),Z7354,(R u79 Z545 79)⟩,⟨Z1341,(R (R Z5226 u38 38) u84 84),Z1341,Z1341⟩,⟨Z2326,Z6018,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4790 u22 22) u38 38) u86 86),Z7688,(R Z719 u70 70)⟩,⟨Z1490,(R (R Z5355 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z6854 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z158,Z3596,Z7098,Z158⟩,⟨(R Z965 u84 84),Z4987,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1834 36),Z5701,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2775 u22 22),Z6448,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,Z7234,(R u1 Z424 1)⟩,⟨Z1287,(R Z5129 u38 38),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5863,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3008 106),Z6628,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z599,(R (R Z4306 u22 22) u86 86),Z7450,Z599⟩,⟨Z1390,(R (R Z5266 u84 84) u96 96),Z1390,Z1390⟩,⟨Z2364,(R Z6040 u70 70),Z2364,Z2364⟩,⟨Z3188,Z6767,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),(R Z4838 u96 96),(R Z7746 u118 118),(R u79 Z747 79)⟩,⟨Z1512,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2542 49),Z6199,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z6890 u70 70),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z6971 u70 70),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4881,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5416 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6244,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,(R Z7126 u118 118),(R u1 Z213 1)⟩,⟨Z1063,Z5032,Z1063,Z1063⟩,⟨Z1955,(R Z5748 u96 96),Z1955,Z1955⟩,⟨(R u127 Z2852 127),Z6512,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3880,(R Z7263 u118 118),(R Z485 u42 42)⟩,⟨Z1307,Z5169,Z1307,Z1307⟩,⟨Z2203,Z5959,Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6708,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4735 u22 22) u86 86),Z7629,(R u79 Z645 79)⟩,⟨Z1411,(R (R Z5315 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u106 Z2392 106),(R (R Z6095 u70 70) u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3228 u118 118),Z6817,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R (R Z7025 u70 70) u118 118),(R u1 Z45 1)⟩,⟨Z864,Z4919,Z864,Z864⟩,⟨Z1712,Z5561,Z1712,Z1712⟩,⟨(R u36 Z2661 36),Z6282,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,Z7169,(R u15 Z315 15)⟩,⟨(R u88 Z1162 88),(R Z5061 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),(R Z5807 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z6555,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4142,Z7331,(R u106 Z505 106)⟩,⟨Z1329,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1329,Z1329⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5988,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3108,(R Z6730 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z689,(R Z4770 u84 84),Z7657,Z689⟩,⟨Z1454,(R (R Z5339 u22 22) u86 86),Z1454,Z1454⟩,⟨(R Z2477 u44 44),Z6135,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6837 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z7056,(R u65 Z115 65)⟩,⟨Z924,(R (R Z4944 u22 22) u86 86),Z924,Z924⟩,⟨(R Z1813 u100 100),Z5628,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),Z6346,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u40 Z357 40),Z3771,Z7215,(R u40 Z357 40)⟩,⟨Z1248,(R (R Z5084 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2099,Z5832,Z2099,Z2099⟩,⟨Z2992,Z6591,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4263 u22 22) u86 86),Z7392,(R u79 Z556 79)⟩,⟨Z1364,(R (R Z5236 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2331,(R Z6024 u118 118),Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z6749,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4796 u22 22) u86 86),Z7702,(R Z723 u70 70)⟩,⟨Z1494,(R (R Z5362 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6172,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z6870,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z162,Z3615,(R Z7105 u118 118),Z162⟩,⟨Z972,(R Z4991 u96 96),Z972,Z972⟩,⟨Z1891,(R (R Z5717 u38 38) u96 96),Z1891,Z1891⟩,⟨(R (R Z2779 u22 22) u38 38),Z6455,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,Z7238,(R u65 Z437 65)⟩,⟨Z1291,Z5137,Z1291,Z1291⟩,⟨(R u106 Z2169 106),Z5869,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,Z6664,Z3013,Z3013⟩⟩,⟨⟨Z603,Z4454,Z7568,Z603⟩,⟨Z1395,(R (R Z5280 u38 38) u84 84),Z1395,Z1395⟩,⟨(R u106 Z2375 106),(R Z6056 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3194,Z6775,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),(R Z4851 u96 96),Z7767,(R u79 Z751 79)⟩,⟨(R Z1525 u22 22),(R (R Z5391 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2546 49),Z6211,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6898 u70 70),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3345,(R Z6906 u70 70),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4868 u38 38),Z7814,(R u79 Z757 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5404 u22 22) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2551 49),Z6222,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3632,Z7110,(R (R Z190 u84 84) u100 100)⟩,⟨Z980,(R Z5009 u96 96),Z980,Z980⟩,⟨Z1899,(R (R Z5723 u38 38) u96 96),Z1899,Z1899⟩,⟨(R u63 Z2815 63),Z6472,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7245,(R u65 Z449 65)⟩,⟨Z1296,(R Z5146 u96 96),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5879 u70 70),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3025 63),Z6691,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z608,(R Z4590 u38 38),Z7578,Z608⟩,⟨Z1400,(R Z5286 u84 84),Z1400,Z1400⟩,⟨(R u106 Z2380 106),(R Z6063 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3200,Z6782,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R Z6982 u70 70),(R u65 Z34 65)⟩,⟨(R u79 Z791 79),Z4893,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1629,(R Z5510 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6254,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,Z7134,(R u65 Z239 65)⟩,⟨Z1075,Z5046,Z1075,Z1075⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5790 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2881 u24 24),(R Z6528 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z492 106),Z3885,Z7280,(R u106 Z492 106)⟩,⟨Z1318,Z5183,Z1318,Z1318⟩,⟨(R u108 Z2223 108),Z5964,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R Z6715 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4749,Z7637,(R u79 Z657 79)⟩,⟨Z1424,(R (R Z5326 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6104,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z6823,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R (R Z7036 u70 70) u118 118),(R u65 Z70 65)⟩,⟨(R Z887 u22 22),(R (R Z4926 u84 84) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1761 u100 100),Z5581,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2678,Z6292,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z331 79),Z3747,Z7177,(R u79 Z331 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5070 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z2038 40),(R Z5813 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2955 113),(R Z6562 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,Z7339,(R u15 Z519 15)⟩,⟨Z1334,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1334,Z1334⟩,⟨Z2300,Z5996,Z2300,Z2300⟩,⟨(R u108 Z3113 108),Z6736,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z703,(R Z4778 u84 84),(R Z7676 u118 118),Z703⟩,⟨Z1471,(R (R Z5346 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6155,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6844,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7071,(R u65 Z127 65)⟩,⟨Z936,(R (R Z4951 u22 22) u86 86),Z936,Z936⟩,⟨(R u36 Z1821 36),(R Z5660 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),Z6411,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3814,Z7224,(R u88 Z396 88)⟩,⟨Z1265,(R Z5106 u38 38),Z1265,Z1265⟩,⟨Z2109,Z5837,Z2109,Z2109⟩,⟨(R u106 Z3001 106),Z6600,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z579,(R (R (R Z4279 u22 22) u38 38) u86 86),Z7422,Z579⟩,⟨Z1375,(R Z5246 u84 84),Z1375,Z1375⟩,⟨Z2344,(R Z6030 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6755,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4817 u38 38),Z7729,(R u15 Z737 15)⟩,⟨Z1500,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6188,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z6880,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R (R Z6915 u70 70) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4873 u38 38),Z7841,(R u15 Z761 15)⟩,⟨(R Z1551 u86 86),(R (R Z5409 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2575 113),(R Z6228 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3641,Z7117,Z194⟩,⟨Z990,(R Z5023 u38 38),Z990,Z990⟩,⟨Z1906,(R Z5729 u96 96),Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R Z6488 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3866,Z7254,Z459⟩,⟨Z1300,(R Z5160 u38 38),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5918,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6696 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z612,(R Z4617 u38 38),Z7594,Z612⟩,⟨Z1404,(R Z5307 u84 84),Z1404,Z1404⟩,⟨(R u106 Z2385 106),(R Z6080 u70 70),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3216,(R Z6791 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z6993 u70 70),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4900,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5533 u38 38) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3706,Z7144,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1151 u24 24),Z5051,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1990,(R Z5794 u38 38),Z1990,Z1990⟩,⟨Z2912,Z6536,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z498 106),(R Z4014 u38 38),Z7289,(R u106 Z498 106)⟩,⟨Z1322,Z5189,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5980,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6720 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z669,Z4756,Z7642,Z669⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5331 u22 22) u38 38) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6112,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6828,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7042,(R u1 Z91 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4935 u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1774 36),(R Z5604 u96 96),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6311,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,Z7184,(R u79 Z341 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5075 u22 22) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5823,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z2965,Z6567,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z539 79),(R Z4238 u84 84),Z7343,(R u79 Z539 79)⟩,⟨Z1338,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1338,Z1338⟩,⟨Z2314,Z6013,Z2314,Z2314⟩,⟨(R u108 Z3117 108),Z6740,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z713,(R (R Z4785 u22 22) u86 86),(R Z7685 u118 118),Z713⟩,⟨Z1481,(R (R Z5351 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R Z6162 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z6848,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7095,Z141⟩,⟨Z960,Z4977,Z960,Z960⟩,⟨(R u36 Z1828 36),Z5683,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3829,Z7228,(R u1 Z411 1)⟩,⟨Z1283,(R Z5118 u38 38),Z1283,Z1283⟩,⟨(R u106 Z2116 106),Z5856,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3005 106),Z6620,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4294 u22 22) u86 86),Z7431,(R Z591 u44 44)⟩,⟨Z1387,(R (R Z5260 u84 84) u96 96),Z1387,Z1387⟩,⟨Z2351,(R Z6035 u70 70),Z2351,Z2351⟩,⟨Z3177,Z6761,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),(R Z4827 u96 96),Z7738,(R u79 Z744 79)⟩,⟨Z1506,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2539 113),Z6195,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3296 127),(R Z6884 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z6936 u70 70),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z4878,(R Z7852 u118 118),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5413 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6234,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3663,Z7122,(R u1 Z206 1)⟩,⟨Z1038,(R Z5027 u38 38),Z1038,Z1038⟩,⟨Z1920,(R Z5743 u96 96),Z1920,Z1920⟩,⟨(R u127 Z2847 127),Z6496,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3875,Z7259,(R Z482 u42 42)⟩,⟨Z1304,(R Z5164 u38 38),Z1304,Z1304⟩,⟨(R u106 Z2182 106),(R Z5956 u70 70),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3056 127),(R Z6703 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4696,Z7604,(R u15 Z630 15)⟩,⟨Z1408,(R Z5312 u84 84),Z1408,Z1408⟩,⟨Z2389,(R Z6091 u70 70),Z2389,Z2389⟩,⟨(R Z3225 u118 118),Z6808,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z6999 u70 70) u118 118),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4912 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5555 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3733,(R Z7161 u118 118),(R u15 Z305 15)⟩,⟨(R u88 Z1158 88),Z5055,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),(R Z5804 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),Z6546,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z502,(R (R Z4060 u22 22) u86 86),Z7295,Z502⟩,⟨Z1326,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1326,Z1326⟩,⟨(R u108 Z2275 108),Z5985,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3105 108),(R Z6727 u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z682,Z4764,(R Z7650 u118 118),Z682⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5336 u22 22) u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6833,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3539,Z7050,(R u1 Z103 1)⟩,⟨Z917,(R (R Z4940 u22 22) u86 86),Z917,Z917⟩,⟨Z1808,(R Z5621 u38 38),Z1808,Z1808⟩,⟨Z2700,Z6336,Z2700,Z2700⟩⟩,⟨⟨Z349,Z3765,Z7190,Z349⟩,⟨Z1241,(R (R Z5080 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨(R Z2989 u42 42),Z6580,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4258 u22 22) u86 86),Z7359,(R u79 Z550 79)⟩,⟨Z1343,(R Z5227 u84 84),Z1343,Z1343⟩,⟨Z2328,Z6019,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6746 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,(R (R Z4791 u22 22) u86 86),Z7694,Z720⟩,⟨Z1491,(R (R Z5359 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6859,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3598,Z7099,(R u36 Z159 36)⟩,⟨(R Z966 u84 84),Z4988,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5704,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6450,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3845,Z7235,(R u1 Z426 1)⟩,⟨Z1288,Z5134,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5864,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3009,Z6659,Z3009,Z3009⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4310 u22 22) u86 86),(R Z7451 u118 118),(R u108 Z600 108)⟩,⟨Z1392,(R (R Z5267 u84 84) u96 96),Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6050 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3190,Z6768,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z748 79),Z4843,Z7756,(R u79 Z748 79)⟩,⟨Z1513,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6200,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z6891 u70 70),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R Z6972 u70 70),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),Z4882,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5417 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6246,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,Z7127,(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),Z5033,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5749 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2859,Z6518,Z2859,Z2859⟩⟩,⟨⟨Z486,Z3881,Z7264,Z486⟩,⟨Z1308,Z5171,Z1308,Z1308⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z6710 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4737,Z7631,(R u79 Z646 79)⟩,⟨Z1412,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1412,Z1412⟩,⟨(R u106 Z2393 106),(R (R Z6096 u70 70) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3229 u118 118),Z6818,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R Z7031 u70 70),(R u65 Z63 65)⟩,⟨Z878,Z4920,Z878,Z878⟩,⟨(R (R Z1737 u38 38) u42 42),Z5562,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u36 Z2664 36),Z6284,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z317 15),Z3741,(R Z7170 u118 118),(R u15 Z317 15)⟩,⟨Z1171,(R (R Z5062 u84 84) u96 96),Z1171,Z1171⟩,⟨Z2029,(R Z5808 u38 38),Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6556,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z506,(R Z4146 u96 96),Z7332,Z506⟩,⟨Z1330,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5990,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3109 108),Z6731,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z690,(R Z4771 u84 84),(R Z7658 u118 118),Z690⟩,⟨Z1455,(R (R Z5340 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u108 Z2492 108),Z6136,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3255 127),Z6838,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,Z7057,(R u65 Z116 65)⟩,⟨Z925,(R (R Z4947 u22 22) u86 86),Z925,Z925⟩,⟨(R Z1814 u100 100),Z5638,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),Z6348,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3773,Z7216,(R u40 Z360 40)⟩,⟨Z1259,(R (R Z5085 u22 22) u86 86),Z1259,Z1259⟩,⟨(R Z2104 u42 42),Z5833,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2994 106),Z6592,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4266 u22 22) u86 86),(R Z7393 u118 118),(R u79 Z557 79)⟩,⟨Z1366,(R (R Z5238 u38 38) u84 84),Z1366,Z1366⟩,⟨Z2338,Z6025,Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6751,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4797 u22 22) u86 86),Z7704,(R u15 Z726 15)⟩,⟨Z1495,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6174,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z6872 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z172,Z3616,Z7106,Z172⟩,⟨Z973,Z5001,Z973,Z973⟩,⟨(R Z1892 u38 38),(R (R Z5719 u38 38) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6456,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z7239,(R u65 Z440 65)⟩,⟨Z1292,(R (R Z5139 u38 38) u96 96),Z1292,Z1292⟩,⟨(R u106 Z2170 106),Z5870,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R Z6667 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z604 108),(R Z4470 u96 96),Z7574,(R u108 Z604 108)⟩,⟨Z1396,(R (R Z5281 u38 38) u84 84),Z1396,Z1396⟩,⟨Z2376,(R Z6058 u70 70),Z2376,Z2376⟩,⟨Z3195,Z6776,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z752 79),(R Z4853 u96 96),(R Z7768 u118 118),(R u79 Z752 79)⟩,⟨Z1532,(R (R Z5393 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2547 49),Z6212,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z6899 u70 70) u118 118),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36505 ok36505)

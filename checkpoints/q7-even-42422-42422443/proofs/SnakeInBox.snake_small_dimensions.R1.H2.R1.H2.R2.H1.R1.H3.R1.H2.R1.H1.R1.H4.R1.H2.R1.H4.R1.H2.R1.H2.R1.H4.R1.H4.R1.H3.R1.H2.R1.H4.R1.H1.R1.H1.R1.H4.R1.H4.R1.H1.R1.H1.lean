import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s36522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 1044957722250641476) (lf 57349)) (node (lf 1564823) (lf 918841538581725238) (lf 882795694703280164) (lf 1564823)) (node (lf 95509714816837451367415836) (lf 6862999529118679597084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778560549) (lf 1080983764853276736) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3277149) (lf 666607519426314248) (lf 84122371432581)) (node (lf 57727112224777) (lf 1080983768276009050) (lf 8117450191423830261802) (lf 57727112224777)) (node (lf 58829979607051) (lf 918834384642424872) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211023) (lf 1004393985495842824) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 8560181037701221892104) (lf 10403094675)) (node (lf 31339638579221) (lf 9150404794865009737744) (lf 891820485607211076) (lf 31339638579221)) (node (lf 1728595) (lf 1080966172666970156) (lf 1728595) (lf 1728595)) (node (lf 70926621122665) (lf 860288694903832612) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876937) (lf 13086752808) (lf 7305793440084505690132) (lf 10268876937)) (node (lf 35737953542185) (lf 810731502253277208) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398229021) (lf 8043708256622689763380) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 105014769909802) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335431) (lf 3277113) (lf 108859436556358) (lf 1335431)) (node (lf 88521156264080) (lf 102265520914490) (lf 6789167522324991524902) (lf 88521156264080)) (node (lf 1564859) (lf 8855274910680699322396) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 981896875395989580) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3178861) (lf 6936723444023752441864) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 6641512492847125954576) (lf 846774593728774194) (lf 8633913991695749628042)) (node (lf 5167996997) (lf 112156629106728) (lf 5167996997) (lf 5167996997)) (node (lf 7584194665) (lf 1004418174752014344) (lf 7584194665) (lf 7584194665))) (node (node (lf 10182836931263069331460) (lf 878301993096364056) (lf 6567779561946705330196) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 8043708236831480463376) (lf 111058459918410) (lf 64325524299797)) (node (lf 1728661) (lf 1117004865827602476) (lf 1728661) (lf 1728661)) (node (lf 8389615707) (lf 990882084351082532) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 100066497314860) (lf 945837292856688660) (lf 12550643867)) (node (lf 136351858475188) (lf 981868287690801176) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353181) (lf 837769592691966006) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 105015306715186) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 115461539594322) (lf 10000343173)) (node (lf 98967120789636) (lf 131954482479168) (lf 828753598149492774) (lf 98967120789636)) (node (lf 1728707) (lf 9298086840443081441308) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 9298239990318203011150) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112160656195716) (lf 3252619) (lf 765686710691774472) (lf 112160656195716)) (node (lf 11745452175) (lf 79169132494864) (lf 7305793459875714990136) (lf 11745452175)) (node (lf 5302214671) (lf 1135039055815114792) (lf 5302214671) (lf 5302214671)) (node (lf 16846315731) (lf 1004396185324437524) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 107212853018652) (lf 6936741465019331723284) (lf 1237015)) (node (lf 828761849185206420) (lf 702645109048705048) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577650887) (lf 1117024657037197356) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366109) (lf 1004406082137194534) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020038606868) (lf 136352529055788) (lf 6789167521225479897124) (lf 10478164998020038606868)) (node (lf 138001394393259) (lf 981868288093667352) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 981884780768084022) (lf 942181) (lf 942181)) (node (lf 3227925) (lf 1044936275599810616) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 127551134302303) (lf 11208302727)) (node (lf 127005875364007) (lf 981897979403911246) (lf 801734199945347114) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 119852807585832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764498567338) (lf 122606687084582) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187857) (lf 3383707) (lf 828737106011947016) (lf 1187857)) (node (lf 92487031319406406267060242) (lf 783705504295010320) (lf 882808888305942588) (lf 92487031319406406267060242)) (node (lf 925775) (lf 1080962874132037676) (lf 925775) (lf 925775)) (node (lf 8121147495) (lf 1004423673115541524) (lf 8121147495) (lf 8121147495))) (node (node (lf 31338296188949) (lf 89620667432988) (lf 7231952420594004721684) (lf 31338296188949)) (node (lf 7010591510958326464662) (lf 1134990677302902808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 819754092523339828) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 860285396771553322) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 1135014320159031342) (lf 7453313358275015016484) (lf 221207)) (node (lf 33539064504365) (lf 1080949679992406044) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 9298077849736501100602) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 1044957721713770556) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 107764958265412) (lf 155655)) (node (lf 2214830105) (lf 981884785264377910) (lf 8560181053094384680996) (lf 2214830105)) (node (lf 139100905971869) (lf 9150395794262824747036) (lf 139100905971869) (lf 139100905971869)) (node (lf 127558718357668) (lf 138546787385408) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 83572078723204) (lf 3408225) (lf 6789140484234552836104) (lf 83572078723204)) (node (lf 1400875) (lf 131948912312355) (lf 7453376411968333201450) (lf 1400875)) (node (lf 120410416455883) (lf 1080963973643681832) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 1004403881100640264) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 107212048171024) (lf 909801898767892488) (lf 14161207443)) (node (lf 64325524299827) (lf 927820693310537744) (lf 8560280149878373056580) (lf 64325524299827)) (node (lf 12470512451469747699730) (lf 113254932676652) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872496543863466164280) (lf 882810541331480612) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 117660831105064) (lf 8560172037099036901396) (lf 12416458905)) (node (lf 66524279119913) (lf 7600878297068635340824) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057693) (lf 9298086853637220974644) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 860290894866645042) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1044946171204460618) (lf 1597579)) (node (lf 417827) (lf 1135009371618508858) (lf 8560054953404329705510) (lf 417827)) (node (lf 11806492703664705601592) (lf 85768349941788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 1117004865827766348) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279627) (lf 3342701) (lf 8560036922513145774088) (lf 10537279627)) (node (lf 59927477723173) (lf 9150269686876188377104) (lf 882803391284674610) (lf 59927477723173)) (node (lf 59928551710789) (lf 981897974504865832) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952553) (lf 1044957718224109576) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312403) (lf 107212584779800) (lf 7305649324896429572116) (lf 10537312403)) (node (lf 103916265447603) (lf 9298086833846011674640) (lf 1044956067614490716) (lf 103916265447603)) (node (lf 1810581) (lf 1080977167783411756) (lf 1810581) (lf 1810581)) (node (lf 16980599019) (lf 105014367191076) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 4496818220) (lf 1044916484659019796) (lf 12550627467)) (node (lf 136351858458776) (lf 1134990677303099416) (lf 136351858458776) (lf 136351858458776)) (node (lf 794719) (lf 981884780365217846) (lf 794719) (lf 794719)) (node (lf 141304157634800) (lf 860290895269298232) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1351813) (lf 3424585) (lf 122609640308818) (lf 1351813)) (node (lf 1026919682161262724) (lf 927853678659469347) (lf 846767996659007526) (lf 1026919682161262724)) (node (lf 13758931077) (lf 1080949679992864796) (lf 13758931077) (lf 13758931077)) (node (lf 136355080093924) (lf 1080981565830070358) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5301723147) (lf 3449251) (lf 7231925392399170682888) (lf 5301723147)) (node (lf 131403384971407) (lf 1080943082922639376) (lf 882806689282687032) (lf 131403384971407)) (node (lf 131405532717255) (lf 95661806960684) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 1004403881905946644) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 878300893853155356) (lf 7748398204264028389396) (lf 5838921751)) (node (lf 31339772796967) (lf 9150287705672744402968) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040023) (lf 6862999539014284247086) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658419772) (lf 891817740720455718) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832345243) (lf 138551552344108) (lf 7453250307880231714852) (lf 14832345243)) (node (lf 138001260109979) (lf 1116976278525444120) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1116992771199860790) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 122607895412792) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 14966227052) (lf 11208417415)) (node (lf 1035927981531652258) (lf 1080977171206242382) (lf 8117396148228301717546) (lf 1035927981531652258)) (node (lf 4765294601) (lf 138546786959400) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930637) (lf 122608834625599) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956873) (lf 107212852977692) (lf 7748479262460251439112) (lf 9731956873)) (node (lf 102816485367955) (lf 7527082309176361648144) (lf 909830486070214716) (lf 102816485367955)) (node (lf 7583948817) (lf 100059853537324) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 105013293449236) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598984) (lf 1116999920441557020) (lf 8117396136133673811988) (lf 10330428900450345598984)) (node (lf 9076653868811560468630) (lf 83567179038744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 9150422829054728552500) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 1004406082405629994) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 878304193998700596) (lf 828752498637864996) (lf 778263)) (node (lf 68723570860077) (lf 819740897712635932) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 1116994970223116346) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 122608163913788) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 945864779774967878) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 1116992774085738550) (lf 8560235096289913225252) (lf 4362346521)) (node (lf 138551150198940) (lf 819740900531290140) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 8043708269816829296716) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3514795) (lf 7453223270889304653832) (lf 2885804043)) (node (lf 90068884478223274941366282) (lf 138549404860512) (lf 891806191956049962) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 112155286831144) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 882810539452432392) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 878287699444989976) (lf 945830696323792904) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 7600977371862391160848) (lf 107759925035076) (lf 33538930286629)) (node (lf 14430134419) (lf 131948912050220) (lf 14430134419) (lf 14430134419)) (node (lf 136905775456441) (lf 891802892548751396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378251) (lf 13087014952) (lf 8560181044298291658772) (lf 1946378251)) (node (lf 66524816023577) (lf 9150404799263056248856) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441746460) (lf 9298140896832749518900) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8658067577) (lf 1004410480989077554) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3375425) (lf 111063493148746) (lf 1089541)) (node (lf 1466531) (lf 113260637044800) (lf 801732000385220646) (lf 1466531)) (node (lf 1597507) (lf 7600977378459460927516) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 963883576398102606) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758505093) (lf 3482023) (lf 6789167505832317108232) (lf 13758505093)) (node (lf 1433647) (lf 702640711002193936) (lf 1044932977870307378) (lf 1433647)) (node (lf 7315628109) (lf 1135020364117164072) (lf 7315628109) (lf 7315628109)) (node (lf 8255348851) (lf 105012488208392) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190661) (lf 963859940656201752) (lf 6272640663966070390804) (lf 99516071190661)) (node (lf 103915996995733) (lf 9298140877041540218896) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1080981565829988396) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 90167738884132) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 113262784528428) (lf 6567788577942053109796) (lf 1286173)) (node (lf 32439015923739) (lf 8855355973274968883224) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1135007169977516086) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 1004411580903374904) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3260747) (lf 122610311331932) (lf 1105927)) (node (lf 56628540153895) (lf 112161125564492) (lf 8560181054193896308774) (lf 56628540153895)) (node (lf 6912925767) (lf 95660598984744) (lf 6912925767) (lf 6912925767)) (node (lf 7315742795) (lf 1135026961187078234) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3219847) (lf 6936804508817045258248) (lf 9731956871)) (node (lf 1966254) (lf 819734300642869264) (lf 909828287583830072) (lf 1966254)) (node (lf 1071978770998050958) (lf 1135002771930857516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 882786897200971796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 6789203541226405904404) (lf 14429659287)) (node (lf 101717107957927) (lf 819738698689347608) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644751512) (lf 837765194645454894) (lf 16644751512) (lf 16644751512)) (node (lf 139105067049149) (lf 1004418176765280294) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12684861589) (lf 107214061174830) (lf 6936777502612443775012) (lf 12684861589)) (node (lf 9224227824150620029082) (lf 9298275989428408090648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 918836583665762362) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 882808887433527356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3539287) (lf 6567707497755597504520) (lf 1122313)) (node (lf 31338833174565) (lf 1135020368882270286) (lf 7231970447087142141994) (lf 31338833174565)) (node (lf 860229) (lf 918833285130780712) (lf 860229) (lf 860229)) (node (lf 68726792233005) (lf 12818677855) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10805715081) (lf 878287698908119056) (lf 846751504521461768) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 9150395787665754980368) (lf 990895279363031100) (lf 6863008549520194945170)) (node (lf 7584096333) (lf 100062001020972) (lf 7584096333) (lf 7584096333)) (node (lf 16712130743) (lf 81371645861908) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 13086588968) (lf 7231970434992514236436) (lf 10268893333)) (node (lf 31339772813337) (lf 83569326522392) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 1116991671687970868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 891817740988891178) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 981883685752750132) (lf 7748479277853414228004) (lf 1319055)) (node (lf 68723839311925) (lf 927827290380140572) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 981896874993221696) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 1004413780731969604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1044943972181205062) (lf 1335429)) (node (lf 6510092321) (lf 107214866481210) (lf 1044925280752042020) (lf 6510092321)) (node (lf 532543) (lf 837755296893321244) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 8043744298613848326220) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269899) (lf 3260771) (lf 738665112927502344) (lf 1269899)) (node (lf 837765199679471754) (lf 1135039060579942512) (lf 6936804531906789441586) (lf 837765199679471754)) (node (lf 8634004080183119200394) (lf 131948912050216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 1004411577682149384) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 107212584615960) (lf 1044909887589253128) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 8855355968876922372112) (lf 1044943972449714246) (lf 64325255864357)) (node (lf 133605092909203) (lf 963882476215304236) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018041) (lf 945860936114782244) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107127819) (lf 138549404860456) (lf 8560199058696801173524) (lf 6107127819)) (node (lf 136901614297269) (lf 8855274908481676066840) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766861) (lf 9150666023434607001652) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034785) (lf 1004418177570586674) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1004423677276291154) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 119859854393408) (lf 7305739406784581795878) (lf 88255274414894044227608610)) (node (lf 680003) (lf 9298077833243826683932) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 1080977167783559246) (lf 7584161833) (lf 7584161833))) (node (node (lf 918820095555354756) (lf 3228021) (lf 7453250292487068925960) (lf 918820095555354756)) (node (lf 11142112669538808283150) (lf 9297861653864642740240) (lf 8117414170323392626744) (lf 11142112669538808283150)) (node (lf 14832738501) (lf 131948912312360) (lf 14832738501) (lf 14832738501)) (node (lf 8255332403) (lf 1004392886789505044) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312389) (lf 1080971123154092056) (lf 747678909252026388) (lf 10537312389)) (node (lf 101716973625493) (lf 9298275985030361579536) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 1135026961187029036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 1004400584578973734) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962132) (lf 10939531308) (lf 8117315080136474017828) (lf 10478020867438799962132)) (node (lf 103916399648939) (lf 8855364980474223640600) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321697) (lf 927841585239539766) (lf 6510321697) (lf 6510321697)) (node (lf 3293449) (lf 1004418177973239864) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 127556167499880) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 1117004870861127756) (lf 8560280133385698639910) (lf 88859811120685952419553314)) (node (lf 127007486173319) (lf 4295327784) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943787) (lf 1135039055815114848) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3473789) (lf 7748461248061741924360) (lf 13892706443)) (node (lf 1466419) (lf 79171280011280) (lf 1044936275868319800) (lf 1466419)) (node (lf 6510207053) (lf 918833285130780716) (lf 6510207053) (lf 6510207053)) (node (lf 13724936101522781798452) (lf 945860935041040404) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 7453286327881157722132) (lf 14429642887)) (node (lf 135802102669479) (lf 981868287690604568) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 927837187193028654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 105014501408806) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270363) (lf 95668451147822) (lf 801730901410463780) (lf 270363)) (node (lf 35738222026805) (lf 918820090991149084) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 1116994970222854202) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 945860937725395004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751602697) (lf 3490139) (lf 7453151213295266594824) (lf 2751602697)) (node (lf 57728185999399) (lf 1135024762163740739) (lf 846770195682263082) (lf 57728185999399)) (node (lf 1477237857080344584) (lf 1080962874132037672) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 110016824881924623630434348) (lf 860277697908342792) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5570207763) (lf 878301992559493136) (lf 8560172030501967134728) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 7527091316375616405520) (lf 7453376426261984362564) (lf 8929061901273685835922)) (node (lf 794641) (lf 102258876825644) (lf 794641) (lf 794641)) (node (lf 16577781943) (lf 860280998322323492) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 100066497314856) (lf 8117414150532183326740) (lf 88520954912905)) (node (lf 66524816023607) (lf 6715425574329711493144) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 8855355988668131672116) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 1004423674591936554) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 837769597188259894) (lf 846766897684250660) (lf 1269903)) (node (lf 33538661785629) (lf 1080949679992438812) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693637) (lf 1135019264605519936) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 990899676537126980) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 107764958199876) (lf 90117)) (node (lf 1826967) (lf 927841589735833654) (lf 7453376408669798318116) (lf 1826967)) (node (lf 103916399665309) (lf 810733699129049116) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638241477) (lf 1135026961187029056) (lf 15638241477) (lf 15638241477))) (node (node (lf 684626317392527492) (lf 3293533) (lf 6125057697579801018376) (lf 684626317392527492)) (node (lf 57728185999369) (lf 1117012567442522202) (lf 8560172049193664806954) (lf 57728185999369)) (node (lf 99740291233317385855918146) (lf 927841584031383592) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 860280996443275272) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 891787500258377736) (lf 12013707411)) (node (lf 64325255864371) (lf 9297978747454954586128) (lf 891820486144081988) (lf 64325255864371)) (node (lf 63228026216531) (lf 1116994970222805036) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621122617) (lf 1004403882979688484) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12416393365) (lf 112161125400616) (lf 7453367392674450538516) (lf 12416393365)) (node (lf 35737953542169) (lf 9297969744653746339864) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 927840485727911988) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 122606955954218) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597575) (lf 3359035) (lf 122608835002438) (lf 1597575)) (node (lf 303139) (lf 107214866743354) (lf 6936741474914936373286) (lf 303139)) (node (lf 1564855) (lf 9150422815860589019164) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 8855419052257054507084) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3244397) (lf 7231871349203642138632) (lf 11476885643)) (node (lf 33538124898341) (lf 6715299469142098378768) (lf 846774594265645106) (lf 33538124898341)) (node (lf 6241755211) (lf 1080976068271767592) (lf 6241755211) (lf 6241755211)) (node (lf 8657969261) (lf 990866691188293640) (lf 8657969261) (lf 8657969261))) (node (node (lf 99516071190675) (lf 837759151089598488) (lf 6789140490831622602772) (lf 99516071190675)) (node (lf 64324987297813) (lf 927820694518611984) (lf 1044950569519480914) (lf 64324987297813)) (node (lf 14832787605) (lf 1135019264605519916) (lf 14832787605) (lf 14832787605)) (node (lf 8389615675) (lf 1004423674189283364) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 107214597963820) (lf 8560280123490093989908) (lf 14698127515)) (node (lf 1116994424628740248) (lf 83569326686232) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139103053652125) (lf 8855274924974350483510) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050873) (lf 122607492759602) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 115455969452114) (lf 11074084997)) (node (lf 125356406513826) (lf 136352529055808) (lf 828753598686363686) (lf 125356406513826)) (node (lf 1613893) (lf 981870487116922908) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 9298276019115222040654) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3375481) (lf 765686711228645384) (lf 1171471)) (node (lf 16040452267) (lf 918813493921382416) (lf 7453367412465659838520) (lf 16040452267)) (node (lf 7449731143) (lf 1135043453861691432) (lf 7449731143) (lf 7449731143)) (node (lf 16846315699) (lf 860285395295158292) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 89620667007004) (lf 7231889370199221420052) (lf 1677910035)) (node (lf 846776247694688404) (lf 8043483061248158040088) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430036119) (lf 1135039055815114796) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366077) (lf 882810541465698342) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020239958036) (lf 138546786959395) (lf 6936741473815424745508) (lf 10478164998020239958036)) (node (lf 138001394393243) (lf 8855419023669752184856) (lf 138001394393243) (lf 138001394393243)) (node (lf 827459) (lf 8855419040162426601526) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 1044957721445335096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 127558315049064) (lf 13355786375)) (node (lf 127005338427527) (lf 981897981551394894) (lf 6936804527508742930474) (lf 127005338427527)) (node (lf 8486466157489704943750) (lf 6442811432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712141) (lf 105014501302310) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 7231970428395444469768) (lf 1224996691971784712)) (node (lf 102816619602099) (lf 7600842263873569800208) (lf 8560181066288524214332) (lf 102816619602099)) (node (lf 647185) (lf 1116991671687872556) (lf 647185) (lf 647185)) (node (lf 8121147479) (lf 1044940126843371540) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 107212853477404) (lf 7305739396888977145876) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 810731499300421656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139035) (lf 9297978767246163886132) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 1004400584847409194) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 819754099167117364) (lf 7748461263454904713252) (lf 221199)) (node (lf 33539064504349) (lf 1116978477548240924) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 927843784262795322) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 105015977803836) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 107759924928580) (lf 155659)) (node (lf 2214830097) (lf 981891933365026870) (lf 891802893421166628) (lf 2214830097)) (node (lf 103916332548252) (lf 9297969746852769595420) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892455) (lf 1117024657037197376) (lf 1892455) (lf 1892455))) (node (node (lf 83572548509830) (lf 3440993) (lf 6936714436824497684488) (lf 83572548509830)) (node (lf 32438747504683) (lf 131952334995552) (lf 7748524317148222898218) (lf 32438747504683)) (node (lf 129206509478091) (lf 1116992771199516712) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 846751500964691976) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 1080953530431176720) (lf 909801899304763400) (lf 12013756563)) (node (lf 29140480991253) (lf 79171280175120) (lf 990899677409542212) (lf 29140480991253)) (node (lf 12470512453668770955282) (lf 117653516058668) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259417144) (lf 882795693293994020) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393353) (lf 119857706909736) (lf 882786898073387028) (lf 12416393353)) (node (lf 66524279119897) (lf 8043600154838469885976) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 963869282746941492) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 1004406082942500914) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1044957722653294666) (lf 1335443)) (node (lf 1351843) (lf 1135014320964337722) (lf 765703203366191142) (lf 1351843)) (node (lf 96718788228421268288241696) (lf 1080949679992602652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1135019264605683788) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758505099) (lf 3285391) (lf 747672312182259720) (lf 13758505099)) (node (lf 1351112876580225060) (lf 9297843639466133225488) (lf 891810590539431986) (lf 1351112876580225060)) (node (lf 59929625469003) (lf 113256140750888) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663541480) (lf 105012488142856) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12147925139) (lf 918823944382414872) (lf 8560027921910960783380) (lf 12147925139)) (node (lf 101716973740197) (lf 963849491537641488) (lf 120954064568412) (lf 101716973740197)) (node (lf 1613973) (lf 1117005965339246636) (lf 1613973) (lf 1613973)) (node (lf 16980599003) (lf 90167202013220) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 13086752812) (lf 1044916485195890708) (lf 14698111115)) (node (lf 1531963) (lf 7600977376260437671960) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 100062001102902) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 1004406083345154104) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3162443) (lf 1044956066809110620) (lf 1613957)) (node (lf 1368103) (lf 927853684363739212) (lf 846767997195878438) (lf 1368103)) (node (lf 1026932878448541828) (lf 1134992876326617116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355549880550) (lf 1135024762163822678) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5301723143) (lf 3506553) (lf 8560090965708674318344) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 1116971880478474256) (lf 8117459206319666413624) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 918829986595848236) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415221) (lf 860290892853379092) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268893331) (lf 819744752848519196) (lf 8117333085738890510356) (lf 10268893331)) (node (lf 65424767508531) (lf 9297861658262689251352) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761433) (lf 810743594733699118) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658288700) (lf 1004411579695415334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813397) (lf 810743601377476654) (lf 8117333094534983532580) (lf 10805813397)) (node (lf 138001260044443) (lf 1134990677303361560) (lf 138001260044443) (lf 138001260044443)) (node (lf 876611) (lf 1135007169977778230) (lf 876611) (lf 876611)) (node (lf 3408153) (lf 105015709433912) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 6051198663690790535176) (lf 13355901063)) (node (lf 1035923583015338118) (lf 1080977173353726030) (lf 8560118005998136262698) (lf 1035923583015338118)) (node (lf 860231) (lf 819754091852234792) (lf 860231) (lf 860231)) (node (lf 68727060930605) (lf 115461539487826) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715081) (lf 107214597963811) (lf 8117414143935113560072) (lf 10805715081)) (node (lf 133603213615283) (lf 7600869285471334072336) (lf 8560235109484052758588) (lf 133603213615283)) (node (lf 794701) (lf 918834384642424876) (lf 794701) (lf 794701)) (node (lf 16712130803) (lf 81371108990996) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345582600) (lf 1134996726765027356) (lf 8560117993903508357140) (lf 10330428900450345582600)) (node (lf 1515577) (lf 918817891967926296) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 9297996781644673400884) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 882810541734133802) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 98966985769012) (lf 828752499174735908) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 837755296490553372) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1135009369001033786) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 891820484734795844) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 1004418178912763974) (lf 1106053)) (node (lf 6509830169) (lf 1116999922186387510) (lf 945846088949710884) (lf 6509830169)) (node (lf 1135011022429913244) (lf 8855256896282189807644) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 927853679867445324) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3539297) (lf 7748371176069194350600) (lf 5033287691)) (node (lf 90068884532266470469812234) (lf 138551552344160) (lf 891806192492920874) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 113254932676648) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 882780300131205128) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 89620398538776) (lf 8560280116893024223240) (lf 1220629)) (node (lf 33538930286613) (lf 7896125277042280857616) (lf 909835983628353606) (lf 33538930286613)) (node (lf 16309248211) (lf 136347495432236) (lf 16309248211) (lf 16309248211)) (node (lf 16712130745) (lf 1004411579561197604) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 131952334995496) (lf 891794097328144404) (lf 3959660571)) (node (lf 66524279021593) (lf 9297978751853001097240) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853197) (lf 1080962874132398132) (lf 14832853197) (lf 14832853197)) (node (lf 8658067569) (lf 1004411580500721714) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 111058459811914) (lf 1409359877)) (node (lf 1351717) (lf 113262784528448) (lf 801732000922091558) (lf 1351717)) (node (lf 565315) (lf 8043699236229295472668) (lf 565315) (lf 565315)) (node (lf 62129454243881) (lf 8855401038958056620110) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758603409) (lf 3539313) (lf 6936741458422261956616) (lf 13758603409)) (node (lf 25841409253391) (lf 7526974222785304559632) (lf 97864320385074) (lf 25841409253391)) (node (lf 59929625468997) (lf 119853210615848) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679251) (lf 74774576095240) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 963877532842246168) (lf 6789149498030877360148) (lf 10268876933)) (node (lf 99517816152213) (lf 1080943082923098128) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003847) (lf 119853210615852) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 122606553301028) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069845) (lf 117658683621420) (lf 6789149506826970382372) (lf 51129237069845)) (node (lf 67623924949035) (lf 9150503878454858579992) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 918834385984782390) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 1004413779926663224) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 120959097798748) (lf 1006706695)) (node (lf 30239724199943) (lf 112163273048140) (lf 891803992932794406) (lf 30239724199943)) (node (lf 5839052807) (lf 98959536521256) (lf 5839052807) (lf 5839052807)) (node (lf 7315742763) (lf 9298239996915272777818) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 3375485) (lf 7231952413996934955016) (lf 11745239183)) (node (lf 16107552912) (lf 79169132527632) (lf 945857084065988664) (lf 16107552912)) (node (lf 1071978770998018190) (lf 819754091852234796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187077582389300) (lf 1004410478975811604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 89620667170844) (lf 6936777493816350752788) (lf 12282159251)) (node (lf 101717107957911) (lf 83567179005976) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1135002771931004974) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 1004423674323501094) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832345237) (lf 918829992434565166) (lf 7231925407792333471780) (lf 14832345237)) (node (lf 9224227824150619963546) (lf 85764860084252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 927843783054721082) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 1004410481660166204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677795335) (lf 3359067) (lf 6789068426640514777096) (lf 1677795335)) (node (lf 22542605918217) (lf 981902379597906006) (lf 7305757423382114566186) (lf 22542605918217)) (node (lf 565257) (lf 927840484519739432) (lf 565257) (lf 565257)) (node (lf 110016824881924623630630988) (lf 860268901815189512) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 89619861667856) (lf 7305793433487435923464) (lf 1204243)) (node (lf 8929061901273753084066) (lf 9297969740255699828752) (lf 1044938474891575356) (lf 8929061901273753084066)) (node (lf 6510190609) (lf 1080963973643681836) (lf 6510190609) (lf 6510190609)) (node (lf 16577880279) (lf 122605479559188) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 95668450738216) (lf 7305757411287486660628) (lf 101715094462601)) (node (lf 66524279136309) (lf 1080947480969183256) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1135006070465888308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 1004413778987139114) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 981891933230809140) (lf 8117414159328276348964) (lf 1564833)) (node (lf 35738221912093) (lf 963856087935975452) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 112156629106752) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 945863686705791044) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1044957722384859206) (lf 1597573)) (node (lf 10805813401) (lf 918836589504331834) (lf 1044925281288912932) (lf 10805813401)) (node (lf 516155) (lf 7527109337371195686940) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 963882476886474828) (lf 16040927463) (lf 16040927463))) (node (node (lf 1400971) (lf 3309923) (lf 738665113464373256) (lf 1400971)) (node (lf 1053944579064422562) (lf 1135043458626453624) (lf 828760195756130354) (lf 1053944579064422562)) (node (lf 8634058123378647646346) (lf 136347495432232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 1004413776705437704) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331474) (lf 878297595049787416) (lf 1044909888126124040) (lf 10182836931263069331474)) (node (lf 64325255864341) (lf 9150503874056812068880) (lf 1044943972986585158) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 981896874993221676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712016057) (lf 945846088077295652) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107389979) (lf 95668450738220) (lf 909808495837659156) (lf 6107389979)) (node (lf 136901614297241) (lf 9150422813661565763608) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 9298239976024551850036) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 990896933328093234) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1044950575089516626) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 10939531328) (lf 7453313359374526644262) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8043708243428550230044) (lf 1614019) (lf 1614019)) (node (lf 8121032745) (lf 1117005965339394126) (lf 8121032745) (lf 8121032745))) (node (node (lf 112159850840196) (lf 3277173) (lf 7748398197666958622728) (lf 112159850840196)) (node (lf 11142328850567594852366) (lf 79167790317584) (lf 8560136028093227171896) (lf 11142328850567594852366)) (node (lf 120960038027460) (lf 136347495694376) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 860278798225293332) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147990677) (lf 1116999920173121560) (lf 747678909788897300) (lf 12147990677)) (node (lf 103915996881045) (lf 702645107438092312) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 131948912312364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 860288695038050342) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 13087014956) (lf 8560036937906308562980) (lf 10478164982626875818004)) (node (lf 103916399648923) (lf 9150512885654113337368) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 9150512902146787754038) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 990893079467360312) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3260753) (lf 127550597431391) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1135019264605519907) (lf 1044926380263669798) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 112155286667304) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250187) (lf 1135043453861691488) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3506557) (lf 8117396129536604045320) (lf 11745222791)) (node (lf 63225878470707) (lf 1080943082922672144) (lf 101162855268408) (lf 63225878470707)) (node (lf 7583948877) (lf 927840484519739436) (lf 7583948877) (lf 7583948877)) (node (lf 13724936103172250566708) (lf 945837291984273428) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 8560090972305744085012) (lf 14429905047)) (node (lf 135802102669463) (lf 83569326489624) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 963865984212058158) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606779068) (lf 122606687453222) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270359) (lf 107214061436974) (lf 6936804524210208047140) (lf 270359)) (node (lf 35738222026797) (lf 927827290380107804) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 1135009369000771642) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 1004418178241675324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751668233) (lf 3539291) (lf 8117233999950018412552) (lf 2751668233)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 7305793452179133595690) (lf 57727112241161)) (node (lf 1663051) (lf 1135006070465789992) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 738665112055087112) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3422740499) (lf 837759150552727568) (lf 882780301003620360) (lf 3422740499)) (node (lf 1482805) (lf 7600878292670588829712) (lf 7748524331441874059332) (lf 1482805)) (node (lf 925713) (lf 918836583665713196) (lf 925713) (lf 925713)) (node (lf 16577650871) (lf 1004396186398179364) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349909) (lf 107214597963816) (lf 8560136008302017871892) (lf 101715631349909)) (node (lf 31339772715033) (lf 810731500105793560) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 9150503893848021368884) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 1044940128319766570) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 878304194132918326) (lf 7305793448880598712356) (lf 1564827)) (node (lf 68723570810925) (lf 1116978477548273692) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693605) (lf 113256140750912) (lf 7315693605) (lf 7315693605)) (node (lf 3424553) (lf 1004423676336767044) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 107759388057668) (lf 155653)) (node (lf 1826959) (lf 927848737836482614) (lf 7748524313849688014884) (lf 1826959)) (node (lf 139100906021045) (lf 8043591149838238384156) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241445) (lf 131948912312384) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 3318163) (lf 6272631650169745866760) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 1135026963804553306) (lf 882798992701292586) (lf 10920940896786378440712)) (node (lf 99740291179273090748661770) (lf 963870381587218472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 1004400582565707784) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 981891930814890000) (lf 891787500795248648) (lf 14161191059)) (node (lf 33538661834789) (lf 837748701971038224) (lf 8560199085085080240196) (lf 33538661834789)) (node (lf 12470512453668972421186) (lf 1135009369000722476) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 860290893927120932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349897) (lf 113260637044776) (lf 7748515297854340235284) (lf 101715631349897)) (node (lf 66524816023605) (lf 819738699360550936) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057741) (lf 8855364995867386429492) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023647) (lf 860288695843356722) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1004418179181199434) (lf 1204363)) (node (lf 319523) (lf 1080966176089964602) (lf 7231889380094826070054) (lf 319523)) (node (lf 1564847) (lf 9297996768450533867548) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 9298140910026889052236) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3260781) (lf 7748380183268449107976) (lf 13624369291)) (node (lf 59926403964965) (lf 684626312492679184) (lf 8560172053591711318066) (lf 59926403964965)) (node (lf 7315497035) (lf 1117004865827602472) (lf 7315497035) (lf 7315497035)) (node (lf 13577380161132323242088) (lf 1004423672310235144) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268876947) (lf 878304192119652376) (lf 6936714443421567451156) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 8855364976076177129488) (lf 115456506429522) (lf 93091568025198314593337364)) (node (lf 14161584277) (lf 963883575726948396) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 1044940127917113380) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 102265520603180) (lf 990873289130475540) (lf 12550627475)) (node (lf 1116994424628740248) (lf 1080947480969347096) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1135028616763637916) (lf 918834384642506806) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050865) (lf 105015306780722) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 122609640243282) (lf 13221568645)) (node (lf 125355399856260) (lf 138549404860480) (lf 8117414160427787976742) (lf 125355399856260)) (node (lf 11953940561512599404548) (lf 8855419025868775440412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 981902372954128470) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154255887) (lf 3408249) (lf 6789203534629336137736) (lf 3154255887)) (node (lf 11745419407) (lf 927820693310341136) (lf 8117450199120411656248) (lf 11745419407)) (node (lf 61028197556295) (lf 819750793317302316) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 1004400583371014164) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 7305676346494193844244) (lf 3691192343)) (node (lf 846777897163456660) (lf 702645111196188696) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16577650839) (lf 1135043453861691436) (lf 16577650839) (lf 16577650839)) (node (lf 68727329235005) (lf 882796792805621798) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361557) (lf 138549404860460) (lf 7231889378995314442276) (lf 10537361557)) (node (lf 102816351084699) (lf 9298140881439586730008) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 9298140897932261146678) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 105015709368376) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 12818743404) (lf 11208351879)) (node (lf 127005875298439) (lf 113260637192270) (lf 7231952432688632627242) (lf 127005875298439)) (node (lf 581701) (lf 131948911886376) (lf 581701) (lf 581701)) (node (lf 68726792478797) (lf 105015709261880) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 3506559) (lf 7305757404690416893960) (lf 9731956873)) (node (lf 100617462112403) (lf 783705506442493968) (lf 891816087560699964) (lf 100617462112403)) (node (lf 7584096335) (lf 1135006070465789996) (lf 7584096335) (lf 7584096335)) (node (lf 8121147447) (lf 1044916484390510612) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 1080953531236483100) (lf 7453313349478921994260) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 819738698689380376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 837768491032854580) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 1004403883382341674) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 878301994975412276) (lf 8117396144929766834212) (lf 188431)) (node (lf 68723570860085) (lf 1134992876326158364) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 963872581281824826) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 122608163848252) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 122608700784708) (lf 548875)) (node (lf 4362346525) (lf 100066497658934) (lf 891802893958037540) (lf 4362346525)) (node (lf 138551150198964) (lf 819740898383806492) (lf 138551150198964) (lf 138551150198964)) (node (lf 7449944167) (lf 1135039055815114816) (lf 7449944167) (lf 7449944167))) (node (node (lf 83572548509828) (lf 3473761) (lf 7231862342004387381256) (lf 83572548509828)) (node (lf 58827831894059) (lf 131954482479200) (lf 8117459198623085019178) (lf 58827831894059)) (node (lf 113813212455051) (lf 1135007169977434152) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 860290892048072712) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 8117513223126915891208) (lf 14161240211)) (node (lf 64324987412517) (lf 1116971880478670864) (lf 1044942872938086468) (lf 64324987412517)) (node (lf 102158438020456222074355730) (lf 119852807749676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710125199416) (lf 1004410480049553444) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6789122479188201341064) (lf 119859854393384) (lf 882786898610257940) (lf 6789122479188201341064)) (node (lf 35737953443865) (lf 819738701508034584) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492374438441861196) (lf 981883681256456244) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445859000902036996286) (lf 882810542271004722) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597587) (lf 3178813) (lf 111057922941002) (lf 1597587)) (node (lf 1368227) (lf 112161125400640) (lf 765703203903062054) (lf 1368227)) (node (lf 11806492703664705601568) (lf 1116978477548437532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 9150666036628746534988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758603403) (lf 3375473) (lf 747672312719130632) (lf 13758603403)) (node (lf 1351139265865949226) (lf 702640709660016656) (lf 909824989048946738) (lf 1351139265865949226)) (node (lf 6241755205) (lf 1080977167783411752) (lf 6241755205) (lf 6241755205)) (node (lf 1990771) (lf 74774039224328) (lf 1990771) (lf 1990771))) (node (node (lf 99516339658901) (lf 918841536568459288) (lf 738671709997269012) (lf 99516339658901)) (node (lf 101716973740181) (lf 9298122862643030704144) (lf 127551134335080) (lf 101716973740181)) (node (lf 14832672917) (lf 1135020364117164076) (lf 14832672917) (lf 14832672917)) (node (lf 16980598971) (lf 122606553235492) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 112161125400620) (lf 81371645968404) (lf 14698373275)) (node (lf 33539064487979) (lf 8043699234030272217112) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 1080963973643763766) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 882810542673657912) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 1044957723861254236) (lf 11074183301)) (node (lf 30239724216359) (lf 927853686511222860) (lf 8560172046994641551398) (lf 30239724216359)) (node (lf 1630279) (lf 9298239962830412316700) (lf 1630279) (lf 1630279)) (node (lf 136355549880548) (lf 1080983764853325914) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5301985295) (lf 3539321) (lf 801715507710803976) (lf 5301985295)) (node (lf 16174669969) (lf 1134986279256391696) (lf 8560181064089500958776) (lf 16174669969)) (node (lf 1071978770998051014) (lf 95663954444332) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867109) (lf 1004406080929234964) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 8560054943508725055508) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 83565836828696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711868569) (lf 819750796135940142) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672121417788) (lf 909832139229970470) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684894365) (lf 837765199141748782) (lf 8560054952304818077732) (lf 12684894365)) (node (lf 7010609527555859234970) (lf 9150666008041444212760) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 9150666024534118629430) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 122607895478328) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 6124985639985762959368) (lf 13356032135)) (node (lf 1035927981061849222) (lf 1117005970372755534) (lf 828755797172748330) (lf 1035927981061849222)) (node (lf 581641) (lf 837768490630152232) (lf 581641) (lf 581641)) (node (lf 62129722466349) (lf 127558314950719) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187977) (lf 878285499884830736) (lf 8560136001704948105224) (lf 1187977)) (node (lf 102816619585683) (lf 810727104206766096) (lf 945859283089244220) (lf 102816619585683)) (node (lf 925773) (lf 927841584031383596) (lf 925773) (lf 925773)) (node (lf 16712130791) (lf 122605479493652) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1135014318951071772) (lf 828743702544842772) (lf 84122774184073)) (node (lf 35737953558581) (lf 927825091356885016) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 918833285130879028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 882798991828877354) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 107214463828020) (lf 7231970443788607258660) (lf 1319067)) (node (lf 35738221977645) (lf 85766202294300) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 9298239979323086733370) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1004411581708681284) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 990900776048754758) (lf 1138821)) (node (lf 4362346513) (lf 1135007172595253302) (lf 8560280132286187012132) (lf 4362346513)) (node (lf 138551150149788) (lf 9150404801462079504412) (lf 138551150149788) (lf 138551150149788)) (node (lf 7449927719) (lf 8855365009061525962828) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033517067) (lf 3162467) (lf 8117306057544056471560) (lf 5033517067)) (node (lf 102816082649227) (lf 1117024662070427760) (lf 990885383758381098) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 119852807749672) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 1004410478170505224) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 107212584583192) (lf 990866692060708872) (lf 15944596496403)) (node (lf 64325524332597) (lf 8043699229632225706000) (lf 945864780647383110) (lf 64325524332597)) (node (lf 14698569875) (lf 138546787123244) (lf 14698569875) (lf 14698569875)) (node (lf 17249018089) (lf 909832139095752740) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 131954482479144) (lf 891794097865015316) (lf 6107144219)) (node (lf 94300641405253634983526424) (lf 837753097870065688) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353243) (lf 1116991671688233012) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 1004413779524010034) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 122609103437898) (lf 2483101701)) (node (lf 29140078370853) (lf 117660831105088) (lf 6936804525309719674918) (lf 29140078370853)) (node (lf 581699) (lf 918820092333621276) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 981897974907617358) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758603397) (lf 3178869) (lf 7231889363602151653384) (lf 13758603397)) (node (lf 61026049810471) (lf 8043483056850111528976) (lf 7231970454783723536440) (lf 61026049810471)) (node (lf 13758980293) (lf 1080983764853276712) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 122604674252808) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147957909) (lf 89620398997528) (lf 6936723450620822208532) (lf 12147957909)) (node (lf 103916265447589) (lf 1116971880478933008) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996332616565440534) (lf 1080983764853276716) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250171) (lf 860280998456541222) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521685) (lf 117660831105068) (lf 6936723459416915230756) (lf 51129505521685)) (node (lf 94905178124558541550665754) (lf 9298077831044803428376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 8855355989767643299894) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 945860937456959544) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 120954064461916) (lf 2617319431)) (node (lf 56628540203047) (lf 1080976071694614604) (lf 891803993469665318) (lf 56628540203047)) (node (lf 127008023109831) (lf 100059182366760) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 9298276025712291807322) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3391869) (lf 7305739390291907379208) (lf 13892722831)) (node (lf 16107552912) (lf 918813493921415184) (lf 990893080339775544) (lf 16107552912)) (node (lf 8781650092016033906830) (lf 837768490630152236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 1004411578487455764) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429642899) (lf 107212853215260) (lf 7231925398996240449556) (lf 14429642899)) (node (lf 135802102669491) (lf 918817891967893528) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 918829987938271278) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946140) (lf 1044940128051331110) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14832607389) (lf 927837191689322542) (lf 7305712384087305895972) (lf 14832607389)) (node (lf 9224227823600260169882) (lf 819740897712603164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 102261024358458) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 1004411581171810364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 6936642379230459625480) (lf 22541666230281)) (node (lf 57727112241189) (lf 117658683703382) (lf 8117414162626811232298) (lf 57727112241189)) (node (lf 7046995977) (lf 963869282075574312) (lf 7046995977) (lf 7046995977)) (node (lf 110016824881924623630630956) (lf 666607518017028104) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1812111379) (lf 107212047712272) (lf 7453367386077380771848) (lf 1812111379)) (node (lf 8929043885775664726162) (lf 6863008529720864587792) (lf 1044938475428446268) (lf 8929043885775664726162)) (node (lf 7583932433) (lf 1116992771199516716) (lf 7583932433) (lf 7583932433)) (node (lf 16577880247) (lf 860278799299035172) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 98966985670696) (lf 7453331363877431509012) (lf 10268893321)) (node (lf 35737953558569) (lf 1116976278525018136) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 8043699249423435006004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 945860936517435434) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 98966986031156) (lf 8560136017098110894116) (lf 1826977)) (node (lf 68723839311917) (lf 981870486713892892) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 1080976068271767616) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 945863680263340100) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 108858899685446) (lf 1138823)) (node (lf 10805813393) (lf 927843788759089210) (lf 90167738990628) (lf 10805813393)) (node (lf 516151) (lf 7600896313666168111132) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 8855401037858544992332) (lf 16577798375) (lf 16577798375))) (node (node (lf 1663115) (lf 3342691) (lf 6272640657369000624136) (lf 1663115)) (node (lf 1053937981793255562) (lf 684626310882066448) (lf 8117414167024857743410) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 138546787123240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 945860934235734024) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 878300893584719896) (lf 74774576201736) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 9298077826646756917264) (lf 108859436662854) (lf 33538661720085)) (node (lf 1810643) (lf 112156629106732) (lf 1810643) (lf 1810643)) (node (lf 1153058410315186360) (lf 1004418176631062564) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361555) (lf 98966985670700) (lf 909808496374530068) (lf 10537361555)) (node (lf 136901614280857) (lf 918817891968090136) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980353229) (lf 9298276004821570879540) (lf 16980353229) (lf 16980353229)) (node (lf 8657969249) (lf 1004423675128807474) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1044950569250971730) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 13087014976) (lf 8117396146029278461990) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 927827291588378652) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 1135020364117311566) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112160656195722) (lf 3309941) (lf 8117333079141820743688) (lf 112160656195722)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 846777892263657528) (lf 11142328850567594819598)) (node (lf 1695823) (lf 138546787385384) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1004393986301149204) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 1135014318682636312) (lf 6567806583544469602324) (lf 12147925125)) (node (lf 846777897163571364) (lf 702645107706527768) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134471) (lf 136347495694380) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 1004403883113906214) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 131952334995500) (lf 747687705345048612) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 9298086838244058185752) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 8043744286519220420662) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 1004423675531460664) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 127558314983528) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1135019267223158860) (lf 91267250618406) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 113254932512808) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250155) (lf 105012488036360) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3539325) (lf 8560117987306438590472) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 1116971880478507024) (lf 7305793462074738245692) (lf 92487031301390908245950482)) (node (lf 5302231057) (lf 981883680853491756) (lf 5302231057) (lf 5302231057)) (node (lf 2023543) (lf 1004418175557320724) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 981874339434151964) (lf 801722105317441556) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 1080947480969150488) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1116988373153349678) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104999932092) (lf 105014501474342) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 270351) (lf 1080959579020197934) (lf 7231952429390097743908) (lf 270351)) (node (lf 35738222026781) (lf 981870486713860124) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 918836585008037946) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1004423675799896124) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3195229) (lf 8559955857719852957704) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 119857706958938) (lf 7453367404769078444074) (lf 31338833158153)) (node (lf 50033081294923) (lf 837769590141796392) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623227781164) (lf 1004392885984198664) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5570453523) (lf 89619861864464) (lf 882780301540491272) (lf 5570453523)) (node (lf 33538930286643) (lf 7896026197850478526480) (lf 8117459212916736180292) (lf 33538930286643)) (node (lf 7584096273) (lf 927843783054671916) (lf 7584096273) (lf 7584096273)) (node (lf 9150697582724241866934) (lf 860285396368900132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805780629) (lf 102265520603176) (lf 846758101054357524) (lf 10805780629)) (node (lf 66524279136297) (lf 7527082313574408159256) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 9298077846437966217268) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 1044928579018416170) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 100066497396790) (lf 8560172045895129923620) (lf 1826971)) (node (lf 68723570810909) (lf 1134992876326191132) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 1080977167783411776) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 1044942878508122180) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 122608700719172) (lf 548869)) (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 8117459195324550135844) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 810733701276532764) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369543845) (lf 136347495694400) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174032212100) (lf 3375457) (lf 6567779555349635563528) (lf 79174032212100)) (node (lf 10920940896786378424328) (lf 1135026965952036954) (lf 882798993238163498) (lf 10920940896786378424328)) (node (lf 99740291233316286277107722) (lf 100062001020968) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 860288693024784392) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 89619862126608) (lf 7748542312855034740744) (lf 12013723795)) (node (lf 33538661834773) (lf 918813493921579024) (lf 909834884116725828) (lf 33538661834773)) (node (lf 12470404365078690807826) (lf 112155286831148) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515448) (lf 1004406082002976804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780617) (lf 113262784528424) (lf 8117450179329202356244) (lf 10805780617)) (node (lf 31339638497305) (lf 7527091320773662916632) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555702301) (lf 9150512901047276126260) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 1004403883919212594) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1004423676739420234) (lf 1335435)) (node (lf 352291) (lf 1116994973108994106) (lf 7305676356389798494246) (lf 352291)) (node (lf 11806208975238779568160) (lf 927827290380304412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 1080976068271931468) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3309933) (lf 8117315064743311228936) (lf 13624500363)) (node (lf 59927477723179) (lf 7526956208386795044880) (lf 882803390747803698) (lf 59927477723179)) (node (lf 51132458688581) (lf 1135019264605519912) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 1044909887320743944) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626131) (lf 89620398735384) (lf 7231862348601457147924) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 9150512881256066826256) (lf 1044956067077619804) (lf 93091568025198314593222676)) (node (lf 1810629) (lf 113256140750892) (lf 1810629) (lf 1810629)) (node (lf 16980599027) (lf 1044957720103157796) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 10939269164) (lf 990873289667346452) (lf 14698111123)) (node (lf 136351858475160) (lf 1116976278525181976) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 927841584031465526) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 122607492825138) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1220741) (lf 3342661) (lf 115456506323026) (lf 1220741)) (node (lf 1026919682161262724) (lf 138551552344128) (lf 8560136018197622521894) (lf 1026919682161262724)) (node (lf 15369609413) (lf 9298140883638609985564) (lf 15369609413) (lf 15369609413)) (node (lf 131957033582820) (lf 9298140915524447191126) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5301739535) (lf 3424633) (lf 6936777487219280986120) (lf 5301739535)) (node (lf 16040452263) (lf 79171279978512) (lf 8560172056890246201400) (lf 16040452263)) (node (lf 43435743043599) (lf 837765192095219756) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163082014898) (lf 860288693830090772) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5838675991) (lf 810737553593761820) (lf 7453250299084138692628) (lf 5838675991)) (node (lf 1499191) (lf 8855139800492854706200) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 6715425586424339398702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 1004410480183771174) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861595) (lf 138546787147820) (lf 7305676355290286866468) (lf 12684861595)) (node (lf 138001260109995) (lf 1080947480969609240) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 1080963973644025910) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 101162318291000) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 7785513055) (lf 13355835527)) (node (lf 819750800901554310) (lf 113262784675918) (lf 7305739408983605051434) (lf 819750800901554310)) (node (lf 7047012421) (lf 136347495268392) (lf 7047012421) (lf 7047012421)) (node (lf 68726792478765) (lf 107764958093380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187983) (lf 3539327) (lf 7453331357280361742344) (lf 1187983)) (node (lf 133602945179827) (lf 810727102059282448) (lf 8560199080687033729084) (lf 133602945179827)) (node (lf 6510206993) (lf 837769590141796396) (lf 6510206993) (lf 6510206993)) (node (lf 7986798647) (lf 1044957719029415956) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330428896601853558792) (lf 1080971123422527516) (lf 7748461254658811691028) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 837753097467297816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 837768493180338228) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 860290894329774122) (lf 1007735) (lf 1007735))) (node (node (lf 516119) (lf 837768497676632116) (lf 8560118002699601379364) (lf 516119)) (node (lf 33539064438813) (lf 810733698323677212) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 1080966172667281466) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 105015977869372) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3162419) (lf 909835982755938374) (lf 548883)) (node (lf 6509830173) (lf 107214598307894) (lf 8560199067492894195748) (lf 6509830173)) (node (lf 1135011022429913244) (lf 7600878299267658596380) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7986815079) (lf 1135043453861691456) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3490145) (lf 7305649318299359805448) (lf 1138699)) (node (lf 90068884532267570048622626) (lf 136352529055840) (lf 8560181056392919564330) (lf 90068884532267570048622626)) (node (lf 129207314784459) (lf 102261024309288) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 846751503112175624) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 1135014318145765392) (lf 945830695786921992) (lf 14161436819)) (node (lf 64324987412501) (lf 1134986279256588304) (lf 1044942873474957380) (lf 64324987412501)) (node (lf 14698602707) (lf 6442975276) (lf 14698602707) (lf 14698602707)) (node (lf 16712130793) (lf 891817740586237988) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 10939531304) (lf 7748524305053594992660) (lf 1269787)) (node (lf 66524816023593) (lf 8855256894083166552088) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788972978204) (lf 9150566944242804670516) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105473) (lf 882803389875388466) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 122609103372362) (lf 7158066364012550996100)) (node (lf 1400995) (lf 112163272884288) (lf 6936777503711955402790) (lf 1400995)) (node (lf 11806492703664705568800) (lf 1134992876326354972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 9298239989218691383372) (lf 1908841) (lf 1908841))) (node (node (lf 10537279621) (lf 3457393) (lf 6567806576947399835656) (lf 10537279621)) (node (lf 1351139265865949220) (lf 6641530507245635469328) (lf 8560235103986494619698) (lf 1351139265865949220)) (node (lf 7315497029) (lf 1117005965339246632) (lf 7315497029) (lf 7315497029)) (node (lf 7986913395) (lf 122604674187272) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537345173) (lf 927848735823216664) (lf 738671710534139924) (lf 10537345173)) (node (lf 103915996995749) (lf 981863890047156240) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960373522580) (lf 117654187327532) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846315739) (lf 105014367256612) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 113260637044780) (lf 6272640672762163413028) (lf 8043618171440365453450)) (node (lf 33539064422427) (lf 918817893310365720) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 1116992771199598646) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 1004410481391730744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 120953527591004) (lf 13221798021)) (node (lf 30239321546759) (lf 112156629106723) (lf 882796793678037030) (lf 30239321546759)) (node (lf 5839118407) (lf 9298275991627431346204) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 1117012562409160794) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3187075) (lf 801715508247674888) (lf 9731956875)) (node (lf 1425552) (lf 810727101253910544) (lf 909828287046959160) (lf 1425552)) (node (lf 999912930287337614) (lf 1116988373152940076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867061) (lf 882810540257738772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282175639) (lf 837759151358033948) (lf 765693308298412052) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 810731499300388888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2039961) (lf 9297978763947629002798) (lf 2039961) (lf 2039961)) (node (lf 114852675792886373586534460) (lf 945860936248999974) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832378013) (lf 95668450885678) (lf 6789203550022498926628) (lf 14832378013)) (node (lf 9224227824150620029098) (lf 9298239960631389061144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 9298276005921082507318) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 882810542942093372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 6272559592575707807752) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1135020366734786638) (lf 828755797709619242) (lf 8486322024707295297670)) (node (lf 7047012361) (lf 98960341893160) (lf 7047012361) (lf 7047012361)) (node (lf 68726792429645) (lf 127556167467103) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1319057) (lf 734172510832263184) (lf 846751503984590856) (lf 1319057)) (node (lf 133603213631667) (lf 8855247882485865283600) (lf 8560280145480326545468) (lf 133603213631667)) (node (lf 630801) (lf 981884780365135916) (lf 630801) (lf 630801)) (node (lf 16712130775) (lf 105013293514772) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 10939105320) (lf 828743703081713684) (lf 101715094462613)) (node (lf 31339772813353) (lf 981868287690637336) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 98962489475124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 1004410480452206634) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 927840490224205876) (lf 7453331372673524531236) (lf 1319063)) (node (lf 35738221977629) (lf 918820090991181852) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 927853678659469376) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 909834883244310596) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 1004423676470984774) (lf 1204357)) (node (lf 6509830161) (lf 102265520652346) (lf 990882085223497764) (lf 6509830161)) (node (lf 1564735) (lf 9297978754052024352796) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 9298086866831360507980) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171595) (lf 3228003) (lf 8560027915313891016712) (lf 1171595)) (node (lf 129205167055019) (lf 1135039058432458864) (lf 1044928579286925354) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 6442975272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 891787499385962504) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 89620398571544) (lf 990866692597579784) (lf 29139004497941)) (node (lf 31339638464533) (lf 918813495263854608) (lf 8560280150977884684358) (lf 31339638464533)) (node (lf 120410953375891) (lf 927853678659469356) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956185273) (lf 1004413778584485924) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959644171) (lf 136350381572136) (lf 8117477200926966628372) (lf 3959644171)) (node (lf 101717107974297) (lf 837753100017549336) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853149) (lf 1135006070466150452) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 945860937054306354) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 990907373118521426) (lf 4630585349)) (node (lf 24741763391493) (lf 119857706909760) (lf 7231952430489609371686) (lf 24741763391493)) (node (lf 614467) (lf 8855355975473992138780) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 9298140911126400680014) (lf 8121098345) (lf 8121098345))) (node (node (lf 85771571773572) (lf 3195253) (lf 7305676339897124077576) (lf 85771571773572)) (node (lf 61026049777679) (lf 702640713149677584) (lf 7305757431078695960632) (lf 61026049777679)) (node (lf 14832738507) (lf 1135026961187029032) (lf 14832738507) (lf 14832738507)) (node (lf 7986896979) (lf 860277698713649172) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626117) (lf 107212585041944) (lf 7231871355800711905300) (lf 99516339626117)) (node (lf 103916265447573) (lf 1134986279256850448) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 1117012562409111596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 860285396503117862) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 119857706909740) (lf 7231871364596804927524) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 927825092565123096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8657838173) (lf 9150503894947532996662) (lf 8657838173) (lf 8657838173)) (node (lf 3211529) (lf 945857083193573432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 122610311397468) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 1117004868713644108) (lf 909818391442309158) (lf 88858040197222780681601030)) (node (lf 118211393151111) (lf 102258474057768) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 1117024657037197408) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3416479) (lf 7453313342881852227592) (lf 11745222795)) (node (lf 1966224) (lf 927820693310373904) (lf 990893080876646456) (lf 1966224)) (node (lf 647245) (lf 98960341893164) (lf 647245) (lf 647245)) (node (lf 13724918087124272316468) (lf 1004413777510744084) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 7305712375291212873748) (lf 12282159239)) (node (lf 101717107859607) (lf 927825091356852248) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 8855355985369596788782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946108) (lf 1044957720237375526) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 8117414157133615939732) (lf 981880387217866798) (lf 8560090981101837107236) (lf 8117414157133615939732)) (node (lf 1548349) (lf 85766202261532) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1080966172667019322) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 1004413780195098684) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677860873) (lf 3440987) (lf 7231790284410349322248) (lf 1677860873)) (node (lf 31338833174537) (lf 117660831187030) (lf 8560136020396645777450) (lf 31338833174537)) (node (lf 860169) (lf 98962489376808) (lf 860169) (lf 860169)) (node (lf 110016382146554406048989228) (lf 1004384089891045384) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422724115) (lf 89619861700624) (lf 8117450172732132589576) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 819734301314039824) (lf 103361878523964) (lf 8929061900174174208146)) (node (lf 925793) (lf 1135007169977434156) (lf 925793) (lf 925793)) (node (lf 16577781975) (lf 1004393987374891044) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 107214463729704) (lf 7748479269057321205780) (lf 12416393367)) (node (lf 35737953558553) (lf 1134990677302935576) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 918833286473154612) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 1004418177033715754) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 107214464090164) (lf 846766897147379748) (lf 1269911)) (node (lf 68723839311901) (lf 85768349777948) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1117004865827602496) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 1004418178778546244) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 122608834936902) (lf 1204359)) (node (lf 10805780625) (lf 981886984287633466) (lf 6567806593440074252326) (lf 10805780625)) (node (lf 516143) (lf 837755299040804892) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 9298122895628379537484) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3211625) (lf 6789149491433807593480) (lf 11476787339)) (node (lf 1053944578863022218) (lf 684626311150501904) (lf 8560136024794692288562) (lf 1053944578863022218)) (node (lf 1679437) (lf 927853678659469352) (lf 1679437) (lf 1679437)) (node (lf 7584211053) (lf 945830694914506760) (lf 7584211053) (lf 7584211053))) (node (node (lf 10182836931262867980292) (lf 819744752580083736) (lf 6125057704176870785044) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 7896134284241535614992) (lf 8560280153176907939914) (lf 64325524299813)) (node (lf 1728709) (lf 1080976068271767596) (lf 1728709) (lf 1728709)) (node (lf 2056315) (lf 990896932388569124) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 107214463729708) (lf 8560235087493820203028) (lf 10537361547)) (node (lf 101717040857240) (lf 927825091357048856) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832738461) (lf 837769590544482358) (lf 14832738461) (lf 14832738461)) (node (lf 8657969217) (lf 1044957721042681906) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122437) (lf 3178821) (lf 1044957723190165586) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 131952334995520) (lf 8560118003799113007142) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 8855364982673246896156) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 9150666037728258162766) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112160656146564) (lf 3342709) (lf 8560054936911655288840) (lf 112160656146564)) (node (lf 11745452199) (lf 819734300642836496) (lf 846777892800528440) (lf 11745452199)) (node (lf 5302214727) (lf 1117024657037197352) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 860280997248581652) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 89620666974236) (lf 6789167512429386874900) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 6715317487938654404632) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16577650899) (lf 138546787385388) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558125) (lf 860290894061338662) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164998020239958042) (lf 136350381572140) (lf 747687705881919524) (lf 10478164998020239958042)) (node (lf 103916399583387) (lf 9298122867041077215256) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 963870382258569270) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 1044940129259290680) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 127556167565416) (lf 10134560903)) (node (lf 100617059360903) (lf 1135019269370642508) (lf 8560090984400371990570) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 117653515894824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 105014367084580) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3359103) (lf 828737105475076104) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 6715398548333900709904) (lf 8560172059089269456956) (lf 92487031319405306755432466)) (node (lf 794703) (lf 98962489376812) (lf 794703) (lf 794703)) (node (lf 8121147507) (lf 990873288258060308) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 981891931620196380) (lf 6936804515414115024916) (lf 1253401)) (node (lf 135801968418967) (lf 1116976278524985368) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 6863008549512073887796) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468700348) (lf 122606687518758) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 778273) (lf 1135002774548742190) (lf 7305739405685070168100) (lf 778273)) (node (lf 68723839311931) (lf 85768349745180) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 8855355991966666555450) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1044940129527726140) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432583) (lf 3244381) (lf 666607518889443336) (lf 84122371432583)) (node (lf 57728185999397) (lf 119859854442586) (lf 7748515309948968140842) (lf 57728185999397)) (node (lf 58829979623499) (lf 100059853537320) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 860278797419986952) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 107212047908880) (lf 8117459179931387346952) (lf 10134659219)) (node (lf 31339638579237) (lf 819734303461523472) (lf 8560181070686570725444) (lf 31339638579237)) (node (lf 12396716473472877428752) (lf 102261024309292) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2039929) (lf 1004400584444756004) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 10939269160) (lf 846758101591228436) (lf 101715094446217)) (node (lf 66524279136281) (lf 8043591147639215128600) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 7896134304032744914996) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 1044957720505810986) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 107214598045750) (lf 882795694166409252) (lf 1237135)) (node (lf 68723570745373) (lf 6715425576528734748700) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 1117005965339246656) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 1044942872669577284) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p36522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c1b0436588460d9217cc23105f10bce11882f285ef08c417b42a1845e0a82231c43d08c5117e21e845e88b710f422d445d887a117224cc43f0931126e21f849aa8e71a3c9a145758b6215d22b8c5b10ae115be2d8856e8ae716c42b9533b887e4ceaa35c43d28d550861179420848f08ac123539b88464e6a33cc22d0cf151c60b2888b0f9b23243e647e18fc207aa3fdc8c90ff5207e40f886f912221ba40ec8c9103951be160809f053951b63e288bca70306ac9c0546b80da18ac231546981b6035c01754678036175412254658bba008c13554638b521e842dd53e589e24f92a30c38d06ea2cfaa2fc22b0c424d6c009826c8fbb20f43ee5433843250caa2ec21f0319516e39683ce852f0a5c1e754598c421922345c68d0d1617aaa2bc423029e0d82a2ac19d005d514e44588c79192231aa28d45128a62d4c1bc8b50a8a70e441bf8c7ea8a30e4c1be838f1709513e3108644a89b01840208082a8970afc14d540d8c0e5032a20c7730ef61d526d7cdaf2881308e6818c2d18460f6c5fd54498f4a4f34a1b85eaa86716a43d085bb27b610b2681d4331a260f746815447808e4dfa1e8c42107a151160f681f70319200641788009b5f36bc1c68377191536be64d837b1b5d510e0fa8203031951065c88b5f06ea2e9aa1fc01b0046020aa1ec01f010550ee3ba875aa873018413654378c5218943c642dd84520b72a1ac21b031950ce1f383f31bb150c639683d0a85f194c11382a727654f363d293cc8f7322143dc542d930e24bc1c68a32a85701040c08088a8530d9c0a781570111509e21e861f08bd5096116862104d10f4e21083d2a847108439683d2a843197c053829ea83f1a6434a85eaa83b388c717857b1c4d506e1138095052509261158248888b17e42224845910a2112123c607009e091aa0cc0f900720c8c9ca938d02391f1644287c4a82f1aa4353878c8483012412048658bfe088c432885f1156233c3f788b5047a50561c986d6849301241245413908e1f1e41787c6a8231df43b8940f8c0a1aaaa06c04f0489502e2ec85db0e7150262e885d30e714d163159344a80f1e5c21553c38bee00d49e154058bee1d0c33d5403a6ca1fa2a00c60523fd4ffe40787bca7fb03043d1878ca7f710f42da85b308c54fe638887170f19028616580a101be12629fbc09505214fd635a80f70db24dbc16f480f919e203a9f9d3f30cd619b471553f39a3a19a469f53f184560ce40268246a7df4fbc13e8277236d4fbe91b827323b9480690085ff0bf64c42900d1ff0bee48029f6c10f0a350d3620e834ca7a710649e953eb86a24d129f4c09d092d4f9e2d9934b005e067410353e589fa139458853e39062202647088088fab2224393c8d70fa9030639487270bd502f605e8015018109ae116826aa7c3027424c5345845a4d129efc1950ab113462da80df09a14f7604e849aa7b720e4447c891111d4f6630293d7809209129eac41d06ea4f4e10c842ea7a3011c9b8802ea79f108439a93cd8d161e329e5c5b108421cdc3c653b38b9a4ecc33d53c9861e03dc08f53c7871a0dec6d253c58bea08f23dbc8d10f6d4f0e11193c1863e0aa411f53bf8e5a1e329dec7a50ea94eee45187eca7731cac3aa53b790d623843e453b5850208ea9d9c8a1119e22529d8c7410db14ebe01f80ed01754eb60d8811ea75710cc22253a98e8616fa9d3c0b7038a072c10353a5877e081a9d1c8411147230445153a1839a03ac05b539f863e4e763a186d88f671ecc45d86d8a7371bec0ad83649097175c2e9832f07720bda0bcc84b119e20fa0b6c17902da081a9ccc5fd007611129cbc0f9023d4e562ff8323047d4e4e10781eb0b761f7c4708886a72310e435980f90a154e3e08f938d8fde1f0e45587c2a717012c2255389828e1b8c9c3c1690e164e163e7889111954e0e20e81450dca0d3c385881b11c2230a9c0c72b0ae1090e3028242a6ff026c05b408d845608bc842408b811a004c045537d8e1e4dde38a878c8cfb10fc9bb46798c420d5c034826c8b7f19f42df8678a6f74dc4103816f027d4de632884ab0cf54dde32f80a709314dd604d82bf05394dce09f802526e203bc05b5371820203fc103536f901e233c45a44d18d3613428e5c5b50d3613523afc2a723951d763ae87710ebd4db6035802ea6d7053c1cb818ca6d316d42685357857e0b4a3fed3570ff94d9e467884aa393194c32891c8a6cb233c3fe536382a2081a93ec6530ca249f29b0c7b310c9227e30382448f5b1eb444f48138f66204a9afc22b067209029aec84f1182218a9adc60504894d664259357919e22829aac6050c0e4c329a9c60324014d461158240848b08ac12247f5919e1fd23d7c8a30f5e22e436c534f90221ffe46087fea69b08ac124534b82aa0564017534982ae054c0175347829a052c017534580da09b29a1c5b109121342216c41908594d06196810305e94cfe99f838506da0e04645533fa67e36bc1b78c9aa67f0dcc1c48c7ea677067c0d1849aa53317c438286d08477088c11d42ffa6724a6499d91f905fe4a8a99cd339062a0bf418891d8a67b1de43b881a107a14cee181831923a14a6694c9339a6720c2418f91cea67347ac182929aa533476c94c830d257d4cde27b84e11c254cd627584ef09ae2c8a999c383070a24ea998c06500d2081a997c2190855) (ReplayFast.packedGroup 6 0x15ca578cc091b2a2bc405994d29af715eca314d7180c650aa6b4c041283200ba671d419010530266ca8d711812338c6bd85872909338ea8d8d9d29f230246b8820d2906338c1f9949b10721f6c6c38d990f4a1d6ca7b872d29fa35a26c3cd7118122bc467183f32a3636743d094f9041a13946c380d5291a54542be8d8f09124da43ba94f6aa471624a1954f9a9f23652a90c3f32a2953e62bb8d7118125216a7c9484aa3f1f3441a842eaa3b197c9b44af195e213e46ca551b981235c4a8cc20d297220e4447858928c5545ea1084ba90eb21d44445515885a544e0df87db10711afe35f86fcaa2302bc9f3550f833a067c017550d840e0d7416554238342508aa85c19d0252075aa84c7730ef61d6aa83c72d0eb55416379878caa071afc3c655018d120aeaa7fc04d269953f60c983dd037d52e61fb94b8a9f71e0c16554f987e6338aa7bd4830aee15f43ad872b1b1d53d60c98723076d4d8e2d99362a9e71e5ca78c42d0e9a53be45d8832a9db0a2c1db54eb913621b429c548d832a064c6c78d690e565232a74c7f3108d539e0ff818ca9cb10aca458168a9c74d241b354e18e6e15d2a6fc6e9029214e2a6ec727037d536e0a78364a9b3174c17a54d5808e02e2a46c489035a15ca46ec7dd11b9520e6ca94d5291a520aa6bc19b0e4a0edaa6acd9529a713ac6bd54d183361562a67c0b3082953360a78366a997122425d54c980c209aaa63c2a5222953160ec83b6a9871a4435554c18c4209aaa5fc18b011552f6a51842ca977051c0b454b98f2e10b2a5bc1a30ae552d63158460a96706542c194b18e421562a57d3bb0cf552b624484d0a95706b439b8572a7434e8446d54a9841a529e3cf842ca94b0a2c15d54a38f7620e2a50c2190f4210b4419949f90060aaaa4ec42d055e52264028836a9073654a449482a9371e84216549980864d32a4bc7d5037d52266048d952912161c2be8d7b1b1e13dc26f8d991b0e525606a9472a927064c0df5491813a02faa47c72b0ae522ce41d88b2a897010ca2547cb8e4e1f2aa46c0b32905522e3e78838a9130f5c6b894331b29521ea0c8086a90b50cc6b8548389f22bc215ec689057952063109438a8ff187c324547da6c2210aa3dc7210aad51e62dd874d11762222a3bc839111e518a400c8010fcd51d6026944b8c0a4d32a24d419285300fc041541980ba017c10354078cd60aba9fbc1eb11394fd634784d2a7bf007404153d5815a00ba9e6c68f0d554f260219350a78b1e549d8c5890b754e9e0a39374a743223c2dd539f90460ed29cac10f0d8a0bda9c9c22d28914dce0239372a707011c9d353758b524e4a997c423285136be11493f490cb0c6443240a1887e0282473c5f7276123962ff939e91c70dfc9c14297884a0a5a394c72927992386116944a91bf51446d748d78832501a46ac22328311116219844491a319549fb48cf8b564f7a464c0392729230611193c491631e849ea4891807e4e82442c03b279121e61179374885f106421742bb883e0aea147c227051d0a4e11382928523089c148434f883a0d3a12ec22504b90966112825884b7089412d4257844a095a15ec41f05790ae620f82b8890b10dc242423d844608f211cc223047108fe111823e85c308a417042df84520b7a41ec419265d10ae20c842a8853106421444278832109a284c4390a11141621c85048a1b10e428645078872141a2acc5ab0ab11f8e41e87e2907720f441d482b907a20aa3e8c83d0fa107ae44881ea8fb722443ed482f912221e23ddc8910f751f3e44887ce802320bc00847f3905e1fca40bc82f102d220e442888290bb221442e4867910a219a457c8b1115d2036458880c900b22c4402481991922062436c8c910d9212646488489177235c46a487591ae21d2412c8d71049200e46b88029133238444c47b591c21ed2439c8e110e521ae470886a90472384411481b91c2206a455c8ab117522064558880904322ac410487f918221fa42cc8c110b1213e460884e90af234442b4895919e22523d5c8cf0f55217e467885e8edf239c3b7489d91ca1dba44dc8e30edd226646f876e8b9b22642e64897912e173244ac8950b991f9e44e85cc8fcb226c2e641eb8fca07aa3f1c7e703d51f7e3f181ea8f6b1f7c0f540118f6a00423d8c7b100211eae3d58010a783088c2fb93c0876b106c1da43b788360eda2adc5ab0ab5155e2d585568a6f16b429b453b8b5a14ea29ac5ad0a6914e62d68538a66f13b499b4487886e121a241c4370905142e21c850a8b7716a42dd546f845e51ba9c0c5b12701518e10c9462a8b71084a2d543b8efa50eaa1cc22d287150c62109430a803180ca0053eb8c564faa120c22b04814f4e3d093d2a8371954a0d53e9887e4fa29f6c6c527d94f7621f93dca73310cc9cc42438456090a9f0c43f27c14e2e21d938aa6a718149a9535f809a4d7a165c425059513562da84d4853308bc14c429d845e0a7214dc22f0535112e21d844a8adb16c42b6449d887e127224bc43f092d125621f8494a68308c49a044cf8b6a133a266c5b50999134e2da84d286c7108c1b1436788460d9a1b4c42306d10f5621083d4879f10841e743cd88420f32136c22d04d909a6116826884df08b4137429f845e0a7a178c23105e10bd611882f48a37110428d4267845a099a230c43d08c1151e2d9854686c3)) (q (ReplayFast.packedGroup 6 0x3dc07c8efd2aee3c62ad7c7b902be01f2ad6c51d0ae5200632a8801283556ae0098244ab53109416755a78842108cad2c10305f1560eac18c6aab471c743828af0ab0b1084211842504ce007c17c85db04d13aee75d8508aaeb129433b4f858ca62252343ce7f0d0d3d76009844a9e9f1f1408f4f498dfe0e8c7c24f4381f21acc2844f3f8b5e03340f54aa395460de45524f3b81ee0c2caba4ebb90ce1fc273fc423084a5092343c6871d7639fc2958f429e6f17ec11f93bb26f13cd6042801d017139fe3438ebb08ca11cc7a48d711cfd3bd62ae93dc98eb018c2304703812a195424346879e9e3cd43f4880f0fde22ac63a82fb2b2e3bd401c87f10f8a047c08e95851eba1a1c1068c7505f61c0c36c86d707ee1e5c1c88f3f08563cec41a8329103a3cdcaa682dcab0b565cac28ef49e6b3cd4acb8ef5007231d417d9585047d3cd6acb8f351de956860ea8410ab3f1094acd4e638362398aac7c3eb19f155e621295789eb31fbc45586d28d0f565c77a86871e6b566479a82a51eb11a1eacb8ef52b0a3d74acb8ef518ea0bec3438039047e1fbc45587f10f8a3d3c21187032b1e33a2381c6b50e063cda7a7c0f901ee3d3cabb8f36ab1f31d417d86d72b2e3bd401c811d2b1e0dfc79d558fab2e3bd401c8c7505f6108c36b811d0dfe057c1d355778842108caabc10f0d8a0be27a6c0450895398e39d84109353180c9c547038842108c35686b305f2043c7a746879d763d647a68c752aee0cc479b8f5d0d6a565c77a85ff066e3cec1eb82fb1cc61e042108779082e108c21281d12b32104479a873b0eaa0a942bb8cc9135233e46748bed07660ec41a581c10fa61a1c36988bf0fe614ac11f803d1e851a1e2ff82230e060df444c82390d0e555aabbd5771e6e1084211810305f21ab4acb8ef518ea3d742ff832d1e7e0bec7ac87432b1e1ecc3f7558f9eb2565c77a8f5d0bfe3cfcacf8c7505f64f0c11c958f1cfd3d363298f4d1e6955de79f95772b3f565c77a82a91eb15676705837f1b5955de2108cf92b3255daacdc0ed059d566621084252af5565e3c58779084a56569ec9578ab270de41bb9590a82b505408e5591823a51b436b558f9e7e3cec7ae87810ef2108c7ac87570e8636c41bd818117515636210840a9e9b1084212864f0ca20a840538f4c903f207caaf558b88421032abac11d271a23025c1c039023a4e3411e4b818c3e11825bfcb8116fe15ec5c14d4791561b5a63acd471e6e55d463a557f847e1b5c7aac8ab0fdd351e7aa8ef5084231d418583051d763cfc669c1d1081531d6211842518ea351c2108d5f19a60a2c79a957b81360a62abbc3ad1e693d56ac48f37048e3d0cabf8c7508463d74abb8ebb1eaa00ecabd8d610d6a0b7440a880f0f8a22d408e86d702be0e441cf8f3aab131084211958785e60bc42e98017269955eeaba830f1e6d55de7ae842108465234026957b1e6e4d3418186051e7655dc1d0557f9eba17fc2fe957eab0b17ec7ac557f9dea091c7a1557d8d6a1b5aabcc6ab05a13d56210842301e603dc1788f3698eb108cac2839f06d655fc77a957d2af21c6c0c5854d1eaa39fc140846f18ea1ba40a4955f103e14e2ac2d5791e76560c2a7957cab07560c1ba837b16f5560e5a7837718dd55feabe84232afe56062a7839eaaff55e4abd8ebb2afa08043bc81f30f0e3cec38e8605269a010c73f818d02c62d3c1ba8b7aaafb55e42118af107423cec1bc837d18dd55ee7ae8423009a4d343028f552aee2bc41d087051e7555de3bc84230f0e55dc38e5579aaea3cdc2118f5d061e0c0c75d8f3b2aef060c1cf55758842108c17982f1291a174c00b8ebb269a3d741918ef4aae70fc446b557188361c8c44c556f903620c2ab6d4e9047514662ed845f0a312c7eab684f909be2c7aab6cb2b09c638c228cc5190a8d540e3619502aad71c8c3a65569a6c217329b6c20702124db2ab3c1ad0e6e15c2067c0cf01a200baab2c19f033a020403f802ea947528c217556383261c8c1da55618df20da2aafc6e902920d3aaaec3ff051653d2aadc589037d55660a386e30a6d555e3f987e6aaab13945b6554ba69200bc1728364a7a3026c11793d0a7e7552c9f98d3a9c7f13dc71f555389ee137c61f555189ee394aaa7c20f032a15f4a4bd4970b7555361bf81450dca0d3aaa5d3f31cb219c4713554997ea34e42be8bfc97eb15ec2c48bf4aa8f056c2a355458af62d2aaa1c21302d152ee10994ba821304340848206aa8316142c38579188d54fe5bb866916e554f63368bceaa7708441f88797070610aaa9cc4210342081aa9bc1a107a554d659c84e71c8538fe26f8e3eaa3b0a74349951caa671a6c06f84d29b3b05246ce54d787b60a2ca6b5531866653faa97c2fb291a0bfaa96c3b72a5a10b2a4dc21905160f6c392819b29360edca96c82510655226a4482aca7c74f8c15d5423880e508aa95c2192935534639294d0aa532c9c59a84e31c752c9e27c84df164d19360d094308c97192c2e7864caa4f0494099802eaa4b4d84285551b807e02daa7ec65d053d53e6390874ca9ef0d8437a82f6a9a7051c0f5548d82060bc2a42c441087e15baa41c1a103ad4f560a6814b016a4f526cec6e9069936562448d948f971f2c0dc4d99834e081a6cac7710eea363e2b981f926d1237646e81be9b0f011c05b4c0983f2) (q (ReplayFast.packedGroup 6 0x6c4205409188420bec19b8eb71e5e03dc01d86b517fe22f43e2811f036202442084bff8bfa00ec21086d90e7610440d881d5023e3c7c3e18843095a4eaa048cf2f0d6a17f401d80f705f60f5c2198e5f0d0e105c39d86d92b3222d445e88bf1df2203c3e2884505ba0b7c08f811d275605141d8820900b21ed43e984ad037d0166112809100b2004231ec4210846357c6b083dd17fd0a3614685f91e510bf62aa850a851b3bf431e8eb7051a108417d82fd19a63c12146ceb7051a340e07e85211e310a3675b8d031e5e1a1c1a486b50519340eada8d03114f0604045463d9dfa1a1c1a480f700760c04681863d023a1ef440782dd0d6a3cba31ec1631cf200fc453806308ca3c3a146c2dd102a21149d584af1e51095e12b828d0c7a3cba681c0ed08e639e2453c15f02c6021473c47adab323be231ec257051a3ca412b9577051a3c64359939d0c7a0bec78487ad2b4e3adc210842305f2005c0798025114e1b6439d88e511ce340a45bc1b1017d229e01d88bd0f8a211408f93990362127c05f47ad9e5217848298ef90ca61eb400295b11d6e0cc47828743054e229c42284af27551eb62f090531df2194cabb8f190d660bec45b8eb706623c143a182a70db2229c45c88671146142ca028553093e1eb245bc5e12aee3c6435982fb116e22f436c873b1aa522de35988b69aa710843a187411a073c14ad08f1e8c7b55dc210842305e25234079863d0842102c0ea852e916f211445b849f2731229e45384af0cf522de43388450a164e642a987ad89524f7478a463d9e5e3c647848eb71e0a1eb431e8f288f5b1e043bc8756851b1084211828d2b0d18f601d842106421d0c4728d6b1ae622f41ee8f4e851b340cacf939d2aee0bec197832b1f8a0a347d68ec71f6a354c7d4428d9f8a0cac19782fb1a06567c9ce95770d0e08941468ff31f9e566421c86b311ca3dac45a8653112a184c9ec8ffc851b0bec343822508660a3476c8ecb0d6656643a18ebf0db2194c45a889527b2184c771428d88661de43c0875705f6108c3c3803b0c7a1eb435980f92b324f6438e8f7b1fbe0a9c3a188e5116e22d46a2828d06f233da6a9c8e5117a21146a7c4af273122de21184251aa6564c6a747ada7b240ea31ec7790f021d5c17d8687044a1e1c317861304f21c1438e863d0d663f64acc87431eea0a9c6a2463d88661b5c45a88bd116e225442287ad2732198c31e4fc5884a40249ec905f08ea566c7584d03a0ca567c9ce957708421de43c390031dd2410401d80f90d6657047e2831b2b120cbc7f193d90e3a340c82c55c186565622acfc42108460ccca464d038e0a340c36b946d023d4e7612b939d0be217f47fe93d91e114e7612b90090be63cbc9ec905e84af095c30090318bf6400a12bc2572b513f2e00b802501753cd600e80ba9d3b00fc79a4e73a7564e8c33b4e659eaa4f021dac4af0fe221149d54257a062095c73986871cca09c40709031007a095c18b823d0fe21fbc3e287b911564e741da8687007a03841388317047a1fc43dc939d2b81367e00b8025017d0ed6abb8421084603b474e80f90d664e5c08e86d70db205841bf8391076a0fac6cf43b5aaee0b64210842306fe0e446cf81930a5e15dc0df87d310460ed4ab186b10db1399681882572b86567c01e95771ce63994ae58fcb08e63a727e5c323047a1fa442f80f92b8e1acc2d685089ccb39cc01e95772b9239947da95c71f95572601e95772b9239bc81d905f2b8f0c8cae3823cab93108c0c5871b074d39ce07684731ce5567e34382732b3e03b4739559f8d0e09ccae083232b3d57060768eb0ab3f1a1c139803d2aee514411f80ed1cba571c74e5451ab321a1c13980ed2b8140c612b95c32aee1a1c7338ff31d9e00e481895a92012567cae3823d04e65142ae3c6b301f210e43438225082e1fa43f887ef10be1f1445585090a164e5c08e86d70db21b8c0a387210b06065410487910e164e244658055105e07ac3d580930ab1567e07080390d0e09c411e87f10f724e74a28c0ed1d214e7602a816300f940c6191900891cb1acc9ce4257ab8655dc34384210846569ca4686ad0bc20bec196833111ca3fcc8048fad1f9e414c21c82711ed60a8c11c87e90fe21fbc3f687b91156228cacf8e91006a095c7e782a32012109416a869d2062400a12bc68700aa1fd4210842301c201f412b828d06ee0e4467383df0da50a3634382250842108c6748cf904aa0a3444a42578d0e109412b8377199140c63a186530ce923962118421291a0cb417d8425007a239445f87f3047a566cae348e588461084a468331065a569c2e985db28a240c437f95c90dfe108c4728fa90302237a472c6ad0dfe23942e985db0c924162ae4c64920bd414e2108425053540c6abb8423007a1084a4682fb2b4e178435686870f0207ecae48271047a1fc442293ab0dae127c294857120a64f742539030a8a3108c210948d05f6569c35694510dae572e2398eb0ab93108c210948d065a0becad386ad0dae3f2aae3c68704e209cc743545188461084a46832d2b4e174c2ed86ff0c923efc211813528a1571638286d6ab8711c423b959f1d2155e69dd86768d0f1e2c3bc86872af1570674182a51d5556fe7b582a5200556f637f83a6ab7703e408e55b98e823cdaadbc7471e6d56d601e80371cf156ce0e880beab63) (ReplayFast.packedGroup 6 0x12a40658ffd0a06570c754901b107e111401d81811dcd406e82e9525200217e4082902b0952194421b85b30b6a4d9c24284bf203651ac0318f5727f608943058894ab8754942399000ab8301543d555bd83aa1d5aa92d0630a3e40fc35981052056149c29595bd209a3b9c428855501f25492adec51f207e418c082902b20ba1dfc3bb85b10a4e41343aa85550e8256d426f8e50ab6b19442558555090556c62d985b51fb1569e3d98842ab4303dc187811cab1303e418d811cab0f038416743a3a75653a41d141058b6616c42da9589207e561c77381050a361784acfc09d0939125e2d985b10b6a125c24a80250bc2146aac9c7ad108d561e2d985b1087e562481f93ed1f3e03dc2da93e9013a417424f84b5093a40042e885f900764eac42387c7023a0bec1859586ab1316c42da93e9013a417424f84b5093a40042e885f92b123b9c07c803b2756211c3e3811d05f60924793832320c556262da85b127d212d480080cb030211cc754558784923c9aabbc5291dcd55d62d885b516ff029c32f849c81972dfc2948ee720c6147481f80f90a4e400401d80cb093e4e6442387c7023a55b61918f272a8f0bec1204bab803a02da065c7890eee1aac0658bab175e136c5e34bab89b213945d840cb8b6a2edc5d584f11771032606480cb0f55551645586d0aa2b1d0482e4b7faa2a3b9c82685b120be2d0c0e8904d20be55145bf95151dce418c9ff8fe1063e4d7c7935545aa2a3b9c82685b120be04ec5a15515a0c641342d8905f168606c49ff81f503fa044c0eb951505f60ca419a8f9f1e4e03dc35a80390bfe04643de87c5101e22f416e86d7068e56f2a8ad04d20be044c8318b7f06460c3c7938f9f049253c4303852e96ff16c45bf55018dfe1542a78c5b30b623f8aa77c5b30b6216d422d845d0bb2007424e54b58772102aa36c03d2ada4eaaa28d46d0db14ffe3bb87850e3a4efe2d9855096872d0c9df8bc10b122f129dfc57d0b062f2a9cec13b03ad419606695009c3f16cc2d88e190af6387a82fc77f0eee1d5282ccfe30a5d414e01e803b1e4e4d7c7735031866a105258fc5b50b662c7a7fecffd20614106066868927c540ee2d885b527d140c62d985b5206238c42708e48a06316cc2da84f709be38ca7fec7890eee1aaa7f9d4ef0e953f9e082851a9fc711049f64fdf864608f27ecc06308b91d3e3ca874e9f8b1b8c0a3879b072210bc41a87cd10da231c0b4853908de1c2a7dac737035a0f4a7d4c7970e4253c27d0c6511ce717e473946b98d721c8c16f4f9b80da52d27cbc40528612d0e5a1954516893e263d293be9f0303dc35a830f023a4ffc16f4f7b87560a7a7bac6470c921a3c9fc4f618c42357a7a7c2bf04d53d267a4830d061e41aa7a4d0710646421a797c5e1053d3ca61dc94209e3f1a743234f198efa15b278ac86710293bf63c186aa9dd30ee414f4ee38e5615b2761c5d904d53ade32f849a9d231e9c3c64e63831205dc1034d638ca21a84aba4d5f86a209b26a5c8690f5b1f1c08e463d8ef61dcc3ab43b58df6551a1d1c03d047d094e04882571d220ed4300803d084207cc0fd84230686352c1298f891dc63e9475b87f10fde1f1445583a30c7a357c6b081d70b420f7c6b143a39f123b0c3d683a31f2e4e5c3598e6287473e2476183a3036e14747cd43a39f123b0c0f981fb02420e8c601851d03ad0e8e0af842307be0e8a3d6c42119a90e8e1bb8f490db5094e300803d086610841d18eef1fce03dc75b87e90fe21fcc3e28845023e4eac12984eb1acd094e0d8863d075a094c7c043a38d0e1084211842507463b2cacc87ad1d7d0e8e35a8601007a1a1c21180f71dd23adc3f487f10fde203c3e288ab05ba047436b834902be1bfc1d18fa89dd303dc35a8601007a3adc3f487f10fde203c3e288ab1d9f0b7c4428e6387d61b621dac0911d22095c1da4d4998da1c1a1dad5990c0200f46a58d491d7e0ed47744d499a965664300803d1d9e35247c09065076b0a941da823e9a9303dc300803d0d6a3524731823e9a9310946a48efc9d9f180401e8687044a3d847d08fa5054a0ed44644d4b9a963b0c1918fa49d23024412b8ecf1d2240c480190090072095c7c680f7061656647b582a5047e1ad47314e919f1a1a1c7678e9106923eb418580391e2a40c475b4f159f1a3b3c07b830b00721fc43e2811d02be108c1a1839e9d231a1c2128f1504e6566c7484f1580720c2c07b90091e1f17fc35a823d05ba203c3f44efd807217fc731823c9df30834a8a4e6388421fc43f787c51156047c73186d89deb231c3eb4d4b861a0c2c77747e781fa1aec28542db9e7e227212ac4a90ca219ea129c687044a108421282db07ba352c12a82530fce1eac327808f05413b8e15195991ec13b1e00582de9d6f109411e823f1a9351441674d0387be335a636c83b11991eb61d68d4918da357a048c25701223bf43d68f0506123cba3d6c42101223c1412b8efd1e121eb4acc8ef9075a108c6af8687084a3524636c24d18d91eb677e8ec71d6e340c3d64ed991562292681cf2f0bfa0bec7828d03075a1ad416f880f116a1b643a18f289d8f044c1a14e5f896e3bd26a9c2df102e1f9a5ffc79b085d0a361fb8d048123095c77e8f09051a3c04210809117fe334c75b4bff812203dc6a988bd1e5e1ad41878bfe9aa71f147978421110a)))) (q (q (ReplayFast.packedGroup 6 0x1542793cf270c261844ad88f4b28a70184a26c03f01113c9ea2694f10c2256c480994771e4e514c07c86131e7a057ca385453a8a600e47f0547783024d7aa29c62f14b600eca068ee6a89b184c308860b04061e141b2944d1e4e514c7a59477006650e474c54778c261844a298f4b04061e141b2860b2872513479386110c263cf4a298f9301ee3a040b186110c2651c62de85c7023a1f1445e95c51135514e305902aa89b184c308935f03024ed623b8e818b6616d474c946b1d014d7e31793fea05716cc2da845a9e7b16cc2da8fb128d63cf27f0c5b30b6a3f827c2c09b05393e0e0e8901a9ebf03b4041417f82fe03b4a264ec19dda01647608ed71f7a3e12760cef31f063b0402c8a5b1d7217d41118f27086e225c4518f5f1da6149c770874109563dfa800c5b10b6a567a760c6510ca63b5caba8ec09f7b16c42da84b527d1296e72a805914b63e167af8ed294b7149c52d4f838b6616c435986b51dba3f8c7624e558a52296a6e7c6511129311e11385ef1f09296e3bf87770eaa296c623903f1b9e390e83490570e8e3fa26e7ce430e821d146e78fe49c8741443a18fdd1b9f0cec0e88414988f296c02c87770f0a4d7c38e8c4720a2415c7de87051a8a373c9eb85d1048221e419d8f79054e3f726e7cfbd04061e141b38f531b9e0d247ce810306665364a984c47809a40ac3bb878526be1c7402c8c471caa51c4a298e431fb6412480094769c8701642d885b50aaa3e0c7f48fd70e0a4fa472d8e430166139c59c4f8380b21e243bb94f520d240d4aba93b51f0553d63829477862a04ec57854539f563ee4a2985551f6551c643d813b0ba653faa29cfc900b21e243bb95751eca4ed635582a70d42350a72ad35f0b6234e472a8e03276a3eac1f6813b1b214ed62d8838f196d311e9af85b1276a514c6238e551c060fcca388faaa8a74ed49af804d28a63f247d582a71eca55d404d8fb3017e155425d85251f71514ea29857d1c12396c1f994718e0a3fa2a29cc2f189e0e3c5f253ed87064d460b2948b0855297e81785552089296e02c877f0eee16cc0fa81fd0b6216d47938eed1dc201242f78ef30eaa1d04a2993e91dae10dc32884ab14b6297c7128e2b0afa155461c8edd03ae4fb476286b50b9a22ac94c93511d91514e7708eed1de61d043bf87770eaa012402c87850b6a514ca3894770afa53d405993511d921c743829534a9eb01249a88ef300b21ddc3c28ec90e3a1c14627547780924d4477980590eee1e142d88ec90e3a1c1472a5471809251c49a8c33526a151c677980590eee1e14764871d0e0a396aa29cee11dda01643c4877703ea07f42d881d70d561a84729ce5318994ed62d893b517f950f607e86bb1aa51b463a086d0a7f71acc36b4f5f9ebe119c76a4e539ca615f472c53b59a7e15f469c5063820604fa82ec0fd05bd18ce3198894a0a7184c02a827b04b541362fa93b4a07f0134815c33b26a1406e19b8414a00341243828fb89fcf0d247a34fe18c26184477b946b1e253f0e62c8f9f84321e84a3b842e9eff1a843394f5f8b6616d423a845d00c639da793c5b30b6a184c3088ebd28d63b52773c5b30b6a184c3088f4728d63fb2736c061011130eea35901e913716cc2da8f5f28d6408a43dc5b30b623f9a43bc5b30b6a184c308882b9ea651ac80b47df8aaa1f9a35cc017287906ce463889a81971acca28939680b3032c8008059093e40ec250902a8197016424f85b10b6a4fa481584a30a4e413202cd0630f121dfc3bb85b100b24004293904d0a3e40fc06584b5205641743aa86ab0aaa1d04aa88e50819716c42da93e9205615542d885b51c22137c71040c98b6216d425f85551875016602c80c920a63f0a064c0cb02be1ddc2d9878506d61c742a84059a0c617f49d588431156016435980c9036655b436b45578426140e3cc85bb28a61c2a064c0c903671bfc065810582be4efa064cee720c6016435985fd2756210c45586d12a2a140a02cc0c920c617f49d58843115620fc4078847019639b42d985a70b6240fc22093ed1f3e01642908ee680b31ad43e385fd08660c3c44280f70db21b5c10481950d720b7c16e85830aae0fac0a2887710f6207441587e32a9a0164a7a40c9a0c617f49d588431156211c3e3883f101e10cc0658e6d0b6616c4082903f08824fb47cf82290d6a147482685211dce0c3c44280f70dae08240d982dd0192162436c40c98b66169c2d885b51c8a38d40a49559019221b43ef4105a0c617f49d5883f10be1acc28580f91dce0414281c529209905e60a382130f2a51c42dd41058196418c2fe93ab108622ac359905d0bfa057c2d987412a021b42065c105205641743289525200212a4065904d0a0640fc2aa800320c61acc285800b000a121c0bc8444800712a4328886326c2213c421848700061112281d05d020a40aca929001095216cc2d8844127da3e7c2908ee7007603dc22288470f8e04741879062819755dc082902b019602547bf808f0016000c28188470f8e047417d9063061e0c841918f9f1fc23c9c1dc82491ffb174414f40cb8a0620fc9b3905d020a40aca9290010952194424385291dce3ff4065903e9ffb5494800803b0a06211c3e385b30b6211049f68f9f2b42418a754c06327f5140e82e95252002041481584a9088a00ecabb40cba0ba549480081052056) (q (ReplayFast.packedGroup 6 0x7040ec81c282cf05ac0ed8166837b07840de568b86460e8ab44c6ff0c955a1e6c28aef09ce364ab42c5510a3a151ab41c81b2abd5a063cd94e4acff1e74aa7567d87262e92b3dc06904d932265ae8c9906ee3222a72c21129c947569069129061e4752b27c0992c9d59e60ea84baacef16643aa567588e64262b39cdf51c0a13646fe5671835a0f52b37c06d04d559b66fe84df1c0959ae335866d194d4d4e9a98473213555be7a4909a96671e6c108956e964b2c9459984d9163159a6108966788565996636870aacc7441488d846721f95986035854308c1597e1dd82f6acbb1f3440e88c7069a05941878706acb71e443678706acb3005400e8088acaf1b940a293f69757004c5d5565587063162b22d1dd2c8a4222b29c3b92b8d5946009964aac9f071c05b5633808e58cab26c7411a45592e04c81c7017d59261108206a7bf00549ef5647829e536c198818caadf5534ab7842aac8b11a48ef564380664232b20c8c3119a206c41d834f03b610aab1fc3bf053d58f6672866919b158ee0b281e1037158e608182f4ac6f075405e5635a6e204fa9edc59d0b4202f241ed46327b620f2b19c1d1027e009405b56318212146ab17c135068958b6372870aac5703e43d5562980c6509ab13c4b727c106ce0d9870a87cb0f941f883d91a090f9667c83e51a29589604d80baac47348c67d83df1a0d588608382f4ac3f0f4ca9b81a9017d58766328ca30ce23302b0dc06308bd586635a80f705bd585e64e83ff17ad585607b9524ac2731a45e983f718b1584600e829c9abf174c2e783511abe007c17c543d887250f2400c437100157162f895c4903f052440f46d18bee1b42472c32111c93c3e1868f0e9f4312a47d04f3b80723ceaaadc20f2ab536be1878dae8143109405055d582165752499c20f1265567e2be959eaa6317d4a98560f81da546aa38c03928e13e262108f8884ab17e412a4d638bde358a79fc41f1e7d58362ce8754ac170fcca54504d806a4132ab1c3eb2ac552e610694b8852f1cd414b48d1844e2342464c223119120f63d0883cac13010c9ad4e55822639529fac0d527e93d5e7738f56ac0f581cb048a2907ba25aab04c3df07ee253ab03ca17148a0fac4a9560588d611c48fd5603846208bc2069601882a06841ea55ff809612d4a4843a38c020e8aafec55d093557ee30d861d0f193d3e3108f4eabf3165cafc434d8dca0d32afcc50f2bef068c2b84b21964213e42718e3496432cbc26f8b20abeb0c5c18d909aabe701ec1bd9542abe31e0c3be86c70d1557be24e84baabdb01ac22e4519803e055428c55e9abd257b427184fb1c7157b6af48b2309c22ccaaf5c657093957a627c84f709be2c92af3c62308bd5796033820696234cd45888b1709c6384a588c4f909be2c42af1d5e309f213dc2758b18abc7578c59984ed162d578e27d84ef1c4d57862718dfaabbf138c6dc55dd843a03441035101a5fe5774880846b21f15776aee92ff88e64bfaaeed10121e5576e309825aa2af455c186830b2329455e8ab832325555766aec92b10646456aaecc30d061646aa97fc47708da4bfa880c47108ca4402aebc32d0652075a7dfc68704ea09c47df55d583fa07ecae9d50305ed57462da80d5040d573e1088164926715f42dd4931926224cc2f5487f90fe218aae6cd5d018a2cd2ae5c6930bd5548610787a12a415726052856109350e8e01e83a2ab8f026c14f55c38eea1df43aa4d998b623662ad0d3470319567e0ca956caaef083c0de556d841e06faaacc37906ee2f22aa8c4a5097e3852a9ac0390646032aa92c6b505b95456191830f1dfd53d62bd8bb485fb03e417e538f80724e3c11e54eb862e314aa4cc1d1288d51c618b823ca00322543279000a76b1e64aa7535f80c2183a815c2bf0531104e1dc84129dcf11ac7734fe1804a005c05b4fd589b632aa7bdc3212a693cf617d82489e4f101c3ac4ee79dce4ed240fc81f0a693b9ead88f4b1d5301843804e8180720c8c11e863b0dad226e021824490ef203c114889505be193c7bd4701807e183e07680868b8f18bc30586130c22171c3078e811d523b9c52d8fe10e0221dc186889a8e03182c30986110c1e3a043808ea92a293b9e30986110c1e3a042e382fb0c163d2c7938fe12932174c44d831b061e3cf477388769e4f0c2c18b887729ea3cf2773cf4b1cc30d4417a801f1abd21de2d985b528e1183e30784751dcd183e30886130c1e1c0679e889b0b8e18bc18c831b2a49183e31787010c1640ac30886131136171c308832106463f547f045c78c22184c305862f1e4e11c4773902b1e96183c74085c70e0314ac760460f8316011473645c78c22184c44d84711dce3984307860d0b7a171c2d3803310ee3f84a9887e90fe21fbc42f87c511561c0428f935e8e0303e4284811d0a161b5c36c81470e021c84a7548778c22184c2388ee70a3e4d7c30986111e4e11c4773860b20563f5444d85bd2a6a149c43b4fd59faa0cd41235535836e1d140655531850208f2a35c01f04d939a60218e6c9cc316cc2da8e6928d639827aacf550479549652d8fe0aa2b3d2ca7ac0611abd536601c811ca8ef228c33954719f2651ac79c535f8b6616d47a8946b20253c9e30986111e7a1ddc3c2862f11361c743828af11e4e3b0409a935e9e4f1ddc3c2862f0e3a3c9c2d981132886) (ReplayFast.packedGroup 6 0x43b423890e2af3f11dcbcec47325bd5e6e1bc8b88af3347fc942979785464b8202bc05700aa494abcac03920ed5e4e2fd823caf2317e4900578daf1a30a2aacd0b1054a4222932d265054a47725a2cb452ab137d66fa84ed09ee37ca9cfc193273d5e3e4049064af1b37541f38d0eaf17064c77c57898efa1dd42028756aed7379c2768ddc98375dac60d539f9df206fc3b0879f0fa64e7c6f3576b89da3122ba0c37f1b4d5b5620283d2ace75b542a84c1588e211ac9604b3f967e3052aacd7412ce5306e61a8c1b2ab22fbabb0c79b2ec210ba680c6e32ccd30866808bf907b6308259fc391167d5ace00c8027017d55661ed94329b8f5564bb58391171936767248d9d1b8d59b6b3684f72d655e1e2be9432af0b50ccbc1c9650afa2a02bc0c77d0f061b1abbfc79f085d21be204877d0eea21babbecdc706ee2f1abbdc47325055de6938847321655dde09d83449beb37d42758e04915f1f6c0dc46a5915e1a92bb9d773183e0f6c5fb57758f3e1a92680c3f307ba3402bb9c3f307ba33fabb8c0ab01624d22b81d45b2e0650c25a2d741042208345a2576faede0f7c1fb8c1eaedf37ac1ee8c4aaedb14442a84c15982a0ddc5a4576baab2372272bc58329f138fe71f8e5709c238eabb4c5950ea95d9e2c58b16aecb137c57557638d9e5d866368708aebf31b4b2d4ae7961e0ff4573425d80b609729d8c79127614fde2d686e327ed5d7626e8e38aeb707341105759825a50d2babc12d06895d5637283792ccd2a8ebaa8aa307220dfc57b5755961a2aa41bb8b00955f5d541f883f7155d5d5655c83ef15e55d4e22b806eac77082408b963a95fb1b8c57e4b2989be2ca2ba8d5df15fd5786af08b0aa0bb1ad482e573fae7e137c2758a4c967f2d041bc8b3eae9f13dc2708bb6acbf1e2c3c4878306d2081cb2f974d8f161e2408396acae9730a46ea83eb1c115d263118462ab5b56b42ba574781aa133aba2c4db1879599e3cd966681a30344037559d971e0de45d24dcd9b9a5672b34c79b2cd15d0e7178589186d5d0610c820f04262d02999c62308b527b64f6933315e20e4448e49ed93da290c1c58928ace72e8c1048c289bf71b8c6df4deface637bc6fd84db1be537be27284f11bdd5cfe52984d714cd5c462c585831c41544e10683ef2a265c4298bd31708d24c22b9ec099012e081ab91c04b016d4e963c587892e465b6c9d24ac5958e137c562573b80ce117ab9cc65905395cde0518206ae1f4d1cb87802eae6b0cbc1ea5733838a02fab98c2e31f2e07dc1b2572f8026007405f572dae5a13ac26f8deeae5b37ec26b8df2ae5728f451784d914655ca61c8858710795c9e00e845eae4b05041b44d758b0a15ec6ba53758afa06549ba555b8882559c54347d58b121f54aad57238cb20a6ab90c66b0cda35f2b8fc04926fd5b962cb96e4acbb0514372965cae3b15dc297571ba846315ab8cc3d918ad5c5e30d8646ae2b13e456b57138042117a8abc1c308da455ab88c20d07de10aab87c12303195c3608b83ef037b0824215883510721f343ed81bcae170a241ea570987062bc24dac441087a0ed44da4beb97d62f9c1ee8cd4a7271e2c3be87890f061a2c9c9822f04625bfa5f5c3ef07b22faab83c36506c6055c135570587be339ab81c1a905395c063be87752c190bbe3be878305de5bfeb7f83689a930e44a9d86cf1a9150f6114943cadff07dc1ea56fd8a2612242b656fb808e04fab7cc1a108065bde17183d0adeb08b41188362ade719647c256f18efa1dd43ab41bd837a0592b77c61b0c85572e34b95caaddb2fe41fb8d42add7006c01480beadd30ddc67b535187064d42b73c3fd17d95b9628995f6a6a308449a849a3888210f44da83b513454d4608b83ef26a15a0eb4188c2adc7245c48c85ea938326fc4e085ea937726e44dd85eaadc3004c00e96df839202fa3b1c3792c591c36904846923f91c2638687630e115b761078ab095af137c56b56db813e0a72b6cc4eb09be385aaf9c1452be55b5e1fa839111ad1d2646388bb0d9e1d22b66d6cd0aa1345e68b8d2709ae347268bc4eb09be345ab6ac51f0a8d5b4e1fb8bf6ad9b143c1da55d9917653e2ab7c2e327354e860ad83688e9f08243c8858927421d3a8ead1d522ae11bc0e14537829214da3eac7d50b754756aec91d52d9a486a0e1c1c32add1f2e0a387caada311c48c647498e921d9c38356cf80c6133ab66c30f0646475ab65c46523f937361c883771b995b2610e95d0ad8f16241fb883c90df16843ac47cf90de1f3c29b81670a025b16089852ead870b8c7cb56c1874e5afe0fb8368ad7b05141a656bb85b20d32b5cc20f29270f9ca4947cb822e1f2a29cc6e30a71231645d88c4a3ab57648955157a2ae47523e5c2090f960592a2ac0990bae17540579454ad6f11d423791faad6b00f49d556b389c237eab58c6e506fe1c2ab57c4470c115ab60858206ad530354b5456ab89c213dc69356a981320274ae89661099d4b5e3a3874325ad58aeb1587e8ad4f180c87e56a588ee49dab51c50f0aa156862eb85d52b415a862548444ad3f056c1b3569d89ee2b62b4dc47322315a6601e823cad2f00d401e90b4ad2b042cb2f5693841a0fdc46b569189ca318ab47c71b0c1123760ca88dd29f15a3626c8ca29e931c6c32541c384663d24840830b219d07061dc834082d7))) (q (ReplayFast.packedGroup 6 0x35c613f947090b735c4778885b201600ec239847108ca3acc83090210c3e018c63a853d208e60f49b08843275617b43008f31008619242a6808890b735c4778885b1d6611dc8308603009640ca42dcd711de2011483390330b9e180c830846b0d4240840318c750a7a411cc1e936110b540ce83385af0b56112c25a851f2066411c328848326ba60f242dc5af0b52216c27f80e1010d60f62d585ad01f2141a6b8cd71307960fe25790669ae311cc2328eb31ae24082c1ec52b201560ee35d82dc890f194424358398e8617dc33a583789fa13a46c1583588461bc43c64eb7814e3adac18c06d306160be204875cad6f190431f85eaa663006401380ba84df4cc4137470db05e5adc3865833957a01dc5a758318c56117ac17d097211a119c8474aa180f601e4550451188821444a3454fd878253f2c16cf8123a560ae2ec85d10c9155fea8182f2a33717fcabf44a7a34a462c253919a8d83113c71b46bd8d821af43c65829866a090ac13c62104d9216642c8840b04b082c1ff81beadfb1cbcb7e46ed8e5a0f521e9d3dd0e6a197c1e9413787ea10b2093c127026e51a215ec0cd05791bae37686eb0bd5522e1c6948ab0471b8c3855821873a192ac0fc39b299960760ff84d2b03720d49e9548b80ea550ca4593d28a73051c29c58198f461d52c0bc39127a56056013849aab7b035434793690f4a02cc05795bd302a4d6c35558158b6a1a3cc0b87a50d561e944d49814ab7b1dec3d295bd0ea9605e3d287290f1a1cac9ee58158f02094c0e981d10eb5604e11a82aeb02317f444286b528a1603e2019536b01b116c999980b8c4e1e32c04d5fb0c85601e11682cab00b508416554fba9f60da2c01c06708b9600610a842ca71b053c0c64119807208f49c68118a97b0854a5e80e2afff10fc21d84baaffb31b421457138bbe5c4abfdc12f03ad5fe6043805d00c6134abfbc2a723e95fd6230806726d1340e66a8d0319c95fce0318086accb59942174ff387e21e5c7f9953a91c718ec471576f8b421d72a96c77d0ee21aaaa53c6410c7e030215dc14f075107761ed828b0f3e1a0ca5382bb03ba078ca9654a7901620244128831076e0764a535041a08254aa090cee700b1046e090800502352e361c6837517195d2ebb7974aafe31e743ca8e0caf7b32ccbd8ccbd0b062f7a60acc15258e119496655358bfe54d2472c5f711c95b9630097b0adab1cb4b6a56bd86fe5af228cc6f30a3154c601a9530ad3f1cbcb72566f8df65a7aa86c62b2cdd1936203864ca6db10f49b64d538452354a7bac5b51ee937de212950c9b6f1a6c34782d09b4b0e346834ca5994a36dc6d28df69b6f0dd41c78db69b4b0df46d24bb3af7a5fc45d98df6afe30e3c1c98b9cafdf1e642dd486f81da21ba961c4a525852ece1c68bb2afdb00fca4857eb8c36180c32357e9895e0e8aa48c4b729215f9e27884db14c95f8614293378ff620d226bd7e1266e135c26f8e14afcb042c0d757e38a920e9abf0d33709ae389abefc4ed197138e6232847125c5135e99b84eb09ae38e2beec1692916109ab46c0612f593f560528567035d327eb468c9f09e23f52be9c4df1a112f261c78bc8af8b0cac1b457c1afa60dd41c78dc8a4b35f14be0828104e64962312c62504d122ce459977eafb736ac1bd8ba2afb336b41bd8ba4a4d748d4868827323b5479e8f382a524d532065aa8c9106ee3202bddcc5918ce0de462a4ca5994a32441bc8c80a4b731645a6839118cd4906920911904f242aa920c28304ee496a8ded24123d246f484c5241a48246f413890aaa483437c1399240ad235a4463251bd84fa09dc8de568d995a5a3465c5691ad22317264fcca109ca327abc6d78d24b648641399118af1b5e3484c827521555e3614097baaee75dccbc657d797c20fcc63248b391665dd2beacc9717be0fcc63157d39c0e0df46d557d1992e321c1bc8cbaaf9f01ec0b457cd88d642fabe5c4e109ee32aa98dc47508d24c6a7e2c2111f895f262a4845aaf8f308468857c5a14e425413a9112a48709f41399242af8709dc8df57c1a42a09ec8dc57bfa68e5172bd5d7ab074d5ef65aa8ca507223242bddd1bd04f64862bdcc4b90ea95ede1c7837d19d15ed61a297ab86a20d0a8ddd1bb2152425c8418279211142a6bd5827f04e242a2bd5d7ab21b946eebda828304ee09f48dd57b5a47e46cc13d91e6a47f0a04139923eaf6712842579108af6317e42f99218af5f17d42fd86012619495e2509256af5b189413557ab84ea427abd4d241054a4882bc5c6b50db15e2685f827521395e0635986d8aed75dac876908b04ea4282bb5d76b23ea09ec8da576b84e60a0492356e184d20342437d70110de1a3c3be87830f161e24a0b96f108125cbcaf391010a4e570aa0fc3dd2f15306e60d939f89d613dc52a4c1b94a213b4545486f81de039c3be877505a21a6434d886f0eaa149c29496e10a3a306c2a7978098371dd43be87550aee1d5c1eb96eb2d660b44bc48783168a5e04a0f871d27b20d0416c8df528665dac9cf8c1aaf4f318ca198c58af03192c880541fade20ca438d83352f021824a0f57a5874e0ca49d046938d264f74ba356e18f161e24b3095e72dc2081abd1c63b0c7238b2bd0d18908e641f2914d22904f60a048d75229a39a09cc914577baef642d423890beaef711dcbbd579faf3e) (q (ReplayFast.packedGroup 6 0x3fd442e84ef10be2cbc45a93f510fe150439485a481d7216c2d585a9090611c4768881710a203ac24f84a51fde166c42a8863266a12442778b2e90c7150c73385a72c4e4f742658561040e073c05e48559fde16b42d4885527ba165472587432c6e3f4242ac5af0b5a16a442684911c6121362d585ad0b5239122cdc47108ee03b474940eb90a2205c768885b090611c44268fef01d6215442f859b0a7a3862075c471109a3fbc04e84b71cce1a842d785a70b5213fc23b80e11d26018c01f94290172061c0ba80eb03aa07241038fd109961d0c70b484d88e2399c35085f10b5e169c2d48eb31f82213423b874310ae3a4c7e884ff00c600fc0ea80e1010a02dc0c381752e79214629388178062214440b849f2715205e42884830d42216c2d785a9102e14ac28f8edf206e1acc42e886110be215c45a84ff1e3611dc0708fbb297e3a8a40bc47710b617c424186a10e82218c76885af0b52205c43e88811106215c45288bd09fe19cc07085c925323a7c0228063010a147c0c58fb690a33b4442d848308e21a842f885ad0b523fe425888630e823fd47e0853d1fde11dc74988511c353b46768885b090611c42358feb202a12c44318f209da311c423585271fd538662d585ad096e157470c4483890611c48024e81809202da428c5ab0b5a16a429e8fd909123912241c85b090621449b08ed08907403c25c904f096a40b424f885b0be216bc2d584830b9211ac23b901d1d5a14ac28f80631dd6410c17e886910be1fcc45a8e811e363cac8058fc6a0670a2c697502190ce22f2807c03108e24e2c802500b8316366278dc31b2b8900c642d85cf0062180c78d905b08d611dc80e8ead11cb011403188e49e373c6c301851f207a3e3c293904a9f83194475993590ce53c8628f90109d3f147c74f4f1b88ee11ac30385ed1e363f042938f209f83147c2e78e9f20664042790c6b310ba21a442f87f3116a3e3c740852b1dbd3c6e293851f1e423c6c7c7c4b110c53db62e286729e8b1a3c788c7a70d553c2e03180889da3217428f90429cf70114bf940318062216a472d02118e9166e42e8ff48a0b027405d4101864654c2075c5ab0b52166c71040318bae17542e885ed0b9e16ac2d385ad02022394239847108ca3a9c73790192c3659840318c750a7a40f4359850526c2210c738942901aa03ac9d5939900623b9473d900a81d739bc24f84ad0942412c81495c901d539c62d686b30b56141443487c702be06040c58ee51f8200ecac448e582023ffc2358feb08ee23947494d9980860222472c5cf18ea152cb0d80631cce175c2ea88e528520354054821d2a21239601f85cf18ea14f47fa86b300c6598473385af0b4e16a46cc849f200a1a84807885509fe038405b88e5285136662e796611cce169c076803f01723a74472c1872e7903ae07595d08a1b00fc9ee84cb013a158410380eb017104062e88d99200a040425884a51ff23fbc72f8ff510ba217c45a850d10ff074c0ea8ed111ca3f42286c5d11cbe3fd442e88690fe61f1c80286051e1639c428694911d2600c4023887f00f63b4473ac3232f2539c646485291da121fe01880471da20c8cadd485d8d6616ac2d685048203366480286051e1617440808feb08da3a4c43f87e90fe21fb49b3885d11463acc7f7850d1ce213ec2df87430e823f447fc81d52fd939c62d785ad0b5213fc34e80ed0c96022c2a68b2a90ff40143028f0b0ba214344648ed10a523fe443185211fe9218e2d585ad0d66205c43f8504902f16ac2d490548a1b00fc73385a7054a0aa47b68fd10136571c44880ed2c1e0684a4341019b3240143028f0b0bda39c47fa86b302023b4419180f9307a00e4434886310be1f1c3f9884f116a4e5c08e823d1d66239c0d8807b1fde3fe4bf68e92820336647388ff5200a181478585d10bda173c0808e93006a5984286806d1e8a09cc40b87e9278608ec11e8fd1054a0c347b696531f1d205e35985ab0b5a3c42286c0350d66399c2eb85d50bda169c023900f0fd24f0c7e881d10a1a00bc04d973d1eda05f415296fb05f608fa286c6b30b5616b407981030a1a3e3c4348863061a205c427823f05be3acc15283ab1fde50847b641018d66401473385d70baa16ac2d385ad2c52018c0209047005e03cc080850d10c6213c7598fef099639d49b8504780c658a473385a701b202640b6944ca01f175c2ea85ab0b5a4d9c42f8eb30a1a3fbc0798f31813a00ba788c85f0a0939c66cc90050c0a39c47854e7b81325cf473ac16d01d650a2738c5ed0b9e16ac2d485210a7a3b4463a8f9b064600e47498f4504e6147411e8ff90fe21d04441858c9b3311cc2328d991e6218142d585a91e2239ec01e8e711d3e148473a93991086220428e90551d4539c62d585ad1ce13c4630285ab0b5a411c788803d201e4044738c6b31ce21112807c03d0ba216ac2d48445107e210c9b388811d66403c72f901520ab1d042c650478b9e40ce63a8063007e4086076854b0109402e01780eb26e13cc630285ed0b9e16ac2d6901d1e563ab463a803d0a7a410c35993ab1ce351f42824d998bae17542e885cf093e12b425784a1209e39c480e8ead205a589c265803f00c659849ee809d005e36640c380eb0109216e42d8f31307e402a798c85b20ce12c429390549de3025c04e93689d6716bc2d586510905) (ReplayFast.packedGroup 6 0x3eb41388c7c94eb108c2108ce710fa21fe6698fce90fb565c78482a9200521862108423065a0bc242cc14f08461e3442c94cc90bb053c21186fb2cde1e3442cc369072e0f24aea48518ca619ea026c04d26b520ae42c8ffb10565034791482b9056016442888591ff6217480b95b11d4a41343f688a31f7a409c6b1905090bb20ac42dc46b00b120ae41585b510aa405c2368ea510af03b4af448558b6616d427f482b905617ec828482b8f121ddc35588591ff63ef481390510ca220ac34e88511352127c33b88a1115221543f98ea5006a08ea415c69d10b23fec7de902710a216cc2da88571352127c82886510cee228442a8ea504e611b4415485590b23fec7de902720a2194421b82232b6203b480b8b1f08a2225442a905690b316d4238846508e6016480b96291d49214642888591ef1214682b88610646214442d9575204e10dc42a85ff013621747ce887f101e21dc16f860b10fa0eac8158f5290ff026c19180390bfe1ef43f4823d14ea21fc43c8f5294eb17fc19180390fd208f43de885d0136080c3c285d90ba221fc7a982bf299209a475283650502016438d945890ff00e442882731d4a4eb4b07485d81360c8c01c9575204e10dc42a85ff044653c41dc9039053e0a6432785d9057e3d4c43e88950f7a1fa49cb823d036209cc42e487d8b6616d430c845b202d218e2ff8f552f01218642d8ee12aea026c02381d1017e14ac25d485dac1e3a9242dcfdd0552414242cc2a520a1214607c80f710a1215e02c82751dcd215635a86b310a33e74a7890388e931e5c1c288d7106a1d24419484d8d66142a3b6c4b5009602e23b2c20f292d13fe30f845a835706ac27f472f807e3cc2332c66507220de45c5466597420dfc6d441df83be134a2cdc1ad0e6e0f422b0d77d1c09144e34b845509a513fe0d3802e891f1a3cb8b42a1b02a17aa0efc1ff0a8d03ae26684cf0efa3022018c1ad29c1000e07585ab0b520a84001854b0a9213fa001c2a101d616bc2d480030a9615245db859b1c75000e01881df054216a40019369099a07e406a843d0a7a123c2b789070b2613bc52840038062077c15080eb10b616ac2d387750efa1e2c34785490a1e60242b69029207a149c42e8fff0006416a150c5ad0b52077c2d78e3109a2356c2d58e4501d600c42899369099a035406c80dd1656118427785d90c3e386c2c994ab1bca0a848198f7c8a2716b42d48a750b5e38c42d58e4514ee1df434795cb1c92144c276856d0b26386a247c4cd26d214f422a81f90aea120e39787330bd507a6347936883bf123c24181e901d616a4332904b0ac23ffc25681de8ac303ac33285610a3e40f22b0c1e901d619942b0904a8ccb123c24185a90cca03ac0efc54b0a922ebc71481df194119962418665095a12c44d490048de717fc3a2831f2f01199624189a903d23fe4257904e891f19942d585a90b5a39142488a750906386c0f4843f01d600c424786f30bd6187c82584ad27163ffa379c5db2d3e5cbc23046658b5a16a42d78e30890716b42d485af090612247188665090612242d785a90a9238ea332c48301d616a424485af0a962edc2cdc1df1955158642d8f8f20b5120e2d585a909062134075854b09ff2f042d485ab1c9e32cc0efc07b03bd132e06a84d28907152442641e98b5616b42d4848303d239142d785ad0b52122471841df8726077a0f4c48303d2123e2d785ad0b52386c71884ed09de39249fa8b2a83d3120c2d685a91c36120c21f80eb006216bc2d385ad0b5207a42ae855f0ac2123c7188a75099613242778b2b09fe199481e859b09da39222cdc5ad0b5229d401885a70b361bac748459b81d6216c2a885271ffe39c42cd46658c3e5984103821f0aa21bac9bb459b895e11cc75644ff81d61de42cd852718ea13fc733459b8b4e187c3138e6f0f19123e2ec849108b507a6241884c83bf1db40ef81e90eca4e1a241c48f090612dc9ee450d80c6366227fc4731cb9123e286843f0906123c42d80310b261bcc294854b0a9213fc42e93611086166c2cb846508e651fc9fa8e9d1d2d14362cb86f301d6120c24785930b4e39bc232847320323a9c2a1850c8b3703ac018885b1836166c82d8d4f1dc9166e32196ef0cde166a27fc5970a92152c29486f310b6123c2fe85610aba03ac018903d1db600ec42884ff0c865bbc2cdc61f0b3513fe4288e6b0b4e13fc070866490a3150423290108ccb1a3c332859a89ff1a742d785a9208612bc9d5885909fd1bce241859327c1123e2c98483091e4f82332c54309965922247c85b0aba149c7fa885d10c2215c2ca854b091e1994802466f8c3a1bcc2f546658b522ebc2d786650d3a13fc070807701163a4a332c5a927e5123e42d855d0a4e3fd442e88670d6610e40758fff0b2a152401885a909de13b424786431512396430590050cde19943f2448f8abe149c73380eb1ffe15242a58483087e00c4347848f0ee651fc2cd4817865e4d322cdd81d2d09123e34785a70b5257ec3c686f30a8217ac9fa89068907120c24784910b36205c2d785a90b2a38f43388d26902f16bc2d48e128b3703ac82d8527200a1194239901d2c523ab2241c0eb0906416c2a4982a8907205c2cd8482902f16bc2d585a9091638d22cdc5ab0b5213b4710448390b616bc2d585a70b52393471a848b1c4212bc2938e670a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1104a3d82db0062165c4a88fef129a55c438596bd0fc6553415b860d01ee014c13d825b023e1f143fc42db887610f42208a0b2d6211bc23a92fa837724f454d82130f3206ec2bb85bb112620ec7e841bb927a2a6c21d84410a5e044c09d896d05b62224393896d1392084c20d81ba9393063c0ca9485150d106e4b6857d1fd6556ca428a2b031e27241f381b885b71e6410985a9087a10fc2208933150e556ca42856d145603ac0c781f70ef61c7c20d8a710a8e139c2728a7b121e2a640a386e3059a0b6c4f049a38dc61b944d14fef887a110437186e51fdd0b6e34482da9fa3605c16a4fc187220b527c7c3f705a9358e1fb8d5a948f106420f88db13b51a0e53f803114451a0634086831487299c7dd89da94831c9c419952a947b1e5c2144a398e421e5c3a54a3583fa1e32519c6012d312866378836293ff0eb416f934f283527460d083cc93571804a364989952615fc53f4955806a17ecabc823a925b2624227898692530b8c1b183610ef6358a478c6010475097630c825c89bb15dc2c4857b11e10b5616a8929148e00b401180290876006c21f88ff09ba3e3c49648ff887a10fcba344dd893e5caa16ac8db05aa24a45238023003600b401484dd200624b226ec8ff145e1374519492993a226ac5208a3d125225545178a3309ce02cc47f49d193562904517972a935728f44e8843d087e13944d549d189fa23fa494ca3d13fe24a452187911fa2236c4e8841f087e11042d4820f0b1216ec443888f113a55c47e049ff91b6274421e843f0cfe1a242668a329253401451e8795143228e42a48a3511b6274420f9375028e052449489ff0de25194c0f500591b6274421e843f018a03344d588fe9433152451a8a3d0b121e547e388db13a2107c21e843f088200c42c98a190ada52140c9877d03f2135451980cd0a9e4e9c4944fc783625baa517c43d087e3e724d5d7471465236e8028a2f148e236c8048fc714823eec519843d087e26ac208866b25ca12fc97448dba01240145178a471f8e29043c98955087e11040188a39032a160c4d5866b29f2236c3ed956d147940265179005148e25541ff89aa9f8f0b347e34feb92be3fac4b65005945e00a400d80bf200710ec21f8f8f8b3a12ea517cfc7059a3f1c7dd8a33148202cc26d8a2e9ccf165c7c74e5d9cce39727ffc43d088205140a38ffb941e3fe61da8a76920b19acab548f191e23e3c4824ff5af1a49643a3976a9fd73fac5494fef929a0ed44ad4feb8afa2a1a7eec4f309ba299a4afc95f0b06162453f495f92c615ec4af4fd1887a110437286e313fe0ed451a4fc79f7628cc7e388ff09ba28ba7e3c43f08763f1c25d4fcf85c60cf27e3c59f0052006c05b4fbb8d363eea7e0ca190e4200c451c4fbb887a10fc06f84d49f6f10f421f868f09a93eb63af92f124ea0a948f9475f9f5a1d7c90b4fad85460aa494a497792ee25c27cec68f09993e3e0d194849f1b11bc97e4f7d81be472a7bcc21b025a075a7b5c2e3082d26068ba91790aaa45da4bbc97707da26025eccbd9194107060e083449eab086ca9c4f5387260e3c5d44f319e620c7c72e4f319e6244bc18491209e630c1c19091d89e573c841b34bd997b25b1c6534f2385c60ea2790c6270df631d278ac0a509393c3e2b2852e9e13137c6c94c7f87060dc463f4eeb828a0dfcaa14ee591ba32ca770c38b18dd3b7e6318c5917a65b1c6344edbaf5e5b948ff85ef23f93b460a38169276e14d2763c29d053219741e84ec383a25bea759c4af094a4c12756d12b060e475a753cf1505bd3a9635a82de9d472b041bc8abe9d3f0eb476382929d3b1a3cba44e9781aa07a2749c37d1ac13a460a7967a953f3a4455d807b153d3a4603c8077169939c637d93a09cdf18149f84e6b8cb6157c24d40a7814e197c14e4e67861a0c7c19191529cbb3974185831d254539768bf830522b9393e378981e8ffb0a9c33d87fd283539360c983eb037d23762c188dc9c971a3c22b84d2916f22dc4424e498bb6174c3244e458b665412718d50305f1386635980f92b21069e0d385150add382e162826a9bcb08740eb4bcd9b9a2f326d4c651094a19ea6ccc2bf1d8621e23f1c41d028a1f8a6b1c1f707a1356e3cb81950b063be2173c6f506ce0da417383a89a9f09a413385d92c21334e14c809f2e6d238e12688e2998f17642f082f72e0d24b65178a2d005d24ae496892b005d33160b382112a3d03f607e983a98fb03f47874c098f065a341b34bb7a5be11ac96e4b8b9716348c1ef8cfa97170fd41ed8de0965717e42f985fd26592c7e1c7967c95132f341c68e0a94eb177c2eb864490ff173c23046438bb21744321487d845e601a3dac42302a65ab420bc6f106c90b76301947e809f013c303844a84af09d479d40fb85ba03ec43e95970842095c12995991f1a3dac1d6887e85bb565c78495992b7d03ee17d887d2b2e3c247338687082e108c21282571f1a29d46628ce904a656640898f6b075a0ec41598fcf066e07447d6900917d209c42ff86b5041a08e40dc87e90fa6203c3da80fb05b929d612b8f8d2b2e1a1c1a48fad14ea3f3c19b825294eb21f41d695991ed521f6acb825314ea1a1c210842510fa331c1268c5690fb1a1c210887d1f9e095c0e88f8d08160d2419b8fac94eb565c12984230842339c43e8fcf2b2e3c243438a75066e) (ReplayFast.packedGroup 6 0x15ecba389591cce298a018c5e70baa178c2ee82d7006207844dd4031806218343338a928c1b17542ee86470c1a199e0f082d68c1b0b541b5802d13220dd450785338de2130a018c2d703c20b543cb85d50bba191c20c847f005a10f42208991126e2a342a686390d0219ac53b93232eea416c98c88ad0a6600c20f0c43d087e5d1c0f045af88fe13522d5c54f00591356016854f123111fe23f82d5071a13dc4c8447f85aa11fc1c6899088ff10f423f815f05aa0e344ca93f509be50b2261c7a30e3911fe167815f1f76236c1c6942d09c623d2218c6f106cd103e3ca85ba864f092c4944325857e5192170c6e506f21c1a15bd0f721fe119c889425b8b3a14ba029c5a1080e014a016c25b056e242401682e109f62a32170d0030986294a15bc25b005a13e427590031201096e016843d087e5d1c801973e83c3137c27b8a6a8377168429741978f3224ca09fc85f116a5e02029c7a52a0d00b601680cd152500c621f8441113255c43908682805b014c01882d513da06ec0168af1123a0844b6b8839111e27dca31857b2d8e27cc7338948805b014c01882d503761e5c4f681970baa006c9a681e1127654ec41c888f005a25a47338a8f1af62a0a016c02d0876006c22081b12e1a04fcb8e41e18f2e078412d97fd2cb5096e2f385d50bc6177421e84410dc61b9449883b5124107863678797086210ec220953b0422352441a88310e921d9c36f86e10dca1f3440c88230cce5e447f985770a5e044cae78327064a07840a18223054a17341db881305c106ee3cb85e70baa178c2ee899f123227044d18d4883330e1c1c98af08063014c018819785aa0fc41fa899e80630b5402985e70baa006c9a6802d087e11040cb80311cce0bdc20781bb05fe096c2bb85932866294c0cc896284b710ec22081830a5d06ee4fb95231291065e029843b0882065c2bb8feb025e14ba0cbd433151e27dc53f82b7070a1b3c51c88c52cb5014e029825b019b10f421f84df09f206ec538405384b6065c02980cd11fe137c4c340cd89f223d2029ce6700a604d40668a830af60b5427b8a951f3e086c011801b087a0dac1ba8a13271a021c9fa84df14d9033602985d50bba1924066843b087a11fc0c5910088ff10ec21e8c14832f096c0cb84f712ce137c5178958832f3e3c02981350a96096c2c48795041e16ec44588c709aa065c4c6847f1505135621d84410a5e164cb75447f94e61b8c31d80cd0e1511f61c796c684b7014c2a58a77151e17542ee864904b62a3420dc4fb121223fc2708a6685b710ec21e910084b710ec21e9101132218ec011801b087a10fc0c580871d2e299c22792cd019b0e3c16a405380a603344b1825b1cce29fa12dc05315262a3c3c889370bce17542f185dd0aa6096c5468fc105b6294c4c4841b05aa11f41eb842b137620cc33895d888fb0b54529843f08fe3a5c533847d14a62a4c2f385d50bc6177421f89bb0ce20fd497444c3945e3f7223fc029003602ea20dc21105a90b6e02980cd12c6167cbff425b8d3a096a15bc43d08821b8c3728ffa84b7014c0668963027610ec220825b0b3e14ba12dca8d09da294a0f3c403290506eeba3890e819b014c5498053033224dc5478a530376242412d89db11fe299c066868903cd096e0dd89090f22082421e843f08823eec46d8a6707ee096c2d7883910621f6c1668a8d0d02079c0f182b714fe00c42c9856d144652143bd957103ee151c3718a76856f160c0df41bb9ffe06ec0f38681151a28bc533868913b6236c1fb839100ee5a0212dc3912d25079e3c882091ffe291c21e843f0882079c53f8593290a15b40c781f70ef61c7c2a393f714ed079e3c882091ffe291c21e84410b561c840ca81eb2cae227450786e31ff106ee06380c51485066624f8fc680a706ec02985890f2a083c2dd8893107652e416a41978f2a083c0ca87d482f31e5410787d480a700b401180290876006c2208053122204ec297859f09d624aa029c43b0882014c4b4813b0a5e167c2758a5880a7084c0dd87950b5210ec21e843f0882014c3e487cd10d6222c2dd85770a5e04ec7f7895f006252142b680eb12a207dc3bd89592ae2151c261853912b5014e0dd843d0882014c1da855080a7014c1c9837f12f5014e10987950b5210c421d843d088205e429785770b76222c44388c700a621cc7758169129a23ac0a081e103ce051c0a1859f0b2e281c5008a0b0a8e1c84a58947b0dba226423f81970e0e1c2c30685090d9a55a20bcc113027605940a2894c80a7084c3ca85a905f610c421d8441103a014c0cb8179028a1b94b5e96b12a9a0594383822901ee17c413d861300aa044c01993970a5e1ef42bb87f5101e22542dd95db04b6221c342957082f31e54029819710da0bec21d8441129a04ec29785770b3e165c5008a0b02f203e4019811f0f7a217c284853908de608a0cbc6b70d921c1a0bcc2130f2a16ec4438873087a10fc220816502f205040f08a072962151c23e8783140a01dc26a80d511f1014e40e821305f610ec21e844100a605940a2894d02764614234918e80a7084c3ca85a9086210ec2208113006614bc2bb85bb110e224c02980f5023e1ef4407819705b6066c0cc825b11d601cc3d5425b8dca5af47528706832f10c421f84410062165c4a888e9129a065cae0954c80a721cc2bb8033087e)) (q (ReplayFast.packedGroup 6 0xac44a189b9059e13ac45dc0b3135922b601085df08c11d2e36e97248e47086cbfd42a1846208b421684292a5608441b5898f054224d2364c6c90362581c4e282310456269c4d289b90f2e52e439181930b1220e441888330fb6208c45d95772ac61d2c089830f068626722d6c077083e08c4116824d056626847388e4f1366245c2d694d2913b01dc15882d08d932714118822f079a06844a186c907ee269a444c24d12dd1b26118822f079a068401686c9134d21f691182a5236921ae03b822b045a08bc92491f724f203b414590ef04e625f240cc231045a08bc1e783cd0ef65afa3fcd223236a0a9492447e3a166422c15290ee8fab08ac116822f244609cc8e147c989f223ea366c077045e0fa414590b285430dd4a2b8a0c80ef0a8403b86cd0faa1f2427388f28fab16ac166898509ca264a3e4c5ab13091b364c78077854201dc16685ab0d9a241c26f89028d9b0a842d584f909c62992333c6ed081513f63d286aa80ef01dc15085ab09fa294452584e514a913f615085ab09fa29a426c8a8a89fb0a842d597e680ef01dc36682a10b5613f4333890689fb0a842d584fd09d22992366c2a100ee16ac4858a6909ce2a2a333c4e5120501de03b802d0d9a199c54580b30dc328fc3d08a97144a25942c4941e8ccf0a842d586670dc226bc27289b88dc30a842d5866b14de139454846678f921b8405986668f9300b43a4c0b308211b86115822d23ee492413980ed21dd1b3603b85990542034c43e886f005a1df43ba875b0166102a03bc6cd01660a8433387d50542034c43e85ab0dc21f243a489b914fa25846ad94a9152220cc4378803302601da3eac2a10b5628c451f84e514751f26bc18a8a8dc31b84545896515020654a9089bc8dc30a842d5879f0dc21d26a95883909ca1f6c4ab959f14c11b8653e86e112c11b3615080d310fa02cc33387490d9a5e1454546cd854216ac36687c912ae13944b047c98f3e0a842d5820d295220e43ed87c914c2139453e47c9aa9e065454881bf0aee570a3a4ca3f12a628dcb3f8a3a8dc3065477c46cd8cd61b264a18d5b136d199e1eb86670d6e269c4a983e7142d1ade35b894307ba269235bc3db07e6253a342c231045a08bc0fb81f929f51a064d38a4507d2285a333c231045e0f341e781f90efa21f22d7c1ff059516ae06f869b10f90a86168801b0b56274c2d7899b139e17a42eb85e50bbe5acc99889d9043213644ea8e972b7a0a844ef802d0ce2161433389cc8b571a0434485ab0d0a1a5601684108b5716bc4e789d914821a244ec89450b5e567c4eb872b0b3216ac3aa468981660b3a342c9df13ae273c2d789d90d0715eca194681859e1a042d7822b0d0647dc4cd85e50166274c3368671096212944ee89df23e647bcade96268d030b442d7899b0456006401380b7128a1a144ef89d904621794b8189cd0d0603b484589cf041a08b48da89732ed609dc354842710721f6cb5c959f0aee1a02342c5af139e1e5c6ad89d7005a2734a0f858913b11a0e167822d0b5e266c34282a5249203b434190ee8d0b0b3c2d7822f045a488c07690b30d0709cc4b945af9336273c1ed83f507da27344ef85af13951a063ad872b13ad199e39194f28c1b009c00c80b68bcf1e4c48245e3846208ac2eec1350681175692591f904e643c2016c1ad005916ae4ec87a50b5627722d7c231045e1014a2d45ab8e561dd427289d50912363a26ec6950595135610793b088ff006ca53941685db0bb41ea443f803602bca87443d8f3258b21dbc19b0e4a0edc1568805104d10ee29e8f9a88370f441e6865d1f090c9615f82d085b7074c04e94d485ab3e6c79094cc8417011404341e180361cc439a96b680ef251c4fa857d13e100c6107820d04162c2a016c231045e1cdc1ea402981be0354167402382b61becb42401b803613dc20d401b8052008c00d803101da00b2018c087005b00c4016843b087a440438d847e805300b42a7802900ee0c940f0843f0046177413682cd09aa0b6c21e93f505a91356018843b087a48e4234923688835ea48d94325805a1c6c21d843d25fd0b6e03d891b049a248216ac02d0a9224b203bc07709ba2452014c02d005216ac38d801b0046022416d407780f601dc47a40298b5600a40f0c995127200c401185d50876177400d843d0112191c03d81e121a500a62d58029005a0b5421894651f7650fc21e8441076a0c9426a807b09bb01e447642d5a87e10f422083b50062179c2ea85e30bba07fc7db832509ba24c4476892f00f20b5226ec07b09ab00c421d843d08ff434c23290d4864b50fc018843d122a23d44968324805316ac014843d27ea00c4011801b123226d44b889b1011201ec16a4029887a11041da85ab0036008c044946727ea00c401485e3059a0a74a3280cd087610fc23493ef125910fe018843b087a11cc960432580ee435216ac44f21a9078686a846721b90336aac90de806300b42a7803108fe24da018c03108fe078406684d483c30b5421d843f2866137c2758577145e12ec52640cda8ce0b5423f836b07ae0fcc1f683db019a0dd448a89772eae2502066c0cd28ce11fc0f0872d064a244448e96f912410c96066946706d600b4b1789e51292393c192942283c300b449289e913f62544727812d2f6903362d780cd05aa10f421f83f5286613e426f84dd0b12) (q (ReplayFast.packedGroup 6 0x28f2444c3d71e6121f601c8e7490d71cacbb446898d1242a23b0c2c30ec12186b01819285db06941764829807a23c2413c3991ed5209606e8e4a901b17d46b8476d813a1db2405c7a12fe120062c996fc8ff3026ca7e47d5820621823e7c01b056201dca3447c9828e1f3a3b1c3732cb91a4e34984ca8ec319649d2474b872259a2370c3912d011b3630293528d6f089c400468984fa48fa340c209276119b61bb8b328c1b1e6c3b145598ef60da2150c559056a02cc5288a910ce2183440288371476064c1eb8797054118360c983d700ee0ab4c09828b13ea100c51045e780663e022d6ca450b0a28b22acc9b9134e0ad40c983d7286627142c288ba856b01dc15a88c52b7a156414589b9135e136445d4559918a08c432695bd0166183220fc5f90ce50ad603b82b1059e08c4326819308120f5c03b95bd056a156420f89a7208226ba20fc19304621934ade8409056a156411a841e8ab3064c1eb8077144228ec532838120ca202c404882510620a8421387612989107eade819307ae01dc20f8a3120ca527c405441f83260f5ca5042b583260f5c03b89f513d641044f7419380ee0ac415a841f0b5a0a2c0c98681059d064e4c784f90326179c479419389f2260c26c88f3113a064c2ac95bd1309107e4628193016608c4117855928b6107c5128a1b056a2694336886a883f08c4117855928b61a240c942b5832608c4117855928b623142d680b3056a0f6c20f8689ab7a183215ac8c5032602cc2ac82b5147628b4ade84d9146118365108a1d09b2286a2f3c0b3032516b62f385ad1359179e0c985591372231427884d9137a56f44d745ad832602cc46245a981aa4da220fca25143613c451042b5947e28b42788a3a856715dc3ae41938d12064c118822f0ab2516c35b89a683271a244dc8943041e08c4117855928b626940c985e70b5a08c4117855928b6269411591d1076601dc11691b505660ad430689a1134e16a403b841f046208b43d0952b107220c40f5874b1131183644480768b5b1a244dc8943041e08c4117855928b626940c985e7045a18342d6922f0766250c2ac8077045a269ca958839106220bc40482bd135e035444e8e9708f61b244db9473135a161c2ca92448d9315f446745ad80ee1b24118822d1ce226cc4d3896f2a5609c413a88390b5a34044df46c991122682344c5e7046208bc2ac945b00ee0a2c5108689046208bc2ac945b00ee0a2c4a796b30d9254ac50b46c9846208bc2ac945b10721f6cacf8a1f0e5616643ad87a51b2a28942728a1c8d1308c4117855928b601dc145894f07e6285a2f3c5e7046208bc2ac945b00ee0ac411689a7137225bc16782d10d6e1e8491182a1049a20c44d088091ce2419445693f5135d179e118822f0ab2516c2f38a170d6e183411782310ab2516c340897c8bcf179c1f3860d00ee0ac4168868112fe263ca95949b1062262c4049065130a5254b594681845e23b22f3c961046208bc2ac945b00ee08ac2eb822d0bbe254c35b952b29363d9c91191c310622574404872b127e4194138827512ae498c7ba92768ab301dc15882cf0bce15643fc88e90d9201dc34486e105161a0436646e1929e1624510468992a6162451d468191d2179c2ac88eb0dc21fe434086890d911b862f396b28d9b179c3fc868111d21b2411792790cd61b84545468980ee1e5c15088311012208c8329495143a55744ab45e780ee179c15886888bcf01dc36486cd05161a0411792790bce4cc2366c5590ff223a43668a1b0b0a2882366c7f901661f2451045598ff223a436480770562156436687d50ce21a2450d47d58ff21b342ac8681046208ac8fb92a125e2074c8be830b0686279a366c5590d021b2403b822f051649e403b82b1059e179e364868100ee0a2c474867101da02cc36687d5130515663fc868111d21b2403b8027003215644a7828b016e03b436687d5127d15663fc868111d21b2403b822f0ab2285c14581932aba49d4414882710461f6c40688d3304a179c47e8a3f10fa23ba2acc5590d0223a43648077045652e441888091046557446d88f5054a5acc2c991f291eb009c00c80b70d921fe4340886a90fb006443e48db8ff21a0403b822f24ea419450e92790ff223a43648027003219ac51280b710fb524474b45598d9223a434087f910fa01dc4a9895d129e1c8414594d703360774414882710462594417880d1062156483288db08f63a5c4ab487d8ff223a443e8a37143e1e5ca0f487d8ff21a0447486c900ee1c840ca887d142e0a2caae8829104e208c3ed882f101a234cc1285590bce23f423d8a3f1d2e23be8328a3090fb065434088e910331e5c77c47f98d0223a4118822f005a0f3440c81a10ff221f45048d5b129521f6118822f079a068401688e910fa23ae477858911d521f6118822f079a068436480770ff223a43cb818f079e1c7c340822b045a3be447a893f049a21f247ad4f304322582477c95d0af62582475c58314f91fe6117881913fa1a04364822b045a1fe403b824d12fd1a0647486c9046208bc1fa83ff0d0227444a948e98d9208c41178a4511d20f6c1f98a2913a225aa474c8e9121a1b2403b822f133223ac1268a15103228a414588ed8faa03b485948eb8d9208ac116822f0ff123a603b82b12b0d236e3cb9801297223ba462c07705620b3a364c6c900ee) (ReplayFast.packedGroup 6 0x26fa041c4890b5100b601381c3005a1b844d280190d0e064c1eb807705620b444d382a10bce250c3d2886f041a109c41a88391062207441788092abe0af44d989af0b664fd474b80830e5615043c6408388f626dc39286c9137100b600c802703260f5c03b82b1133a0dbc16882cf134e0a842058943005a08344db84271072223c4dc87a1126500660e18027046200841168019134202344ce82ad119e515c48b8387113a0ad447b80830e190236013822d0462268473889b3011a153437689be8e1b01d484f46ed804e3f144d346e18326100c202802d128627144db8d63134d02362f485d70bca177c4d0808d2dc5179e0c982a108211536118822d07322862220d16b04ea448a15ac2a10816064a156c02703260f5c03b82b106d623a41cd82d1059e269c4df82a10f36102c4a18429005a083441c89b7111e26e42be97ee838701dc126802703260f5c15885e9046208b44d08e7113660ab40e1836b11d20e6c16882cf134e053c4df82a1043e039c15a965f0dc6250c27e820d0c5e599a0e1c193004e2674116823100ee0ac4010822b0bbe0064a2b8a192e0e245c36e8441010623dcb19807503850ab6013822d046201dc12689a10562177c0468917055a2864b8386dd059e11060c98027137e0f5c115822d01da46ec317874b134d0ab6013822d046201dc12689a11ce226cc0468917028e064c1eb836b0732269c4df82110dc21b8c13d9666811b08c4116839728ad009e0c983d700ee0ac401380190e1a110417d88c5011a0dac1ce8337072e0b4415080ed017e153412688bb142227f43cd84291066200c15582ad04e623f22a6c15f00ee175c2ef854d05161924479454d846208b411785e7046e1bb4152854c8ddb08c4116913924623e0492e45e7846208ac11691b1223e46fc2f390828a9b487c8988f81245902360468077049a08ac11686ed23660dd42a6828b113a234c0168a1691a708ac376822d00ee023412688c523660dd42a6828b0882064c1eb82a1146e285c4a98195080a28ec0bc8a448ddb231407688f88a9b01dc046824d045608b411786ed235d02363868231045a515c46284410456175c2ef822f11ea22ec8d7808d2382234c3248647141a137c50193f50a9a31d245dc193117601da47ac70d046208b4a2b8441032601dc37688bb851627e44808403005a23fa376c8c5045a08bc376922104fa03b447a46ed918a08bc139827101da42c2220c07705620b3c3868231045a1bb4a2b819307ae01dc1588441046a03b445d828b120627e40168a0905a227f4150894b2f0e2832481c077045608b4126836f236511063868231045a1bb4a2b89e3088227aa47dc5d70bbe191a376c22f0462064c03b82b1059e0b44150840b082a1bb40fe872d0842175c2ef88fb0d4e4fe432448fb8036064c03b82b1059e0b44150840b082a1e9438685e90bae1aac9c9854f07411c3638688c4917708ac116822f011a46ba386c70d11d201dc1588193046208bc16882a10816105401688cf0dda22ec0c784411412252c50688eb8afa5482386c8eb11f61c32480c19313f2101450a48ff93fa24044a548ed81ee1ad46a948eb91fe01dc115822d045e23ac8d991af051623b445d8441071a247a475c07705620b3c16882a1032609344758405005a233c45d894b142a24066b18a08919f01dc1588231045a177c11788ce91d701dc126870d056223fc317819307ae08c411685df12022864b8386dd11d602341458923142e1d2c513408d845608bc8e082770119240603b822b045e22ec4fc891f05160e348e048ff80ee0ac4167870d01da23ec47c48fd893e01dc118822d045e0a9484e90af20de430c12680f70d6a549440a880f108a22d49cc88e7216a12e485e48fb8bae177c38d864891f308ac116822f237a0a9447a827304fa5ea247ac22d045e42c4138909c91d7008400c808891d301dc15882cf00ee0ac447582a105a11c3603b82b111d20b4416782a111d61c3447980770562566a479c22d045e08ac478d2292f124212475c01b00ee0ac40c982d10bd208c42eb822d073e0ea420584150de24e4c1b482031f111c3603b82b103260b3c16882a10e1a104446dc86f09f91c3603b82b1032623a416780ed05a20a840138019017e236c118822b045a08bc202802d2f1a0a9438687730ee21e9cb6083d48e1b0a84010822b045a1aac74e870d097223aa386c22b0e1923ae92c88eb12d62a142be8a9091df0844bee48e9804208ac116801911d123b603b82b1046208b42ef822f14320d84b8381f70ef60f5451383931245234e115822d045e234a46dc22d004208ac00c88db11d302248dd48db845a08c473897e291a746bc13c91cc919f0d84b8381f70ef60f52220c077045608b4117824d06ea110245dc077045608b411789fd124e09341bd844090c339c41d345ad8d0e3c9413c8f00854303b4150455983f628d215ac231045a0e842ac8860854322ec15a80b30542064c0ea822b045a233c8dd92592f1a0dac2dc84b10b5a295c52e87410c765d82467c5d70bbe192245dc54f046208ac2eb822d0bbe22ec32491bb074e39c42a848bb8f4e22ec01085d7003202cc22586ab279a579c88048bb843a0ad403b82b1032608c401580210456175c2ef80190e1e1c6cb8380b30896071c0e8834104a621843bf80e7040e15240ae48ad87ea)))) (q (q (ReplayFast.packedGroup 6 0x95c02c85b52bd203b423b8eb484af052401c8275093e0c8c11e87e90fde1fb442f88ab1146095c39785c90d661d643a08f7e8eb316cc2d88fa31fc64112397c8e7205e147c17e904484af00e413a8323047a1fbc45585b304ae1ad40af95010dad13160a4849f0aee14bca7889430e4208f480690071f221fbc3a086b50f65066e02c8f570b4e09d40fe89390aee1dfc3bb8ec1098a066c7f487551f05066e0fe805912723d5c2d38275098a3b0402385770efe1ddc3aa8f831fca066c2958fd283371d040a4849f2d6a00f4390884710860bec18687f311023e2c0c185210476418c7ed82a503623da42c795750335131676083d70aee1314295872e84730c7c11c472f8292127c397900d20d25ad415488470fe620a2397c149093e0c7c390900704730aa411c87ef0fda22ac45186d90b925012390d6b529d228ca2d3c1fd0a75156e35686b310f63c7229dcf3300b205242bb87890efe1ddc2d885b50eaa1aac79695e90e821a840598e52898f53c477f44a3861e60421e8cab9156a15ec55b41fd894639541018785098e0da40fe83350a6907f62518e55098e07f42bb81f51caa075c52d8059281a1dfc0fe83d10a7611c47e9453b8efe1ddc2bb87590b6a5d2c0db8471201a137c3a28c408a6b56041d044c78aee16cc2d88fe30656091c29744c58e8a390a251c71b1cde50342bb85b30b6214bc724851b002e4d6a20cd3990076564a1dbc51b004a57ba124ca330c0253a4b5a41eb842224720eec2190dc61cba0cdc5551fad05262bb877f0eee1d544a384a3049235dc4a683d703ba53c428085b11c4216d47098d1d0b66386c2d383b71c5604ec20187211be637743cb819b03d62ebc2a78e290dc6106426383971b6622b40a48835107220c4436882f2ae214ec262855a898f53c41a094430a3e5824ad88c148833080c3c2836b06f2131a0f5c4190b62388439085b51c2616cc70d82030b4e1e140a3821103d6235c1b58377098f0d946d941eb906a20e4436882f03d614d4263855a929b15dc0fa81fd129a4e741db494d8efe1ddc3ac41dd929a07724a9c3771b6507764a384a3049235dc0ee8577076e04ec3c487770a5e125e4d486aa849316c42d982491fc6128c4a38e210aee1dfc3bb85b50eaa38ac9f48a5f0e8240d42aa904884930bec2d885770b6a092424b93e912a5125e123852f29fe181472a424985f6077424b89530f121ddca07824892a716c425189471c42254c4a1852112b2155481a830d1f292566824830d1f31254e78b85551e3a53c42908942927b24f475c49478b6a25344a3857b2db1251e2d884a30b6a251a4a8cb1d0af62c524a5c0ed129300fc79a8086928f137c708493f803a021a49ec1831e05202e2a7864a83bb07740d8894d076d07760ee8113094616c449e894d283a04bc4a58947101624fc4a4813b12a525262518e1f028e16c42da8949042615ec1fd93ed1be1252e68e8df327e638ac1fa894a929b15dc82f494b83a23f9249fd4f5175924f625185b1127a24fc61a43b7894616c41028e2b1c42160c61a420592ae30e42bd8c3283bb15dc3bf87770eaa07744a58eec83bb16c42da93e9094615dc3c482050b6607d40fe894d29e2417ca0e895127e638ac68e8e131c4240bc2c18721186a075c1eb89591aee079c6f98ddd03ba0edc6aa8289059612fc61d49518b62128c2bb905f12a250724accfa3061e41a24a8c5b1094616d44ac857b12a125662da894892af15f42c48e2492a7128c2d8894f924e35f24a6c5b10b6a4fa42bb877f0eee253c4a6902e929f253c25185b10b6a15547118e2112a31394708494f8aee1dfc3bb9045129b1d544a5c4a30b6216d49f9941d128e19ac4a4c4e51c2d251e68d857b1a45251682483231e39250e4a08ef31d720c347624941aa2a3e9c1858f32927f139461b857d1c4524f625185b10b6a3844709857d186124ee0098f34927317c42fa8f32926f1acc35a8ff729e23e42251d03b0962128c81746e98b3a51022afc55f1e1d16b67df85ac8a6f1ba429b49358f464ee2498c1cd26fd24be35a85f70e86194c36c88b526ca203c74f492d8636058c70c492b8bfa12cc3a095a70889249e6ba8d770afe3632492cc070b06363215dc2bb06d1248e230910092430c8c8a8491f8e5659da48ec14727d9246e42893590e05246600c896e922f01acaf249158f4621aa090c24b286e18840904911a3f20c3c8e8490f81ba00ba486c25f29f5242e2ce875c921302a405782a0920f165c0d18722920b543426898308013180c02584b50895000600080090239240e07c850a920300644bf48ff8c82078424181ae90bb07f442e48fd8f3618341bc86e52c8123e604c973291ef1e0c3ba871c8c47188cc05472f870a5d7cab9401b80361cba241c01b090519be00d866e8357006c0d548f580365442479c01b2a1d23a600d94a68dd7006c37541278036049a469c01b29c5233e00d96b69177006cbdf489d80365dc2392c01b2e1d1c3600d95ca8ddb006caf846e180365592067c01b019d1b2600d954a8d17006ca9345eb80364f422f4c01b27a9179e00d8d688bcb006c345454d80364ff215ac01b27cd030600d80c0855b006c9a442a180364d1a0e1c01b269500be00d802e811b006c2f5402d863622ac3e194148033231400c80270bd2175c2f285df005a0dec1be96e30a9e) (q (ReplayFast.packedGroup 6 0xc8c17e886910ca1eb2064c041029212d442a85b10b6a408c81a8555097e2c8471a80b30b120322020c00f0b661c8429089471f5e3fdc80686b3098e060402085510dfe1d64a258f0d0bfe0c6436b88b5101e2494831858f0e8a07447e9458f8e42131c0c080410eb2003c4a385211fee3ebc806944b1e1a0c6435985b30aa21bfc2ff86d7116a203c4929063036222e445188bd1106052424f858f0aaa3fc4aba8f6f1282401a3acc721098e06042d985510dfe251c80685211fee1acc00782fb12be3c342ff86d7116a22e440788a3124a0cc43ac49259f5e080c3c283651f2252047f380fc898f1c844a3900d0a423fdc359800f1f5e16c474a8925098e0bec09d895f1e1a00d42ff827d12c208f439d87450fde2d0c7e988ab06621b5c7c8837f18f9131e3908947201a003c7d784c70632258a263c9471d2a1c8480685211fee003c7d784c712c2258ea3a8f0c92c300d413e8862898f251c2634925928e3a54390900d0a423fdc0078faf0b6204bc09a89611e1a00d418c827d10c624942c4857b18092586390813528e9257e0268720929b03b404547218e4211944a6495dac123cca4adc1b12c1d25669cc883f101e03dc35a96150bfa4e6420c884306fe351a4a6c203001e1e142bb852f29e20d947d78ed3201a3e4418d80f70d6a25344ad8e9502c604743e288bd12b1256e35a80f7001e3ebc18d94811e8e0d24a92880f116a25664739006929b3b4c01c93d91e19251e232872092830a94428472190aa1c847898fed001e3ec40a4849f0aee408c2fe89410a5e3b54a78939906363e4c41f884301ee1ad440788ab083258541bf86d69283181442a852120261acc4a089471256407a4a3c855006e582474c494185f653fa390c8551fda003c7d88149093e18044a087210632408a4a0c00f10aa3ec42bb82030b661e142d8827104fa3d2c74c948100c20d94a159058927b180418b87208d831b047f483051f4d24e675a87411d5d0ede3108646801f0edc02c800f04963b9a48ed3d70ba221e2440c5d127ad169e24e8ff0876f003c0a485770b6616c42da871b0b4e5164724982b0c060edc297487b9cfa11a478648678ab63a62417c4771d291d667e990070292127c154874726f221443ac48298af62f72360c30d063e3e2a0fec1fd19b9156e232846d1d2907f666f857b19c9066e0c585b30e361542007c19b0ab6003c42a9022801f156c007819b03fa1b0442a852b1da91cbe243800b10991b0642a8fec83fb156c0cd81fd0e82215480f41fd8292127c0fe85ff2d6a210c45584430ab6066c2bb86190d82169c29746c1a9e221547c946198bfe0c34bc5455b83fa003c0cd8149093e15dc21a84c50ab61b042ff85a71da63af429796b50c321404a78872f0d6a3b123accff12aea3dba397c5ff044620fc421889511561b6418687590ca2194c39795751ec51b060cd800f1de6169e2d9871b030615422adc00f0eee1dfc2bb87550ab63bcc7c18e428ab707f400784c5098e18040a4849f007a4eac41f8435044615dc3a08f5b1dda186429090450d66400425d44c7a01a1d0480344c5898a14ac77644c58eee1dfc2bb87550b6616c42da852b0a3e3bcc3a084c50d82391a262cedd0aaa0b7e7de8ed6849f113c71e41fd801e066c0fe836b1e663bdc7968eb90bee156c112824f05be3c5c2628437112a22d436886ff0b6624f42a842df9e663cb43a0855b0bee1ddc3bf85770eaa052424f95751df60b7ca778f1285bf10d430c942f1f063c1a007c19b03fa052424f800f1e663bdc79685f7044a093c26382df1e2e53bc78984350c321f944229399096a3c3216fcf33098e089479684c505bd131e35986b5098e3c72262c61910aa3c4a16fc437049e3ccc2fb87e5112a219c45a82fd11ce3c74a788940849f19443298f172aea3bea007c00f0bf617fc834400f8336003c127425781da52fa127c5b30e36154442a818b204611b475a400f8226066c2bb85b30646003c28080f90d6614bc38d855102be53643de87c510be22f417e88e71f7a40ba007c32300721ddc3bf85770eaa003c7a88f5b29e23ce407b86b511ce22d445e88bf101e1f143f982df023e4f041d581b108223d02007c3230072044c0cd81fd0292127c2bb85b30b62003c29784c50e3615441398e4902be062c28d8e9501e61062007c32300721ddc3bf85770eaa066c0a4849f04ae09cc2d38741001e239c36d85c90d5a1ad437f982b0c961a7433988a90fe608fc9e082a5049e3f6c7cc96531eed093e2d985b129e2146c742801f036b03b4105400f8e8209cc191836b0292127c45a88bd11721f14451824f001e1724339869d1e91003e42a8149088e088c24f81b5001e12d43978651112a19cc3058f1e8e5f16cc2d8887a836b00e411185b30b6216d408f94d9036206d40af88290e5e20bc30c88950c9e194424e887b9f2a3f8c812482fac1e3a62397c08f2cb21eac02d8e98849f0c8c01c88bf0fe608fc15288bd0f8a22d4407874104e6088c07b86b52c2a047ca6c8251049e06d441487ab011e1cba414c5b3086a3b4453c472f8b6216d444a88770c9e194424e8f7284af0c8c01c823d0fde1fb445588a304ae1d042d3c51f2089095e0a4849f0db21b6c2e486b50dfe1d64339869d0c95066e0fe81490f121ddc02c8f571272169c13a819b022600e426284b50d56) (ReplayFast.packedGroup 6 0x179a296c00f1bed140e0079418898f003c9c144c5801e1ca2240c00f27f1114e007854c8827003c9e7424f801e4dea103c00f26e1081600793728337003c3c64149801e081a082c00f0d7a58c2064c00f038a58d2044c4d12a390166007891708bd0106aa08204801f02240078041082616d4760962908ca3b52020c00f0076104c02085b30b6216d4232847101923f6402c819b1f62408c2fe939912b2211c4218f930f8e22ac7f1901301f21acc08e86d70dfe0412064c5b50b66104c7ec800f08ca12bc80f400f849e104cad88fed0192003c415885b033600fc07693d9010e022c00e8181068a0754b0740c9882656c47f6885b001e20ac2d981490a523b4c28e8ff701f2154437f84132b623fb4064900d126e01042d885b52896131c7868451089e114c11185ff0072360436b88b5112a1eac327808f0902169a0a4c4132b623fb40c584c7089e40347d784c528963c340a480410b6a13dc27c8d8515d601fc63982711e8e0b34a6044c7882656c47f68149008216cc2da84df1afd131602087770f0a568c02c44958bb6174c323443999ae20f466f4413801e20ac293841300b211c4417441390aa104c2ad8fec88272154007882b0a4e11cc433434984261b8c28143078ba6191211cc4b91351080e25c938a83eb0cd41204149808216cc2da8d83089e362a064c433086a3fb2020d547001e20ac29480410406032438d885a819303241018041001e20ac2d985510a4e062c43d40c98406010406483231d82066c12781f508d20522064c00f1056149c101844d008208e40cd80c88473052402c8467040708e410188552b6201640fa824f08ea0522127c00f0a4e20aa11cc00f10563c4c42a95b100b239f423a85271e19080e76a8323204507d675a83231ced052680683231da5010602082fb1f9a05247d5831f06423c0c764947514b505260208fcd02923c0c19180891d9105260a480411f9a003c41581f51e060c8c2948ec883eb3cf40208fcd03ea3e1c007882b0472080c7e4873b0ba201642e385b10b663f8c7dc86b30872296c3038faf049e127c9cc883f188e3d941dc884b05bf009414f424f8be2171c35984390b6216d424a8fb30ca212a49cc883f108222544518a49149e1394339423980b20104007882b0472296c3038fc91f5e07542e380410b6216cc0fa8f871fc63ee47e686b308720bec007882b0b4a127c9cc883f188e104c7b2423980823f34007882b04073c0c1918ec90a5a18220fac04103ea0c2418383051de63ccc1018e5483eb07d408982d92a8e250a0fac2d9008207d40448ec9128660a476042039f9a39bc79941f580823eac76686c11e0e39bc52d40c99d6a4034234902280830104064814985f6090a064c04114b60c6c02c82fb048e40349e484751d690106007882b0a520102044c00f0a5220aa020c0411e660c6c75c4041862e0c64779400f801e057c044400f801e01043c487770b6a1aac42b400f80821e1400787770e3a052406480591d123ad418c870515e24efc09a9442829301040fa8a5b1caa052402c800f0aee50347d7852f201a53c418d8f910d6a3c6c45a880f2c2a0d2477341f5808214ea0a4c0c9008201640a4803b14b607d20a4c04100b203240a481f59cfa56c42338f128293010452d8e5500b217cc0a4849f2756211c3e38443001e15dc3bb85b30f0a1c74297855129e2510cad881f508ce3e4a0fac00f01ee0474180830f1f99032602080c91d820164007852b03ea11d47d741f58082032476081f50b66154409a852b14b6016411c8203063211d4786420380820324760852b0406016211cc04100b22bc4382820388ea40320fac041001e1ddc3c2871c819307d41018071001e044c0c680898082003c9ff404181120104295800f019208e41278eae847308e4020852b019213143ac858f098e0b7a2c7c04101123ef474d44c7801e058c7de8fb2898b032404480410a56003c49c824f0e823f340b18ef2849f3bb40b18fc8819301043bb877f0aee1d5411c81f5040614ac0078089031a147c0a485b10b6a2d0c05984b5049e03243a08a5f1641093e020852b03ea080c0078089031a16d45de84df179508e60fa8203008214ac0078089031a147c42a85770efe1ddc2d985b520263b747dc8ea102c608e43aa8bbd089e2efa11cc0410a3e41243a090448113010428f80890472582478e42398112131c2c787590e4102260a480410892111c044851f0a56215400782391f62408c76a90131e960c6c01c84c704e2218a11cc149008211242238089098a08e4263824f0b1d08e601c8233001e1e1410183670082147c0a4849f1f7225148248f51208a17fc1388741047a08e43f487f10fde1fb47ed87f50f8a22ac451825d0db21b6c30c89410d5a0dfc7cc8f7729b20ee407982f8898b1314020408980c251642a78088849f1d6402087770efe15dc3aa824f1f7a40d2127c0f90b6a1acc191953511ce22d442f884d0a1215f4127475980821ddc3bf85770eaa14ac42a800f0b6616c42da85551c6e391c2278fb120463b5418d86b305fa40844734721ac1201047de8f16827f04fc17e458f898e0104295800f029241a47768fc90d660c6cb048f2d0bfe5e0445a885f096a0bf481744c78b1e1d0426396091e59163e4ae84c7808214ac0a4800f096a032435987411dda3f2481780f90072))) (q (ReplayFast.packedGroup 6 0x104251fcb4514a65cb45ec8a3f0ce23b945ef4a9394d20bb2548c6211096278a547c63f12c6114c20840e581520744057825311760a840724a8d816202ac45d4a8b8bfa1804bc8921c8e6b0f54398873484df188413748f9808e23e2543c2e308212a1672985890af6311250aca1521bd291e210819b0826291a3efd1ad26564c9499087df25652a0eb3a91fe825704ac01747df81ee1f7c35d8ea68017002c45a4a2394461c82540c32907a928a651481488213042428d4a7f882a562c47ac0a911e929f6aab852e94f71cdcb384a79ac0a5b2c904453f8a7e1542533ca670bcd29de32280be949302ac059802f082206945244a2b803a28aa539c5410aa129c69cd8f9a94df12349b44a6d801e1182535c84b04cd29a63bd83bd06d128ee3a88a3a94cf1dec1de836494cb0e6438e4a63882221bc2054a61a3d6473c187912294bf02bc4f14a5d86ce0da419483a894b71bc41cc84c294b31e8c2f34a57872e536a52ac3771919294e5f28c9d16c2330c65e9729194d2946090826c949f0d640cd4a4d84420e9c1ab8148949704440174a4985d20f52523c7310119291672286f70119290e57f8379161514fe29f852e94830124b124a1b9b56286c7034a3f808220f239ac735011928f68d4918b08ea41fa51dc753033528e6338953c946f0efc0e384108deb1be437a808c946b0ac403b8425052a0efc150814894674464518d0bf054a425a279d3e509e528be32d819a89e713cc5924a2d8ba2571a515c02502b928a62a28550944f066c1ea85a70df928962d3934094470efc0a44a218e261c640cd488191023e1250fc6c30e71287650e90e508ca438a50ec46d08e64b7250dc37f1745285e1ff8ba8942b11cc964492583e207fc492818c8183064c06089e494271b5c19f4a11a1a211cc95a4a0faeda04ac2974a0d98560f9c6eb4a0b9c722eda504d451023d281e22b8550940b0ffc6064a01940a28048764a059402280e23692e2940311ac23b90e493fb4aec23b90d093f71bac38e49f982e205f40a449f7a6d260c488049f593ca1dec26149f38e5a27924f8c09b1d8d27be04c80b693db0684b7b49eb9b620dfc5d449e981325b7a4f3c24b0d0e0524156826e93cb1e8c3ab49e384da23cc156814893c357fc26849df8a923e6a4eed09908ee48624edd5e109be2c224ecc1f903e2075a4ebc77b0ee21c724eac9d5211a11dc8fe49d588e211cc84b49d3839e07240a449d1af560ea24e7d61707e60fd45f249cda57e0c8c8af49cb8dd6114a4e4c2a10eed27160198f7a9383150c22e49bfa3ea11d484549bd830a05cc32249bb830a26e60b98148936f05d40c38148936b0c6c8fc49b38c8a02ea4d8c8f3029126be07780e7029126b602e96ce934f07e40ff8110934b03043aa499988420ba4322802e932b26644ca49a3835615c24d0c4830ad9267e083815c933b3734ace8bcc933737fc1bb8dba93335c542718d26932b2b5c56c49918bfe00e47ef498d8a56147c8b3498b8bf617fc8d645078e82218a005d36710be121c0058506931331cc26f8c76930f5d9457649838b4e0bd24bfd4cd1c9e1874324405f8a4e017a47fc01f0042007431f88fe92fb138426f8e5892f7138461e497792ee138478449779b0a13dc6c149738ad621a24b5c6a72e2d017e076805e90d3196c24e405f8116062c02f45698ad21562405c3cb053d017e022808b030e017c0dad5a90bd5017e4b78e49036a180c324861d003e017cc15880b0d4e1aa400e855910d2259c3ae872b038e06ba434c73b0e72068ca8d405f8116061c0da8061008a180c4b786490c3a4cbc40586a70d52017c02e862f00e210843bb85b10b6a17ac4b383cb07860f24165897327ae25ac17f8031128e21a460347fd8ca61ff24b9c135067d25c62b5849c92df153c045496d8dd2114a4b5c94710d257844b5975112d309344b4496b9ab2138c57249698f2e0dd4bf0842e90d313e426f8ae315f62c241ba824d10d1259e4b38e3d09c62cda4b3c4f91651259669684df1a7d202e405808a92c710840f0819a912f1acc17e484f8d6617dc3a08897112a228c45a86730da21a74b44472f8bee194421b85550d66225c2e6884f26c21cba23ecaf119ca2f9c66b8cdf08fa314a4b0c0ab005d257e1e1814892bb06a40d2802e8f0310843c0875508212566301848f008a219a4a3cac509c613e465545c78b8e5cba072c21b0dc203940a4494583e2539a4a1c423029e052249cd601079d24de10e855a924b048c09887ce922f087c069814892233974488912490f711cc9f74869850a4cdc9e9486789965fe242dc85b09ee138456384cb1955216e65c8ac909be132c6564859872e5d6242bc50f0b26559a42ac7cf0595213615f80a6909701a40328148905f0c3cb0a482b8f325ac49c28eea8f6b028c0a447ad995215ec658478da67e31ac578837918dd003e00789168f13003c6714785801e5122311c00f0c4511fe007847e8eff003cabf4777801e3d523acc00f26f91ca60078e628e43003c66946d7801e38c2360c00f10b11af600787b48d5b003cae94645801e5cf2303c00f0d7917ce007980c84df003c13745eb801e521a2f3c00f306905b6007816c8b8f003caee45b5801e57ea2d9c00f282d16c60078f888b4f003ca81458f801e4db22adc00f2a71153600785ea8213003c084453b801e) (q (ReplayFast.packedGroup 6 0x18fc9ec80fb00120274048870f2cc21d644d7865b0ad625c49ee802b016612dc0c9875d12c62c24845847323d903ee02d8985001700449ec800b241603b4236909880171a9c9ec805b001600240768ca680171a9c02d80ed00221bfc9ec8ca7135208e424f871b187214ac28f800b0d9a11b42de920d23be44a49028095806624b2005d08f21264254848909b0d9a155435986d108a2002a008c6a700b603bc16688ff014e0044004829b0fd6025423980fb250a00acbcb409580b60a6c00888ff0fd603b407782cd014e3aac04a802b12270a8c87748ff80b6261400847eb8c7e5f22008d3d901da00440048938802303bc35380e70536244c076805b059a18fc3d393d9191a1fac02589a9093e02cc0558011045a5094a6089e711fe179a489c05b059a026cb9c8c388537016c16682a5122631b400480a701da0a6c741847301f50a6e15280a701da03bc35382a905360024bbc802b813a190431f87a70e1e1d64b3095d10786071c2b58a8f005606ba636c91300b6261631f8e972f910a6e3d386a7053603bc31f845b0dde509c009962905520a94320800f0b6623fc05981c708965de2489c913001203b49ec8939859a029c6464913854a03b4154805b0c821e9c16686a701de24e448994252982179c009884b11fe02cc0e3844b143924e6acc8f7108da3a0a489c6a701da016c656870f0e3630e449c805b0d4e30e438d870f054a03b415486410f4e4f64646846d135214ac939922724ce02cc2a7914504e62a3c0b1891292734fd415482a50c821e9c9ec9559216a31b4859893904e226a44c280b3151d32b635380ed00b64f642218ca798723232636d0b9097e42da61dc21929392a6e92b924e95075ecc87d4a2787260e346164545816200ba1afc9af0a8a26bc1ea835f144d24e6076909c90fb1054208832914f5213e230884f08b5214e93682a32579213eb9784b71d2d1776b2c82ad14b9025607690c080b74f6463680ed0bba26a416e82390c06127c25a864928b2182c36687eb0022015e84c846d24150046111801108da00d402b9253262609cc21b80950a56147c8c9931d262a58ac4c840118446440c8559109086a016c04a84bf0caa14ac28f848520fe443c429803901f200423f5d0c108da4a42366c6cd2392147c3e082270fd611b4901920d240e481421b884e8fd7423c84a909b212610d442747c1a10a11b48e346cd84460a94366846d251a4a2421b86510a3e4a4c427928a8d9b42dc85e90b9086a194428f90c3109e42ea2eed3d918da03b416680e1191a187ca8686490bba2a0c3669401250a43ec9279311054600d402a827325c224e40af818300fa462c3db87eb13211b3607d861f0c9217b4166950d305639249ec869d195a21f48e286cd2cc2194c15389af23da071c61d8939093e057c0c18a9b00661f042059695075660b23e0c2fb0652474c07b8f81023a0eac3e0841111461cec339487da7b232b430f82cd2a1a038415282a92d2e4894938928700aa09cc49c815f030601f443e9142950717749ec8c6d01da323430f82cd2a1a60ac724847319862a0c88e90c11d560a8cb3090ef135e30ec24f893902be060c83f8323083203dc65390cc998711cc30f86490bda0b34a8693d90d3a12bc6618e79210a1b34b308653054e26bc84581c71272057c0c18a9b00764e6442088a30ce61cec20a841106520eac7c090869987187c166950d1c920a9415490c31d065de4b3089af1272057c0c1906f0646106407b90af194f0ca4b4a4c3b8c3e59844d781c701de191435486a718765cbc74b8461093615042b5819a927359841d38a5d0df6154243ec7b70fd621f22eed3d918da03b4646861f0c9217b4166950d01c224e465385dd280243ec9279311237a00d402a8319198608f22eec0fb0c3e0b34a8680ef0d52039c9ec8cad27de34048e29661054e19144d785dd23d9340607082a52d2e489494380550632330cbc94939a7b231b40768c8d0c3e0b34a8680ef08e6033449c8a83237a44747559661063226bc654818d11f2334e24f8248927311cc30f82cd2a1a03bc35480e727b212bc6698e79210a59841538645135e422c2eec1c71952063447c820719c651cc0d783c3077658342ee893899c7152c22d4cd3854a430c84e831904e20922661c7f12b5e32a646f966f0aa132366468ca9195a11b48fd82a524f532b685a82a5211932a687d846d2601329e9328a14991b11cc232910318fb423c15290b698db60ac1668f84988f196c39c429b845e18fc14d845b0dde258a584cae3161230641f48c2e988b017c16e89589883108c04686f50b4e5c1a5e4cbc9174530f69e98c6d087930eea13965100b130e638787a7045e56644b187590cba571a619c3c71441270600789c10291309637d815b06ce0cac7384c0588b611742e795aa97bb0cbc53d4bcd969e2d4c1c28b5e977f09a413385cf1eb92ef63c68af1071e3a4a5dbcc8d193a0de46614bad85360efc02c42ef85de597a1e5c3cb0ab12cce0ad86fb05c60da2594c61d0df92c5612f802e96130f6c1fa8c2495cb2e2c6e883e91bf12b8e1f983ff07ce376a14dc29b05321764b934ad78f4a1d5a562c3ed07f20fec6174ab58d860cf254dd06b08e6449a54cc4112e6a105254bc0a32c7d2a561dc82f30bc2571a137d445271a09ba540c1f304020632529c4151502) (ReplayFast.packedGroup 6 0x2c00087a70d561a349e697c900b5000615a800b01da01640008241059a22049eb941100b603bc2e7820105de2b5c2e882fb281a08ac0af89852a1a0384bcf966116122b8c4d780b3025a10fc99d8ae5147a01445418a9b0066046c3df87b700fa09ec2399354856b002c076805900020904166888127ae016c07785cf0402503415a42ef809208ac1e7961f06560ccc54642b5af3e0a9cbbd4201809208ac0fa833b031a22ec231809d1d2d000602c800b01ce03b4166805b0002080415a89c08403000400580ed132e25e20b8c7eb05521fac152927682971e94355877d0ead039610089c0804f244c84c400180b2002c4c280e70bba039401395ff1d2e05c400584110756177420a832905f63e0c02582cd00b6261402c950d01da052cbc6815f01c22774177964b0972147c3ef85ff0002179683f847723511776013804b00b203bc07685dd015202cc0e895a12715177601395ff1d2e01640058939059a016ca8694cd02e2039c07789850d9a03b40a5978d07ae0bbc0c785dd0bca03322eec6d1176d0bbe07780e7135e4d8caf641718096002c02d898500b21e949e686ab0efa1a3423189af2c9612e49de40e5838e1ca2013c0e10016016c07680e700b2052c166950d2f1a0bbc0138f831db6057c4c289dd147a1ca40e385dd082a0bec000c039047a1fc43dc87c51706000407b807d2199009e02c800b12720b3402d950d299a0bbc76d80ed02965e341eb898513ba28540138bb701ca05c44d7818f0da31b440bc97d08f1b4f342f946d197c62f541bc8bd682e3002c076805912720b3402d950d299a285499f802702be0544af68171279a2a3451e878f194a51c43f887c51706046c07a858b1df21d9464b42ef80160b3402d80e701de261402c86cd2a1a03b40a5978d12721e949e686ab0d1a21bc23189af038e0bbca66878d14291b3604d8f85144654742ec84628297279c4cb805902be002c4c280ed059a016ca86814b040226bc02586cd038e592c00f95ff093e12e474b933308b613f42ed860b0bba10542088a7b05f60eac09a851b0da228c491489fc9463089c1528477242a484490d872f241d27f623b91cd24be45342fd80f717051b4651885ef13fa194c36849fda0de421486190af00723e024f3c54b00b126163bc878b0d550bbe00580ef01ce0b3402d950d09fa236c53182ef07411b461529087287a424a366c6d10d9a1172368d3cd1d2e1de44c289ae8d9b012c07780e72e26579c22f86ab0b9e1dc43d2938b149229fa100c9d5054a5dea0a5c99700b2002c07780ed00b60b340fb820100d6053c0a8814b14da3a7422e85df0d563bc401787710f4a012c36886cd0a89265e02c80e7059a0ad402d446380d6054423142b59f0a176404d951d19c501660058939059a016ca8682b500d6016412089972f8a0e9a4cbc059056a004ca068021003a002c0768939059a016ca8688d3125b237c2a2c92d08ee11cc963405980b60ad40358059001603b449c82cd2a1a15141d38a5d132e27064ee891308ee4a5c15192f29227244c860499780b60ad40058545074e0b34a86893900d6297402c80ed12f323fc4bc84770fd525e615282a92d49151615a8021003a004c02c800b01da24e4166805b2a1a234c46f80cd0a8a179623b92d88a8b002c0768059056a0084166805b2a1a004c49c801d11a6237c066847723cd0ad602c800b01de039c166805b2a1a1514115824127ae01242e7941108be11849e68e97184a1de43d2809d074e0ad40e1802f017e26bc103810b14920cfa2a2c00b01de03b449c82cd00b654342a283a70752108c4bc8645135e2974298836905ce064c172843f005e012c30485e50d561e94584979e92f315141d3897182b615422a2c059001603b449c82cd00b654342a293cd1d2e1de44b889af06ce237c066898512f228524c2c4b52bfe51549c5497988e649924b8c5510a86016a2a2c00b01da0b3402d950d2376016407780e72e26579c22e86ab2cde1e3c3bc87a511be150c4e08645087e273c2a28721a4c6476c15292bc8a8b273c2ee841114f606942a28a3e80b3002c1668f85127255ecacc84c50bb2039c04d951d110203bc076805b2a1a117c02c8bad00d6068439083a711be46ec4e789fc92731dcc77e466d849a19b2496d0d308e24372480c411082a0b8c1ea47218e4214c61b38f2306d1016e00580ed00b600aa048c5312a01016e00580ed00b65034880405b8016016c35582cd2de603b4048405b801603b4015800b01da1e9c3d287790ee60b3402d40238046154247fc8ff210a0a9c84548ff854a0aa485947ebafee4732368c1f714a602a405785bc8d9b07dc53588df237605c45468bb70ce23292013c901004e265cb7a837912f117760e383bb082116f615682a1074d016e07780e72202012ca068091045e026c7c2957b0bba16f42ec89af1446156c0d28a01005e0aa44e78ac501a209a4b39839715e2016c31d920881231b3436882a501211b4685b8477251d1b3636682a500b51b3623697cc8bbb4404025822f01363e14abd85d90b7a26bc1e281a506ca5b8401745bd8542070c2a8445196ae32bc1c88c92853739b42ee407f80fe1b8407dc95d082102469048477211d016e235846d212d00ae015931908ee440a015c46b08da4462008d7a50751002e353805b0f4e03bc076800b0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a415d7b71a260dd467a474b907a2a6c47e8ce910562da2336c05b0da201fc0008919059a19b410f80ed27b21d2c211938d0262048c0678a308e9750943a58ca5237a21ec2578965a14609c4846474ba84a18bc9ec8081237a12bc6658d071a4233ac3cd86e5049a5904b16466d859a00045ec8001059a01fc368805b01da03c4496862f27b259bc04091bd040312bc3a58d210dc63462078c92d284a19b4100860501e11d5e07786cc8e932704a19855716d10a6e3438e8704e63c02100c92d0cda4f5c078d1bd095e02069f790d280b71b4403f800112320b3410088db0102316463380f100b60a6c1988c5f1f8a30045a64331aade1d2202dcc591232016c44e91010a8a54341c88361169a0cc454640f1800202044b2405b98b21e6c48c807101e203a402d8b4d0722539460a81412a1a3caa040c20111b61b4403f800112321d5c040829b113a3004166940d237654345bac5510df659ca3abc20111b61b4403f82cd00020204a06829b17b246ea14dc001123203c4074804500b60a6a040c2010da201fc00080ed0102236c0a7885912721d5a040c92d0a89016e040805a925b24b4689838d16e924b61c7839316d10806368807f0002246410080ed177e24b4600c135151924b607688df11b6503400082cd016624b48dd8ede925b1544a86826702b224b25eacccf057a34aa5dfc07f040203b4a0682cd00022efc8dd8964925b24e4b3942018da201fc0008919059a03b44968bd504022a3419d91bb2a1a44025eacc5918ce31541bc8544840303b403f82cd00022594600821f14d608045ea4a6ba37616b4133965114d5300607686d100fe24b2100c21f27ae173c10049c19a2650cc69e49b981662f4a4b2cc6318b65e9c2c2858718d210245e949138f4a4f3207dc8f301f520f66898b75122633d2336cccb1a0e3484675866d16d51b4636886eb0002246440cc8e930321a9c3ac852727b22702368c6eb0d4e1e9c00089190e1e258c20880b30a921bac3d386a700022464387896308221bac4d486eb027608743d386a7000218fc1668bd508c21b44aca82528f03122c74b46eb80fe15ce3d388f70d55125e612883c80ff20642a5807f0f4a125c2b9840b0e5a000440c81770eaa16744dc457392ca20641cb85731c922ca4317807f080a0cd44378183043e125c3d2836b00020b344358c010f02302c3758c2511fb343c6668c6319e234f412688fc984b16e426f8d091a565d5467646eb907a1baa605c0d527ea041416e852e980328ec293825282431a1c09049658a9e206640c83a90a9201fc3d28001123220641cf849708161cb43aa83a90bce1a345d393cd08b6149c40fc0ed2201206603f87a5059a21bc1948819074e108c355881f123e15440ad86fb1ce216cc51d950d29824fd4b398c02903f000440c83a706520b342a88bd91ce1206603f886f0f4a1c6c35546f799be33745f3857d08711bb66898bfb1a6e1e842be95128dd7343c5fb8d3d0dee33fa2b9c8db00fd125e03f8409092e0ea41d08423029e1e2a24bc07f0e3654b42d09818882717642f086fd082501fe376854b06d61bb424b901b206210541ce839700022464208842100fe05dc60082cd0ae61bac4b289af031e20645fa8d0f17ee358c6994819907a343c40c8bf68dd7087c166800101aa3a5c9fa868f2ba212d425b844d2a1a063c2978501020a1aa43758ccd18c633c440f8d2e8dd71bac5fa8bfd1a8a4ed469c46eba4b21baa600c4110a9600044dccd170842087c74b93f52ba21b4423081ad0bb24f7203fc21f01d2020403f89b8892f02cc24b483d907a5f4a3c5c1c7135d125e376818302ee125c20684210ef306844d74497866a071c4d782530ef21e2c24b4bad8c4629b2376cc010822108420a8bad01da000448c82cd0dda0e9c44e85510df65e9442b950d27ea008cb3991010b665304601c4bb003a21a2376c5490dd92a6e7cf8a9b16e2051467846ed800224645d68c0108222e9c20a8329206203b47a28f1126665abc880851f0dd915ce208887d035a1cdc2c980a70ae530060598bad975a0e9c1d482cd0002154437d97a517b354345ead3f51a2d2ef65db8f9f16e201ec6314bb796d201ec62c4bad8e361e9c00093cd1a2d0a6e49c829a974f1e9c353871112c5181e0cd86070abe311a3a5cb6b1a0e1d2c6904ae3829e26ba1a4cd0f1a16344c1a48b6895373e7c4778b70951f092c34380ef135e22745354a83a46a09d495d4a7f8dea14c20d5c1ab0add29ee8f990eb05024bba531cac518060fd4605443f832610fc0eb4a4987ce300a51fc0a9015e277251ec2e30799162e2c2858a946323e44fc4a238792042c17c49fd87b60fcc60049e78e6e56b24eec423055a00bc0a4810b06d127062948252932f32741bd8db0903f093440f49798f2a51e2489c14511dd1fae0e387df921226ba3dfc86d29bd1ee65ad8c9706ee321a3dbc3c30822068ca044765849a0af23abc41508220b8c52b445d8a96117237bc79b283d1bae7cf8c9b17ae1e643b246d18026592c00746cd84d6004cb25884a8b17162c5ef448d891a3a5a15ac199056a0e041c48ba6856b0ad4578462da6de55f22eec0451e15118e37b862c866748dc8ee8275258d0bbe13c827f236d0ad61c9838f16f501f65ec8c9080b701fc4a140598dd6258a028c4210291002e99f8bbc8003) (ReplayFast.packedGroup 6 0x4c69e988350f9a3e7c3d08cc50262550a0b2c16500020d7c68741658a921a1c9fa835f00b600040b2444f96ee0fdc59e416596e234bc6938211089e059469f85ad1a2d1a1e2a4868686bf1524000868727ea5f4c000836b0d0e4fd41af807b0d191a1e3d389850d0d1a3626f8b6c8d0f54b43c6449787e20fbc5fe435fa7a620d43e684df16da52ec692426f9a7e0fc466f416586d60fc43cb8cdf085e0e6441a87bf19e104c60a381b717e503c62118687049a33c202dc00100b6318c000805b18b254ac3d0883909d6137c4478c5b18ba0354059947317a624cc630405b80b60b34000816506be03b424b821f01e24f64098882b0cde4e34a86852b143904c60b280ed092e03c49ec8131043e016c16690d123b6284413992350a5609ba24bc0ed06be059402d8001125a43440788a11281a180c8ed827328b248d21afc0ed092e18fc32086a70f4e059402d800112320b34346940d0d9a19bca1294c10de2310400f896306be331a337c66f04fa09dc8da46cd81da059402d82cd23b6434413992352a1a1b0623692b68d1b03b424b816500b60b349ec8a11143a543443d866fa11609c4850449782ca15ca198c331092e47d413e90ec892f09fc141908a86634aec8ed828121a109e613c90ed04ee491a13cc28304f24282100c20123b646d413c91f484032a0c13f8271248d05960b2805b059a03b407886cd02ca03c419880ed0402060c24b814f08461aa4353805b000219bc3bd86c1135d19be211982b123216cc34686f4892f053c21186a90d4e087c30f8649092e1bec738885d0b66003c36844978c3e0b7435486a708b629b474b84970a5e159c60544978392213a100c0f127b205941d080f10d4e18bc19880ed06d6016c16680010402060c0bb866f0b661bac9fa84968dd7392410f861f0c920d0c368801f001e0f2417c46d1843e509c74b95d11de215aca2a83c92fc919bec158e4900b6000448c861d0dfa1504346866e866303b40b2805b059a03c419886cdaa1a5164346c60314390cc60b280f101da016c00093d907520bec1d3842306d615441988e7105ba14f4196852f0aee2ef4877908b2fd2438a336d075226a09cc8924413809612e44f4435f8a565ed2198d82b1c921544b6680230df6056c3ae85b30a621ce2100c6871d1a09cc78241658e3603c602d80ed01e2016c166950d140103c6bb58081a81a5e7a03fccd719ca5b1c5f3405b80fe000402d808118b2314c078816518ce1e6c1c28429106a20c4463880902460804317962d0e16315436e94cc840301fc04080f1000205946338c5900b6314c1c2879b085220c440481230402315449c94cc8403000462c83850f3610a441a88c70dca596c6348c632f4e08042d68c5a8403000426c858718ba56f45e941658a9e03c6000805b0102314c62c807f169a08441c18427106a20c4404812301e2319c3cd87631f8a1d2a078c0810002316402d8c53169a0e0c108842710622024091807f01e2316c0b28141028a10c462a416598a60e0c1088427106a1f340b281171371048e00082cd13823142078c00118b22d341c18211084e20d43e680f102ca051c2a48c5e81e3000408b8bd318c65e9c26c858518ba56f4634408180b60cc4354808101661054205872d2c190206040821f00fe016c198824301da04c4078814f271a23e44d740f1810201fc02d8331048603b409886a90d4e048c0008919059a039c3f58415081616c4396861d14625174a22815106be104c7c2408181da0cc4353862f0246016c03f800112320b34496808101e2080454780b3031e105420585b1035a2d1436e86fb0dee19b4b3386ed1a7919b66858b690f962fb2100c00112322274121813105ce0d84b4a89ae81e3020402d83310d4e048c16680010166105420585b10dba24b431788fd0e9215dca204081824601fc02d8331048603b409882cd01e20204a60801302ae592c2e34081800224b431791bd2cde26a4100808081e3000409180ed066201fc16680f105ba4fd43364667981213f2198c05b0662533c2d6d70109f90cc602d824101da01fc16685ad23760cc43d286ab0d1a1d5a198c2cd00fe016c0768331237616b420a840d043a0684a9686cd0bb23e143c5835d07a90cc68dd826704d229ac00e801f0bb2176c0f6821d053a0bd414dc6670829048e02d807f0dd6090c076812302631a1c14d827704e239e2091c05b0dd61a9c000891902461a9c0008919081a07843ac412391d21d6202dc001066201fc368805b0c5e283c5a6821f18ce31643cd891901da2a6c1bc8c55029e21649c68bd3022604c4091820d019e10b44a18839031e22ba54dc79b085220d4463870b0c1a1b74b238c54941f00046338c590f360b346288391085220d441888c71012608c62f96b118aa59bc4e0c24b2a1a0af49fa8c5c8e97317cb378c548663016c31786d100fe000448c82cd0662311430182dd0c9251649fa861d0cda1d2c4968497107b22741b3474b8a562a3224bc49711f919b60008d1686631b4403f8001123219b40768331180224b2246c46d23f50cc6076866d0da2016c03f80011232123460084230d521a9c16685512cde1bec198950d298216cc4358a3b27ea300a246c0ed0cda01fc000891918021b4402d866d059a15443178001123223f43a58577184a4fd422b848d0162283c017474b977a)) (q (ReplayFast.packedGroup 6 0x314402d95bd18ba419479f8289075e5c6a060c00100b2318c62a8b4d18b20ddc000805900b6316463483f717a60fc46298f9f09d615dc2d6405980b2016c1eb8001059a030468781431a261e640b38cd703c209bc5f683e3064e33e2137c0010899078666b8d1507ca0ff42108bed03422b8c6898cd71a2a1b3c66481e10a96342a0b3c0c100b20a3413d862f000203041378d151a1e050c6898799059a332402d83d719d2059c12688cb1186223c40482d5057a2fb4ade8d0885ab083c159c2b32fdd0a362a580011a1e0e5c10f84df026a34249b582d527e90a1e0a780ed10b109ee00080c10d0e09be00080c102860164687821f01da09bc09a936a84df344c31d879902ce232c275888f1a0e13540598bec83c3344c371882b19d21c1c126968282cf344c415962d19d1030602d800102860784354826f025a03040b3872d04f6337c1ec8cfe82cf04b41eb875b0aee3e7c2d0816684df0784353814300b60004166982b01820a341eb826f04f620ac1c78c2305c65c0a13dcf9f0aee0b820f0c14300b60f5c00080c1050e04b40f0827b02cd07860f080c0851b56f41af428791b60302137d77317ee34f42d8820d071e1e6c31d86dd2cc903c6144978e8183050c02c805b00021b3407886ed092e05a410c847d071e10bc7cf8835118e18ec30687090e161d1436e8bfd19ee295c1ee80c081e3050c02c805b07ae0004078812d025e241c1438f9f04dd0a1e1eb857703fa37940d083e4825b0e041c78af081e3050c02c821f00b6000448c82cd01da04b4484936b10560a1c6668d3f01e20f7c3bc8cfe850f3e7c2bb84eb03ce155a0b4cbfb07ee35120b2c3dd0519050e2a7805882630fdc5f340c185c6341202cc05b07ae00040608d0f00b234543ae859d09d6341a02cc0010182343c5b4813100b6246402c8bed0b120fac67c8539174e0e9c0b486fb02b61bd202cc0010182343c5b482130262050c02c892c828700040608bb71a1e1e545b48213059a3324098862f02ca344c0a188e3271233a4685842302b626ba0b2c21300020166be986410d521a9c00089191d2e11ec2758d070f02525402c8d0d19f215eca688875081d0306098805b07ae00040b280c1050e0b842bb8f9f2ee60c9e3968ad685c30f5c3ae40c1925a190431f80c0850f05940f0d5bd00020d7a0b2c05b00020594376844f00f61e841c68cc51f3e06dc26f84eb17fa2fbc5f8949517e90596098805b07ae000448c8165125a0e341c0837508f22d8c5b281e113d9059610e81310c5e016c1eb800112320b340b286cd05c2084421788350ff6231c1438ccd01e234fc69e834900f65ac41f883df050a33c466f8cff0da20c9a143c00102ca1b3402d82e1042210bc41a87cd043a04c448c82cd06be03549fa84eb2a1a187c14386df08ae0e9c37d8a3e82cb04c435486a70c5e016c0008919059a05941088667199a34fc03d83df12d233fc67881e10bcd199e31f86a90d4e016c000891906be4fd427582870dde258c2abc0b317150a1e06a821d08c202cc035855b1715059600082e0826300040988b6902ca343c1438bed0a72345448997d28a73084c166800100b60f5c9e283fd07d6137c4458cd719f234243e693f52be654344948ce8889b56f4be94287800204c468784eb0aad04c60b2805b07ae0b34000844d125a199c098853912261a3413d8d3d199a5dcc5fb879b11c60fbc6788cdf0df65cc2098c667168a1134000892d02ca016c16686cd0dda03b4098842f1f3e20d441888c710121d2414386fb02b659bca8696730a891d26000892d02ca0b349fa950d0def46eca0685448ccf1134000892d02ca016c1eb82cd0a721bdcade868d04f634f4666879b11c601ec31d8cf121ba056c333427b84f63e7a346c68d16e11bde29c844d000224b40b286cd05c2084421788350f9a0d7c36fc211043a016c166800101aa4fd4a86966f2f9e05040a2855b2e0a33da29cc551089b05942b94131889e0e34376807b02610d7e0598d16869334fc03d83f10f2e0f7c6628cdf19fe044c0f342e196e23e7c059835e82d300046858b691a1e084c68982cd19925fbc0b4888b1a1221b49fa844d0a7109ee2bb82e082d32da468581471a1e084c689892d2fde0d2444588870f9a20240b4827b0579155e0598d0685c31e9427e877d0eb50a1e14382e119a234b43b28cf685c30fdc3a282e117d10d7e5bb858516d50a1e6678cf5049a2f520b3ccdf07de2fda0b2c16500020d7c689863b16d201ec1d3842307520dac687879904264e2468586fb02b6059c37b8bec82cf00046878d1306d626bc343814380f6084c31d87992712063c0d18d0d0af6103c2ab888b110e1b7c3e687fb118e21ccaa18167050e1c24a3d81431d76232237bc6870deb0b340008cc916d2344c02d868107d6221c67c88090a62092ca8682bd27ea3422343c8db1a2911e65bb83df16cd0d7e0b286870752016c00082cd06be236c5a2836b0d9a113c2178835109203b423c8f9f0ddb5b4c69f4479874e056c37d857708f259cc8804479874e056c37d83a9089a543429e8e710a620cb4611852f00f618ec221847886bf05941d3868708460ea402d83d70002246436880b306be209468b46eb828e5f3a368c0a9015e07242de89ae8d9b1e6c3cb8d448d0f05942a845ad843a02cc09d81e717150d7e10e813b087d) (q (ReplayFast.packedGroup 6 0x1bba552caa5071e2aa25afc6d1173d2d5e19e95a506890dc61b884d492f301b4333436d92320db4ac144ffafea13fa250c4a125864b22427d1c1244209cc858482b803e25e2334c82b2f75113e6328c690cd2316a226c44f109e11325a8c65d0e710d9ec18836686e7321c65d837318ed2d3e34780011de2361a59ec25f059d2c7e11780470136566415084c696333a8c5654a6d8c3e29b2137c4d3132904b6096826f19ad2bae34d8f7d01be6012571cc6309f22aea562cb712aaa2dca54ec4d301ba53024b0c0b112c104ae04d95c7025607021b3d66f08b657b4313836695371a6c544c0df05952a1e54e8acb07222b02541c2bf059d29ae16582ce90d312ec04e8868870f0e1c6c3402791fe009a52bc2bf1a9d25e600e81af1095214e4299094911b214c84a8271214d214e13e827723711da615382a923811d3e5d8866b17691b6e16782d701ce0b2a36ac85323d11a9608382f88717026c05f4387813a12ea09ec6db0b821b52095c13d025508160738204842719ac10987990b121a041ff874f12f2223438287690d490dc61b88b5f06e62d421b8c38b06e10db61c3836c94ab026c522c2c32e71246648c8a4516f60dd45bc4a45871a0dec6b0407596c601d45674a31a48647aa517c27120d9288e0a984309437212ca604a0f89ca2e22506c583165d27f63fc80cc93f7436c3a090de939b187c323492f81a65b6a445d08921a20aa486f4425939a476a1c4c10705ed0e06497838111150dbeb35961c833306641c4836e82131694084852e85a31094167c2d1059d27b6a1084d09383238c08b8780937325f472084f71c7925ee01f945310a913d627a975c92d317fc996495392a60b5a168c00105a124461a983bb02912226444891092c70c148fa49599d6e13424abc00112a7530c16748fd91fa13acbef494189d6364a49fcd3b09be34a23c6c7b9191213943c64937839a071c0a4485d81360f6226acaf110ba2bc4635837f169d041e08384d49267308450697c6922712ec2698f1486db2d441b68b5290bb0e4c42e45958b2a1ea21c3c38718fd042e489810a925f335c5b1838d18a5042e5be838d1ad90146085810700a20bca496c8d309350dbe1b78b9086e306641b88c8a87030e1c1c08b6892330e1c1c0836f1709245e5cf8ba509ca2e8a489c38707022e72469c657145d1efe46987be91fb328c27b8ca091c75d3c5dc84df178d236e38684ca91a74f9458c84e71c2922beb43983715d61394576488bacaa2d32443c46523210ad615a8bcd110e0e44b8448879dc2326a43ac3ff07e635ca42ec37d16f121663d189fa909f0e341ba8b929093166c75b444d889a113a3f5cb6b1b4a316a3b2c7eb16ba1d9464c47eb963e2a223efc5d90ba2191a3e5c345150e0d021ecc65d29fa0f6414f47bf962e384c2748e268f2b347c27b8d1c8d8f1e0c3be86c70e190c1e2ed83068f1b2d5c641837719251e06aa9897b18910ff61fe8c808ef330dc61884e518691d961c88cbe8ec7054c52e43058ec60c74182915a8ec74a7c185917a8eb71e9c4b14309861224ba3abd7212c791d2e3a58bea85672b14159474b87da27f23a4c5fb12811c762c38956879f1cc41e741e18d860782107c20f27891c2e4ac805e8e13109448b42db896e0b6a383c6c314451bd600088c48243092c09046c9adea1b22377c39316191bb618e831f22dd1a1e0b48d128a3324b492d44a1895e128496744ad895a146224bc015127d0ff69e3849687ef1a1c1fe83f107ee301a366c3652dea0ab2346c6cd0d191b7e76c8674895b12b425892c88dbb0e445eb46d1871e0e345dd46cd97920e341c98e068d1b325c65d839116b50ff66b783fd18511a1e6258e0907de365a333d6f511a5179e96292cb08d2436a2d6cdc71435155e5e583771b9514e64a98bae8a334b5425792c489ab042c0a443cf85d60f3a24bcb9d06ea2e1a23fd3e3085511e63d3871c889f265c5d4444d94aa2d82207c20d2eaa599c3718c8487d70bc428c82f287bf29f41a143d9878e0d0a1d7c5e10cba2ca40cd435fad4614ba1a4c3f118d10b86522819a80ff0acc03f42d591d21202098cce50262335a166c3e51a050af600484b70a5d0ace24b96e71a290a36ba682f080ff01fc66f42878dda343a13dc0472b6509be1c4812d1a2507861de82f282cf004c42589e92c961d720a1c84b04d5048e05480af005d03c625290f48183154429083b480b7113c5b44059882a24dc20640018002016c1eb805918b2030407881e118d2059c211828715c6314c0d0971881e3000402c8c5900b60f5c5a6826f18d2059c02c800104de31a462c82cd18a2016cade8c6318ba048c62983d90706315c9e9942301e220c2091c00100b231641378c6918c61e8410880c10846016c1eb8919024610bcc0b836b18ce27d4378847e82470164000826f18d2318c62c82110182016c1eb88391062223c40481230286051c62f966f07320acc633426f8182000402c8c59059a016c1eb83f107ee0f7c6298bd318ae0684171841a8183000402c8c6300b2000402d8c590182078463483d702ce0164000805b18b203040f08c692b7a317405984d918b5078648c83f707be2f4c62b842103421f7a060c059000231545a6814518b20ddc108805b07ae318c9e9883910622024060814302cf2f4c1ee832718ad050e00082cd00b2) (ReplayFast.packedGroup 6 0x1fc3618a6287f729140cd413987da0f841fd8dda825304e4094802e94933f84b7d49b583ae06740d1851a8d8721d403f42f1820658e436182f082fb05f40cd495992b22a6a212c74b1aca292466b42c985925b6a188c42506222a144da9124950b0c54189912e884b1094376c6ed23d60c8489142e18ee60b8210bc2172db90c4618b8311063245fa1bec38f06fa2bda2c0d7110b0129be97a847721e11b169b484cf0d2e1182087c6c5021e1c32105c061041513ce268950d09e51c36487870d26d1221e2388886821b04340174a6b921e134a521c4f7150927e64fc8aef09f2364a4fcc4fb09ee2bb2210c42105e1279e017890f14dd1afe31386be8037243c00d84ce92ff25fc2388473223526160e58b6c8b0338ac2c08e5087bf0f7ca5584628f7f00dc01d906a89b7134426d44f3899e133406e97ac89b71efc27984da87930d4c1aa83c90ab205224bfd0fd08ee4c3a492c787281513d627c84f71591136e27a8b2309b62c922bdcb6116b215ec5ad490f81b2243a231d05906850aee15d83a088ab4d1492c43f188aa118a0f5c3f103d5222e2ff8f59047d1b0e3619536879305241e4838886d30ab41b4480b924e365a3c3c1a30add0bd60868fd485c31dec3c1878705c1014602882f48f6b54cc9a28a9a8da30e5c4a6467d825e50d2137c38f169104b6096826e8aeb196c9f0445d8da237fc1c98b5e878f072c4d94385acc64c6c981846f261d0b7e051880a82fb19741e382df0dad04ae2418574809b04ac2a7804c82570134095812f009a04ac1c2821b271a000422e812b009a086c1c2817d271a329222ec4ef09d61172246cfb50cfa06b44f343af9586213c27c8ca0850f0ebc143445d94862cd21d7c3af1c120ffc61443af87ea0fcc625412b809a000405e83af025624e425d94cd013a3a048dd8545163213e4be843af809a0ebc0958985008e00044f78d87012e27e21d7c001075e58dc0268945096e07a4000812b17561174026447d8002251a1d7c3af0709117622e9100875f01340958939299a00044a9800b0cd20b3c3ba87a52f3e11f44e7971f23750e16095854484df3164633838518a505f610d8001118a2b8a04fc09f0f6904ae0958001017a01340978001009a1a9c0be812b031a51144a28a8102a22d5a095c17d009a00044628ae3009a05f409586a7000209bc000848c84df0634a22894515020544536826e825701340be8001118a2b8c095804d0d4e4f6400083af091a2514535448d9b0e027457343af82fa1aa4353804d00025664a23818d271a05441d795c71c92002c59485b30b620f04445412b809a4f6400088c5025617a4bac412b82fa1a9c026812b059e11f649282ca825700045d586a90d4e2314acc9447031a4dac0a883af02550fde27584ef15b10d26a3b87ec83e707cc246908c83e71194239908e82fb013410d81f10d4e0b3c72482cb02fa07cc2058415296a16c4a2b854b165107ce0be86a703e20b3c165982b009a086c0008bab2b8e07cc005945712fe59bc1e385cf15ae11841fb8a1c83e707cc0be982b0d4e07c416782cb2b8e013410d800126fe005c5d582431c921aa423e82f5078e59bc2da8ad7069211842698b8688fb086c0f682ff286211f4445c88b10f60d220bec6a703e20b3c165804d02fa60ac9ec81c12b8d2d5e53684d316212b8e09785e903192abe3228d86950f040c3564a17942e2abc5a04a1787e6285a377c74115c50f4e3778a8686930d2450843718f4e255a026c3d3009a15ca1a4c37118a60d2462c4b5196ee5ba468a45398a7237ca558d2d725b61d1496a45578aae3822467c8cf16e12abe1fa8b4a94270f1c5a848cf9a1e0ddc67844398f4e0004462875b0d5905660ac8ab087ef2abc27c83f683fb1194882404d87a61c3c35387a700022314168819b059e013450c84310b4e07dc0f781ff119e1974296404d87a6190400088c50c7e1a9c3d3870f05a2066c24184530eb601341b68243081a1dfc17f81fd18721b520fec2cd03fa10e2026c3d30e1e190400088c50d4e18fc16884530eb61e9c0cd804d08224f640e881d514fa0d02026cab526b6013400b8a12956b2ad45ab4b3f8ca62d8a573c52909752b8e5b5844495630374ba94aaf955e2b9c5584ad5967e30345a0837f18592a2600093cd16210f4e65483d29453194c73943d38a8a4f641e9484f89de13ac56343d399520f4c2a245139a3a13e456a43d3859e0b44c1586a700020f4cbad851305962a2406d9427128e46f44278995054a5912289c7f9152e0b0451485b287a70b3c2a8800107a62b8c36a89470582026c16880012a66134428996610a7a1504263852f0b660af473543d3859e1a9c00083d315121b544ca43d3859e1544b3782d130561aa435380010136571c1608b8517123f2c05e8b1113060684268859b07a52e262a88b872a66134428996610a7a12dc263852e970f265443d888a970b571c04d800110522e1458888572bdd2e1600088c5104a04aa3b4c4730ed12df65ed83ff19610dc61b88c9d07da31ea5bdcbdf07fe32f25bccbdd08292b96572962296db04a40e2800f005d135628a95f686e30fec1fa8c6e83330dc40cc84d496d74e8c20f48298a520d123b4d26525911c862c488288dab1b543b4872096cb28641b64b638bf655e411f4aa9a1c20c8c8394aa5895e438a377caa5071a)))) (q (q (ReplayFast.packedGroup 6 0x2660768098819f5d1462440998a9e000432582f30132087c1b981250266033c4a1814f08461914345807f02690efe03691008353038442d4135826604d40a782cf04be06a409a979f030614a4084950929990dce04c814f084626bc16786850a9601fc1b98f9b22010dce1b98099059e053c21189af01ce087c2a5864500020efc38384610ace1764ab083c5053d0efe03f8099029e087c2a583730846039c32280b113ba1be4491437381320b3c0a78423135e039c10f936b00fe004cb9781a912160424bcf409981da0262159cb2b041b083498785f7261908362f785f1262104c618e8b8282130acc09840998132064c03f821f0a96083409a8373151a251454094451b3e5cbc1a28049048a1c9419f85cf0ba6026cb5482f92daa04221b9c20d0a9e152c04c800102ee60841b98049048a173c2e986fd0092087c03f800101ce0b444d7840f12161ea488082cf009209142e88c050ace36dc1e595c686e705dc10f807f041a04d41298645000260842a7854b0132039c16789af2202159c522834307be0f6408386bf078a066c2ca81ae841b153c03f80010c9614d40058544813303b41068135013201fc2a7903f0002192c88089d512fe15149a2868906320dcc27b8c78849f093c86584712191093e23b84732549083607680990a9e01fc000864b059e0ac403b8a8d0a8a2b5c2758ca48133039c076821f041a005404c83bf026a563412743bf841a07d404c807f04a61ca2106c21f077e09ec09981351f06167410643bf8002087c2a5854f00fe07d4129872902ee21d451b8a970ec20efca1085d90bc2022437e8a3b0976135a43ac0010c9601fc167854b0ace44023afc59d13691cce986870988ee43ea098c87502611c1ea9984d68cc31f2c20a45e385a226da2bcc27124990c161828ead12c50f8e67c83e317d915b6000864a8acf3e6c1658a9b26650f7e29784630ace0f7a037c06f01f506a620583bf034a06a41dd8b1529f50f861f0842482a3097cab0856c80ff054405480b3015e04bc03f821f271603b4ad042f38032263c27b899282a303b4025889f043e01fc1798151029a07fc00095ff0a9e14ac32586c52bda15e454684d68af308c42f1801923aa25d2179c52b031905a60b483f507e6313a03fc0ed00fd0446168814880ff01fc097821f0166044411889090a4e4e2c2e980e703f71ddc17981d703f606741c4839705f10bce19481c712860bca088c07f016604bc10f815f0a4e05dc28f89a92716013c2e885d70222075c483834311121d740d085792b8e29ec3af8cd909d6337a088c0af038e0444067863785a224da2b6c45b01a1103e1688a7680ff060c03f43cf8902192a131d56728420a7c399856c841b0b44167901b0816093c39681a9079e60641d0407f841a091c20780011e92062c2a5852706d6098c3ae807f2ed63e6c5004263841a103c29a81770a4e006410f8001059e034c384804b04c517ce27b8c76881f00047a4820d031605dc2a7852706d614d410f8001059e034c3848099009657fc26883cf0eba01fc537898912fa1b3c71f43cf8d0a105420595c3146a069458a82ca84c7105420595c3146a06940d48b150db508360009821072e147c0c581770a9e152c293940d041a0d0c20782632ed6496416787090e0e1d74aff856d14860a1a131d5850326087c1678a57058e034c38481070e0e026402595ff005e15b405f866104c606bc22383cf0119103e00082d1059e1c2438395ff09a21d74b4887a9139e17cc500420d8a3e05dc2a7854b0a4e57fc07383d700020e5c1b5821f05a20b3c0a484d1081e2bb471f87812cda083455c93b515de18ecb3397550c6d2bbe771887c957318ec55c4aed859e13441eb87f90ada38fc3c0966d0c76083455c96672eaa4ed431bc6e31b79103e0c783d7000203843c08637081e05e44be886f0db63e6c42d4637800203843b08a9710b6176422d440f99762f7c64b8cb90c6e103a4b4c23d2f2625a2573c41508161674396981895c71c241674ac9aa922b224bec97d196129ee53d91f3253a45e479d92ee95735d546fd966694c71b9457e4a47948e2a1a2cdd3cb06aa166a246c2a524e104262468108949717641309561053e16ba1c3c387017903c607890fa936b14bc17a84ba93070c2485a494fa23a12cc88b4927896612a48cb487590ea298a03fc2b300fd1cbe462802f0e5e02da210c42113050f1e05e8047078d23ce4da852e886b10cc21a92f890175e6c5cf45798af2202a2c5c5890b0e2c722c2cab71566161455c426584ca1b222bfc8f3149515e64a789270af236421f2c58b15c62f92020c3e5008230d4625857f18852a4610a94a301c525464a88b2f15ce2c5a4a8ca9112a12b9e2bf8b3695c7161c65e4a918b0a15e459849a7971a5f6a4cdc2cb134e2152397c8f30221171e2e3893a8e3b12ac39743f987f2266a064c1fb01911606a97831087cb1c742c04309854e0c2209cc13907c90fc634b83f08cb3165c26a41378f2e04da164c659059125ce052897293272314000899294bf087452f4a8f845a2a424f1c22d13c528fe10e8a3e887f087421f4a65845a2a3a4ccc6f114c907b61188998819307b406449358b3224d2476c30f11d92b5ebe097d0959334fc699858317ed2a16522817c8d870c4483182fe87f30e44ba043e187f21d2c1f08c1880ff) (q (ReplayFast.packedGroup 6 0x357c00f86d70e2e1aa4a2745818bf63bbc8bf89370816104417d873b295e08fa2b3c47308e2420426391aa8a77131c8d58e7b0a4311ac8ca44c782e60f1c8c6846523290f1e0768940870f2c6c5538b071f8a2c4a0acc98709c613e46c140c19f362a6cc018566814f14ac294838705a2072c0e288c5078e02b4094884b008e261429481d12a1614ec097813b0a561484053804d097603043d3871b279a0564355428d838602620acc77d2bee57aa053c3c70a5614a425d82d1039623140568129008e26140e8950b027614844a281592bd254cc535895b014e1df4263953702ae0a34363968f0b0227e20acc3c70a520b440e581c5118a02b4094884b03a2542c29d812f0aa20564af443c7808e02ec04e82d1078e07fcaf181e91621258e2c48a0c92b7231416881f103fe025c06e8129155d25164a28d870a5214ac04e84bb0179226e44d804c928b04ec12046dd8dba2f8a229d5092876114a48bc2d7059e1a4416548d195624afc95c874125790fa60db82cd8076047ca0993aa827304e41668d7319ca0f6c6b542cd8e760b341f483f51ac91eb616082ce8e5f1eb4655470b899a0b2426746d18342100c25b8f7885df0bbc199468b80fe0ea22eec68d09e21d922d3c5fd0db10f262d383c8884304ec1a0420f911e083a148c291071a0e4c6ec429197360e3c5ca427f80fe000448b42699456027a090c77b0ee60484134427b8ee60d5421042758f360e3cb32418580f608443cf86392fc21a2a0c0c6a10b7d05b618d841882930a0443141198da250e2086c16d256205240c288c512c64764086923302da4ac413a85f51f4a11c423592a925560114031808502be06040c3818b02ea457494d83170c8a00bc079895b023106160b692b1030a11ac955418584f60614954427b82da25120c2c07f02da4ac423b85dd219d05fe07697f282db05b40c2817f219e11cc95486030c3e0b744b5854909fd06160bf90cf08e60024954417f82da05ce076803f2fe505b6955846525524aac385846d219d04360b6810d04ae433a086c173021a4ac431084732552180c3244173821a4ac438d816d859e0afc93082b11d52433c959896323b24a6c13e816d006a17ec152865304761fa49b288d105224ab4047817304f645741a094ea82e712d423992a882db258c8ec92a3067a0bfc1518c52821b04340a4c477219d043616782c51f4a05b4030822d007e514c076817f02e606144a1872f021a05220b6c2cf058a258c7d2803f132609fc19e816d0681264e94d82cf058a258c8ec8fa505fe0c5c8ae816da8a603b4b27816c84ff0b3c15f926112c6476494d827f007e0b147d28c5305464a8ca2980ed2c9e26da4c7c205149126260e882052c6525f6a0684ba810b018c04249758e360b724b1d3d92562503423892a892bf3de44a6494588e24ac24a1c9bd27bd250673d870a8bd700fcb278497112217aa1f5d395076a0faa493c77305752426425982691770c749c7489f858a2a3a43fc21501c521d6045804c8a8315045d647e58c060eda253c4a7124e461c25591828f3b456425491548f33275c3aa43efa19a431c3a190ce87db0fbc1f685de87930f2402847958ba6173c73042d58002231438882d50eb610323b0c75d29fa60623a9c07f05ad177e2ef8bf68e9f1ad407b8a088d170e3421745df8bbe13e40008aac81d3000407443a58d16066a060c0c107490feea7e83fa8217042c6488b55070631c2149c65305251d2e5b282b48ac301fc00085608d2b1a540c946bb8c621b4a14ecc7709f22af2117c22f05420a7c14e87cf0eed03f635d80fd04a21f92187c30f2c3101ae2a1806a810f005c00f8086889f0e9c61982f884d30d64134436f86de113a392c741027a3b649bc47078a86154237ec35712be0342106c20d26224c1c8c592a7250a10dc32a83ad11d91be668484e51a21081603f82048dc3168c3ae46898f321a2235fc4f72ee5049649981252ee51a2e32e829c8d131e746a0444b8c06112a342cc3709ee30d2311c62309da2502311cd7709ee35e22f7c07f000227022efc4f717f1172e4f881a12af5170e43f844a8b2b12e43ae45598136547229ac3f31bdd05a60b48e0f07fe30b222dc45b0f29118ea6390bc88b713ac2768d3a82bb012c4f489ae80d701ac0ae40a386a6028c0a4442580fe000451c807f00021d3a1f1d6ed1a210496272812507c630741ed8c2687c70f9c1f98dd287c31d2c1f083e3084910fe03f800115890f7e5108a7287bb169c509819a87b3563c68a43cb844a1c721b9c5cb0b8619ea113c2270e390b8618c824884a7188c2304133814a04cc2ac4245982a09c453c421f93da1ed20fdcaf119be33749da8be683eb2a2c900418d9a964e420a8c22d00da00ba0a6d26923ca0a9496a41358ea6523a099c56b093504966848bf107ba33f2074cc6309ee3192068c2c7149d028e05183c51e5e0e2204cc2e10a8d01fe03f82d101d202644db82f30dc101fe04c80a9015e087c097854b00fe03441158909117609140fa85d311e6072457140d18a9e026405480af043e04bc2a5807f000203440c688bb029a177c53a892281a3039c03f8099025e094c2a581770e5224dc4e981a308c60264097807f04a6039c0bb89d30e52068c49b843f02ee039c2a780990166087c097854b07420b3c12f80d112b2054422d85db03f5) (ReplayFast.packedGroup 6 0x6322dfcb210b06259a2aec5f70e49148610a86e504e910062fb85fd25c10dce184891b260d09562fe80f70d6a3b3a0e7c745234900de9ec80370672095c2f24181af4211dc29040bf945a4f5a01bd40d27b20604024833902ba073c3a180370bee0cac17d855d04aa244c3ce82290d6a0dcc04d8a4127ae02fc00085d10362571c1d5864d080231a44e38d43105a198c31943738d6a1d0c2fb82fb06e6460c8a1927d075a129c35b88a1116a1aecc1c437389520c248a342558aba0dcc0c0833902ba073c3a1803706560bec33d82550c6a16fa12ad13d228e09548a1467b80920cac9eb89e91a4617447cb95c68abb0cd4485855c84ab1ad43a185f70f5e09522dfc339065616fc8ad46358e8617dc32988511142129e9b2880f094d17161d687fc8abb127c0c0833902ba073c3a180370bee0cd419582fb0aba19ec4509365101e17148ad9189094e453423989428b8b00dc19c815d039e1d0c19582fb0b8a1ad42df45c58bee19ec45288ab138e270c9d986d30c6a31a22aec64f0ca2194c8cc91470d42026c7c295c71a860004a61933d1d01129e35a8e9e86e70dcc0c0897c86e70cd40c08339039e00dca06875d02ba1d0c2538d228303027419c815d039e1d0c01b85f706560bec2ae849f096e12d41b985bf0d6a1b6445c88a3030116fe238915486e70ce419587b3067205740e78743006e17dc17d86b506121b6445a88b911460dcc33d85c527b2468c8a691891256001443b455d839e0ce40ae833506561e142ae85bf06121ece9ec915a8b7f4f648a6455d8d420cac19a8785013a073c01b833902ba0bec2ae940d275e455423990708abb1d0c2fb86b506121b6436f88b51172193c42f88a327ba16fc2a987e722921574258914a8dbf17dc36f86d88f0b197c42495c6839f0ce419a8119809250349ad917108e245ea01bc339066a00dc08c93d922f5046619c8335006e3b2c08c81cf0f0a41d20e7d40d08ea45c201bc119067205742fb832b05f61d0ca0682d1123a00dc89b915511024f649eb86b5056246242e895c7039e41dc82987b30fed00de08c82d10672057419580370d6a256a01bc11905a20ce4195803712b74f649eb915b0ba2571c0e7847520e100de4ad84750672057417d895b006e24ac08c87430bee4f649eb91a30ba2571c1d586d9116a22f4407884520ba5a848cf8e5f2331256e08c847127b2250e168833920fa1e16076894327ae3ff40e7c88105820cd4076971f0342257c4dd81cf0f09046619c8335281a4f644ad8119054e11c48b8411986720cd49eb85cf27b2256ca06804902ba17dc19582fb1d7e450489e91430e8608a435a8433130a41bc0768943023202dc8988613130e451c32885cd1156169a4c3d3af01da12dc4ec8916930b0ce4a069143066a4f6423a895ba2f60a9c8a6494180f6238a477c049017d123647782a9091923be8e282a723d9061605481c5055a26ba0a0c95b00fe2e5c60f97730002379c6ea814100fe2e5c6d0837712810506647838d00f60614477824b028210c24adcc1f06d637544ad8d670732250603f8b971b42323c10480011bce5dfc41a87fb00f618e427089411bc6087c6a8495b991e0bec205807f172e307c08b9773046a0904385912492830dec12682848847108c37d84c4927f01149af4937800a08fa489c4a51225246e19080f70d6a27fa489ceb30962149c98f4425893e109403f80012a7d1f563ea8a2491eb01fc58f40c983f203222a6c2d10a9909ee3c1827a8f2b0114042472f80ca382a21ac43708691c2e168898e842f08645a2807f042d1bf60fc89128ddf08b452f401b807e006a118c21d11e9043e118810e8d8f0b4455744b389661bba27fc61f09fd016e50b805a89b32d3403f8aba819f033c27884d9187d17be2f792cd08da43722f7c46b08ee43522c0c07f073d15e6337926a8acf13946d34541ad5624fa29dc5ef12ed148683e847120ed131e350895486a315e48fe428f854a49ba0aec15d051d0a8e30283b682bb0a8c301815d098e0d4415144c7939a4652255c5550956246a151c2a3210201148d5860f00c61482151c477235505760ae828f8ace46320aec4c700020a8c8a7804b2c4a12e404d91ad093e057425a919d0ca20a3c840869d12aa0aa48bf94fd277a02dca5b964f1262469c777847723561aa42d98541232a1c2c25f872e898f503489742a382ba46b4329828f2102000434e940d225e0a944aa84ef1575057615191ab051e42040ae916f04fa131a0aec2a323560a3c840815d227609cc263d3d9225d0a8e1479081050244bca0696d0851f0004147853b23190a3e2638471235505762639081045a160415f828f229e46b49ec912f006a057423982a3231a2e9c345c60328b11606a86919506a3131c2369080851f0a3c1d584c721023bbc15f82c7229e0d4408683ad22fe46b4c14912f006a0572147d1ad059e131c8408eef05620afc16282a3229e194c9ec912f006a262c152828f26ca1fa411f82fb076e1e5444482d700fe03bc345839f0e2e1bf2151c2bf229e0b14163867905623bbc1a893d9225e16048bf83431cba0a8c66a4581898e42049ec912f006a3bbc49b840b235a262c17d8653054a08fca01828e82bb0a9432986791dde0eac16782c7058a0d4408683ad22fe160449b849f096212bc05e91a702ba46321a8c3511ec2))) (q (ReplayFast.packedGroup 6 0x41d2031c29d22e20e1425c838522fa046414e917122f212d40ae87410eba011419a819308d645cc03187950a3e062c4c081ab06220d146c84385853a45c419a917d0a4e05748bc875d09621d04195cb1d09f238aa14ec47320ea3aa42399075053a58242399075053a010c19a917b08ce0caa14ed125226a11cc83a833504ae457c188834504e20a72090c2d11e9e0afc00e812107490dce30189cc866b03b419a800120ea0dcc30186470c3e11b48b94373a0ea11dc8bd4335866a45c219cd69d15b50cd623980ed20e90caebf99172861f0b1ca6043098d1e13fc7ce42758c7609d2164c08309123c62159c00704810a4e16882c90749095640687ef11560c5c38282298e8204f2106c3f910162eea0dfce7f1435047e2209132817f1e9ca614073891a5e6202ac90f099d00de00393c8801b090c003d3d9041a0cd435a832b006e06fc019800705f601542fb8743281a02fc0398475001a1d3c36c81b1116a10d4407885f25020c3c1f386a10dbe193c93e93dd013a57f42a9939124fd00363a185f70d6a0a9c1d68653061e129c40888a1116a1ffc33a86d3052618c400688ec811f000403f8b5c80e7023c03940bf8e8617dc0db874e811f5034195833500aa1d0c106800704ae00dc2518309036210d4bbd407386560cd402a87430bee083435a803705f601cc187880f0cf501cea06832b041a0eac1d680bf25050156a068049066a08340038037023e01540478073061e20543e288b680e7083419581bf07560eb405f8475252d015619a8037065606fc019820d01ee0bec234822900aa01cc407882f061e0d1c1d6861125224d14915407380661ef4039811c845310cc07b82290f561ec43de88b51026095208fc037066a083419c830f101e0acc19581bf000e0bec08f4339865608341d583ad017e4a1208fc0490d6a00cc07b87bd116a047c36c81b1036e0ffc21a930b250a52441b94335a81a4f6419c432b800e095c19a93d9009e5e7a0dfc037041a03dc0038257066a0cac17d804f0b9a0e14878840121c606fc3c2843521ce06c41f441bf84ae001c0278335070a438c2e690f1006e00ec17d820d0d6a24ac21984011d163a3c07b822906d642cc32983cd27321064166883f108608244078895115620bc18786d9028a0ecc1d8873f037e1b9c3eb87d3103a226430a834e879b173419a838504ae001c0278aa4870b1734003804f006e083412b8385086e43f42578257066a00dc003820d0b9a0e1421b82fb009e43f407b832b079a17e416643e989520b321e6c43705f606c486183ad01ee013c1f490fd054e01241e64437809e0bec35a8743130600ec49584a30612169c0d890bd117a012442296a1292242e21c2c5cd000e013c01b820d01ee095c17d838507d21d0c2e284a3086d0fa687e9117129e17e41f443858c9a095c7588007009e4f5c520843527b2173c2e8892f13a659841c2464d8b9a083417d86b50bee1d0c326867b916a1b62326c20d0c9a00da2e6c007009e083412b8037223a43ec2e690c10b8a22143de864d901e0c3c308c3ab017d173612b911d006e001c02790fb041a1ad419a90ef05f60eb41878815101e01243e288b5110a169c0d881b707fe445448d9491221117160d88434886f1d0c2fb820d000e095c01b833506560bec18490b527b21e142e643cd93d252441e6910b095233ea21ac04907150836024935b0656095ca06824e800f095c2e28007041a503487e420d88ee4f642e28007281a4c3a003c61108ee095c2e286110be21934a06833521c61d0c35082fb065600dc9ec820d000e19ec450857721921ad411484b7086a43d430984371b9d19ee24f86730ca212dc87a4007a1921ad407b8743093e12ec87b809d11ce1d3c18488b51172001cbbd88a31eda21da331c74321d51936a0686110b8a095c38446118b8a4f64308940d261918462e293d904ae1844a0690f88c2300dc01985f70b8a08349ec833506560bec308874f0e86503496f4611806617dc952929f0e86032c28f92ae8b8b08349ec849f04ae00dc19585c52732211c3e388850c220cac01b85c5041a127c9cc88470f8e221412b864d08ea4332326c64d006e171424f93991082228c42188ab27b22cac17d87430db21724350841e8c9b4f64221864c8b8b4f64221833984ae25fa106d3d904ae50344bf833906d60bec1958335006e095c9ec940d041a0acc24f85c50c2311cc86545c5a732210c45588470f8e20fc40780f70d6a20bc18782552afa10642d392f30f2208243a0962d1dea393219cd40d08e208369ec825712fe4f6412b832b049e00dc33181b727b20cac19c867b0b8a4c2c986924f096e24149808611123a08322e2c6630cf600dc0db93d90566127c3a186b72612493425b93050b8a247494146b78cc600dc0db82290d6a19ec23b8435a7b20acc24f825721ee43ec87c90a3096e1a843a1890521ea43cc21a86510c221ada33dc6b5045200dc0db93d90566127c12b867b21ee43ec87c84b70d421d0c30990f5086e194435bc895114219ca33dd3d90cf611dc986467b806e06dc9ec82b3093e1d0c23b9309096e4c142e2928301364f5c2e8829f075636ba331d3d90c9b095c19a979e8b9b08a4251874f0d6a001c01986d921f643d487c88ab0612194485a85cd0c2624748514635a5de4ca43a193268c67087c167418d81f2) (q (ReplayFast.packedGroup 6 0x5e1dc95c701362a542f0829905ee5a541c4801702a6129c498448d846611dc13d44218caa0a0415284a5098d09ee210827b1551108684495f520d507f6392847303f9081e315806d09510546023820702a10cfe0008945067e09021fec4e704190f767a98b61072232721b6c36b06da237c1ee966f07fa253438b804c87fb0004301887487bb18841b686a906d60f7446f86a70f32192430185510df655bc0cd94092d9a04ec2af890487bb0ad41b6c6a90d4e18fc3d58001118a1d6c320842104860db416743b38d4e0004462875b0d52123451183b286db0dac00088c50336120c1ee808b0f3210341b68139025a16bc3f1872f07fa0d7432786450622018c7d68aa102c615ea1fec36b07fa0bfcb308aa12a6631cc2718abc87bb066c3cc836b07ba1974470874a88430dac21093d92eed16be50c843107ba07fc48b44218d060004462863f0c821a9c35487ab0336120c3cc836b059e108450c843107ba16ba210c36b0d064f64210863f0e5e0d7431b46838d4e000446287ab0eb60dac3d782cf043e0f5c3cc844d0c7e1904354819b09061a0c3d8c9a70f711a0e149868316411ebe3538001118a1d6c354819b0c822ad4a06945f11351eae353877b02051e661b587ab0f4200043cc47a18f560dac16b976f08121ebc47d836d0e1e1e743d047af88121eac1b5853306d91e662d087a30eaa1e6446288e905ad07260e480af01520ab425347ab8b4260bc15a47a18b8e054c091479d8026007459e86668f170874a85819302451e26a6e86e68d0b1a140008ab309f230d23bfc8e902051bce18f85ff0d661bcc2aa88b5117e217c3f989370a151de603f800118262d1c1bb8c2a8edf00744bc4759af1a0a94478475783aa100c20489248e9f575c7f0446988d2080a3a2c32910c10d262fd89910e820d2239fc001118a279a394c0352f291c96981846d21f91c5e00088c50aa219f42f4938a8e13217c44b458b8072162a09fc6b3027d0f461e88963166215f459b458b93221fc43e287e910be0c8c43193910b064e5a2c2c5850b165d9c59b43f9a7be00fca14964f11220fe213dc31704f517f62fe93aa8ddf2bac16940cf819e1de2160d3a30e910a6616082988367168c9d74003800606ca373c0030fc11b7e001876e8db31cb47934339867213e427d8d3a870313d4136412d8702153c09643ad829e0eb2338c3f505250f261e488888b671bfca2c441789f2343a1fec36d082e0ad20b3c0ed003201fc1b580af0152059c1fe82ad0b4f59bc218855087fb02cc03f86d709da0ff21dfc75719c235e43388d9a82cf0dac05480af0166039c00c821d00fe059cb2581d10c6e13d415681c3133e169c2e793d7068224620b3c36b015202bc05980e7043a059c9ad86210b66169c47c834500fe2cf448c4167816608741b586d909ea068447c83bf281a059c198834502710efe1df86d9815202cc07385a70b9e18ac9c591008daf01fc00097d900fe00041c68375171d1b4ea9693bc87b30f64c1546bb807e07240da4275842a09d235bc00f284d145e017851713450cce199875c86a323044b4430da3c2478c2aa91e486172984186815d06160432186c30d12410cce205872d0ea90bbe19982ef06a1128e0fb817509450b46af582ca830b0b440c246a585a21a92356c2d12d9109a616882688d370b444c4467b85a2227a16ac2d105a919d6168890887f70b441fd420585a20812129c2d104a50f2616883c88cdb0b44488444f85a2113a1efc2d107bd0f7616883dc81a30b44068414385a2050a327c2d1148d0f3e16883ce8c9b0b44542417d85a205f2322c2d113a518c616889b287130b441c4461585a229b2308c2d11055181e168892c820f0b44083423185a208c22f5c2d111a5059e16881668b9b0b4430345c785a21e2a2e2c2d1147516d61688a4c8b670b4454745a785a21bba2cdc2d114a1163e1688a208a0b0b444b6450385a2272a27ac2d11095131616885c689530b444f144a785a226ba082c2d10209003e168800e89470b443c4448d85a21dfa240c2d10e5111a616886d688cf0b44356445385a21912220c2d12d5110e61689362886f0b442da441985a216ca200c2d10b1d0fe6168850287d30b4426243d985a21202103c2d1040d066e168819a879b0654475429393b613e4af0427b86320572132c4f5158e13ec65c41659612177c0b283d8824318a4132410385a21d62051c4d700022c4204fc2d102060cb413d809f0e2e2954090817d09022a1c051835314d1028e1688717065a1204543872d05a20cb4081827b0faa2a1c2cd83dc813f0cb4081827b079a027c19683a0813f0b441a980a3013e51bc16082930d52190a1e6c17b07510ece16886a708710ec65ce807f160d0eb6168821b13610e9634d84d68687051c3d09350866b0b442f5429d808a05fa123c007048d080e1a18007067d046634795331539018e168819322fa0cd414e917100c645ec30181190c420eb4101917928b213cc22983a512cd0eb614e917100960cd411d4119853a45c40258335023208ee25a8504823345d408c806322f60a748b883c70cda012c3019125066a45f4101823b054a450404d937f148a27649b4894684770a748b8806322f6180c101917922fa0f1c83a8119224a00d433685fb04761fb44518da9074b1d040ae438580da3d3a031c06308ee) (ReplayFast.packedGroup 6 0x1b43b6804f0472147c29581cf0096149c9c585ed017208dc2e7966101b206340d880ef081d01b6036932b02ba4bdc0db811a80db04040a4809100da44b40db9216812341fc0db911480db040418f81490d661d7401a806d06a2218c3f4813f07fe217c07c8091026101b6bc6828100da4c9c0d58040831b046c0a48101a3ee4bcc8778281020105260a4831f064244b20a4c18d235244b483f813f006a05220c6c18d242e271484c418d81f200e49c78f7b264e0a0488a411ba23a4874996815d25ee0a0407c88ba82034bc40c68062817308e428f80b9009e484c0e79323046e443c14088fc8173147c11c93250a56468402792130646073c991938b0bae17b40258001047a443c08082810fe2028c3e2868f1de24f343d380b903624e3c08d80f302be281c01740d9ac961314253845f017602f406c8636861300e4154831d2b6d02468cd815f01210bf658984f91c3508f63ca854b047909ce27b8bae847b3d342e78c74847308e411e852704e61d7427593f2847b149c139875d05fa073c11e8635047211dcaf180ed0cc6445a139d38b0b9e012c13942fda716173c02582fd04e708e413942fd839e12c417e85270eba08f43a0874725e908f69c585cf0096073c293823d09ee38aa17ec4b12716173c02581cf0a4e1a8411e87410e8e08e423b938b0b9e012c13988e521e108e6000938b0bae173c0258238847b08f4717875d04e75984b2584a72bc508f600086d3065508ee1528b3e847324ec7e581a908be243c0f44237a716173c47241cf8c06187c2258649002615245c0416982d21a1a0e0c9cf2c2505fe58c837d02fd06a6025823a821f043c004c0090c06123c20384ff0a920b72087c273021e11f41b981a92bd106368fb858b25d904fe0318743039d04ae7f0937f10a9043e295940d021e1c6c301864b0c9218741c4851f0c06192430d810f0ada516411c804b059e245c42a899b03f207c43a7410f8c060024025852b068a147c08794590c961924000861b0c3a10640e087571fc22154167410f8a56043c3f297eb03821b6a087c603047200241e3852b0a9e152438a851f077204ac08780010c7e0c244d089a512ce2c84186836d175604fc8de874110a504fe3e59826825704ac138827d078e043c00482390c060bec295851f027e063411b803920fe41b483c85b30ab908de2ff823f0fde22ac11b91072b72443a11bd78127f61d0437f94592379063613e910d20f61acc46a80390726466a09fc3c70a5604ac138827d001208e411b82730382063409f8462831b442415290b8827f0f1c28f852b021e0bec09f8741221e41fc359855505fa21940c6413f84e60f1c28f852b021e17fc17d823d054a443c09f907e84e7180c4b5423d8472180c9c583c70a560ee428f810f00120bec0e0906f213a42ec310945909e61f940658505134200042df41c1847a0d12095c3c7021e002411c82fb0256437c86d90d704e60aa406690d1013629143fc852b020607041b742738e8217fc79b93790072229408f88ab0a4a5e0486c412b8a5609cc01a83c7021e002411c860305f60d1409591bd247a48ec4b587411e6e5ea411ec1c10ff2571c081982a82570d1411c86030772043c004862128b213cc3f287a7000226944b38a83132a04ac0a68741259d04ae02589952c9e147c0958b21047a2a0c0a6423d8e821554969410f8c064e2c24f800905f614ac0ae810f00664f6411e8421091a12f413e924325a20edc328869d16c62a0c14744bda3d609dc8df890508da4832246c009097a123407080012fd60dcc42d448d84ca12344a344bd8c06002432582dd0002101c4a3448d8a920c22210c42100121c6c2b6864b05ba3e744a34421a7b2043c236871b0c06516416e925504e648321c4c85d083108f611e92db0712043a203c48f09990e262368975263908f6004932104724cac9ec921d0a560574087803305f6058c11e811d01f20e2211ec27d00661ef43e1885f0fde08f42e082fd0713147c992410fa7b214ac1e3911d0012442c3288239222e0e240ae86032716127c02582fb213600e45b1869d1e92426c17d85fb02ba00e411f87e926ce127c885865116c61a741a08541221612f408795b522210e261e3911d27b2426c15282a9218643c404d87f9148a040c2b6972308060dbec1595c685ef1844136417f95962c341ba8b0081230244284411f82fe458408f82f70012459217bc17f22c226340ae838922d20dbc0bf9161023e180c35989a922da19442fb874105ee191c34e86730c92229437f954487731bd447d42f7823e05fc8b0860b0c420bdc1129132871305fc293916086df12948b6411f82fe45848b6811f0962149c8b4411f8772448c8b5916d02fe458424685d1023e12d48b2836f10f244fc210893f20e50dbe1dc912302fe45841c49132823f05fc8b0848d0ba20ee4891916d0096131c15282a9227e457c1c5962510f2571c2038001023e0dba263d16b02fe45840ae916d0d42149c68f91690da65932246c17f22c24e2c0bf9161097245a48b583b9224645b42639073050200d428f815d091a141c8b344c782fe458425a80ed1d521c0408f89ad128d0ee60bf940d22c105fe0bf847320e505fe01f817f08ca458a19ac0ed06690e268b5861322da11dc839851f22ce05744a5822305ef12e425a91690e3a459214cc3b90615))))) (q (q (q (ReplayFast.packedGroup 6 0x34f427c8adc8547318c27c84d8853353dca66426d97820ddc6e042539b8a0ddc5e24225a88216c2063c69110a902ee0008049018e02ec04b809d2c4a24ec9ec8253118a08943ba940d27ae245c2e7826d075a4f7c4fb422580024f644a940c7a7b209040038573018e0a649ec814a818f0b3c9eb85d30b9e00044a282410532080ca06869104a602b400393d9009224e44a9952d0f1e031c0268a83301e05cca3582f882e71e7436440c7a7ae1744a06800700920894063821b036a05cc35d81a30df9031e038940d00923d7c35c850d12f654cc06d879d0c8a237c25d88d116fe57e40638b37161e2ce45558acd14c62c0c59688b10f9220e2063c4f91c1238f40638a90853350341208253065e100c0e681d500920004b2780ad000e4f649eb82cf0b9e1744348829f0532215416789392a5a12ec366821f09aa127214cc2c509ea12a2129d3d904a6012400089ef26fe0a6454c877112a50a6600093d90f4a254a129d3d9029650340248001016e025c5d589ef26fe090400393d9067e4f5c16789170b9e1a4413682e30a5a059411081872f3d06ce0d9951a84970cdc29742318d1e1cfa112c1ef094504ce2f5813281ff03fc3764015802a0a8a0f5c0130edd077e01e87288193011c06441dd8676057207ec22501f906fe3c183de834f1a64525419b95460ff42d6417585320c42094c30306364482086c48909e503ae0ae810d06020c2a06ec84f075d029624481a710021c3422484ba8043028400d8577014a12246ca880101060b2407581a70efa143c129801300421c3422384ba814b000400d89b90b1202cc3c040a1803616e42bb872b277a028403f886f010659b4471854109ee137c05989350f0238fc1f98fc5302e38cc41c850f0fb615c4771818f096a5b140dc40a18e5657a46ca960c8037006c0008df5014213ac342801b00fe000427b8bb101ba066c2bb81291b6a0ddcc0d801b000213ac27b8577033603740508685025236d403f8bb10f9a0292094c4eb09ee1cac000939f014604a470e850f0df6056c2a3938100da115c28b80470a5d04a6275807f000213dc5d883431f8a188c716886f14b10376050801b000213dc27597428143006c000939f014601fc0cd857703461ab405084cb0efa57dcafc86590a02048c0ab84f709d62ec470e8db50a6e21c43e880a5abe623f2050c0a30aee066c00d80d501ba132410e81a3001e1e2c2488493000213dc2758c1b014a048c0578f9b0c2a170c32c87f90e6e116c0508ddf1aae0a2c076977a81bb4da43be94b6814b0354118401b833615dcaf1801b009f1cac9de401b89f213ac0cd85852bc6231405185b70aee2c74583804f05fa077400d8113027604bc57481eb04e5006e03688c5009e068c347852f0a2a006c7cd8129009a187c313845908f20e1c10d8175007e029200dc68f2a66134c0f880dd003601340df9100825331d47cd804c809f068c34788250a1e57e42b7877b0926077c094804f0abd077617e85b90b6e028caf1858503362c1c1b5842f106a1f3456186eb062a241c0ee82cf08060e5c10f41dd8b7216dc2bb95e303362c74583836b085e20d443687cd15d21034ab385010a1e0bf4375853703ba0c5457c839b1635066e0cd835109f200044a8419b833601fc00084eb09ee388c2be86850f4216dc2dc8df5085e20d43e687fb00fe00043d08273014623f403d86eb1c3a1524bd182cf04960a120cdc0a32bc60b3ca9984d112b2066c7cd842327b90d4627584f728390cae65d832b09ee32fa195c00109f22b2a139c31504e62ec2125c24b12b10c560008aa709f22eba186c0a30996578a17fc09b2e450a8e012809b10a90a765388a18814b243c01780a526d10a6e1998414841b434c25790de814b0294088420b8de2199a0bfc5ad041a13944ce40e98166116a030c0e91575017ea86862509a5011612b80ed12de03b4045804501da082c293875d00be57a449c94cd12ce234456b84f902fd0116a068045053a219c34783c7008a183c030829b01da099214dc2570401098e2958062847b187cb304239872227aa11bc27d046619bc1b58331046e43c418c90ef21c608cc25783a3004e0e1450e4237935243c418c810f096a12e42ca90e709e643bc87587411b1212fcc1890e4839f2a6cb9d41b78d7e24ca0d5c217006230a20cdc959057e1ed207fc31506260572034d3d90c42598403481ab04da0d7433c80ff033604641a0800102b106ae15180691e9e1884b3080ff033601a433c81f7045a192c0db9533058e09b4081815306ba0d040e786d5035622ba0e7cce119b613a4567889d00da15d42508cd8836f01a4a6041ab82460a6a07fc06929821884295966101fe08b4a9980470a5200bc04e84bb0145066e17d80690cf218841368e9102a60d74121818d85f60bfc761830a829300f43df413f807600e4b214131820610dc32440a1893639ac2b282630141046e5509832820302a4156863681b31a3cbfc40b983360ef4233409185f60f24188406d809e149c9c5851f0ba2024403687872bee027424c877d099606a2036c04f01224e2c2e893dd01b2012c03681ff017103669c585d127ba013c29585270122276405cc4cf0145024602780bd2bfe5d1c051406d8b8e0734318404f809e08e428f852b039e012c293938b0b9e17b42eb96610172036411b818d0362) (ReplayFast.packedGroup 6 0x15f45f2428d80fe1584335855683970e0c08f41c5879e065c35b40d3864a46ea007c0a7059e034c0e581c5001e04442a6854301810a2e25a806c84df0bec0b7426786761a6a12dc001014231341f98e0c844f1d9427b868c844b01fc212827284330ddc60b41fbaafa0fbc09e41e1af8628c203ac07518a5073eb5383a3213505f6161817c837706ec0aec1cf02ba0c7c83541cf863a0c8484d41bb80c61754191908a8367197c26e406f83ee07e40374199800e0ea20aad08d055243ea09fcafb09f236e2071c13f224d014ea8483e8809f013c00088c51031013e027800100a61e9405e94590c06038c08c8b4f0876096a071c91f0b3a21a43aa4053809e1884397805300af1884748836d00d1014e31b86450eb9013e00081550d4e231413387a5059e005410c819903c206cc00086a7118a1dfcc15815503320b3c00a8219297e4f6402980672b8e073c54d85a1009e1274a20826f0376180c324860b00ae038c236920680af038c23687c100ae48149068227240506ce00086a7118a1dfcc15815503320b3c00a8219297e4f640fd805300ce571c0e78a9b0b42013c0d9849d288209bc0dd86030c92182c07187c12122015c84d8227212507ee00086a7118a05540cc82cf002a086413387a503c33f8405e9723123e09d412d4199800223143bf982b07520664ae381cf074e008c2a8875d288200420d9c0e321290666202832681e35ecc078418d88d20e820aac00102aa125c19a81b30eb905563538001118a1dfcc1593d90f4a013429389a90c06002416e804b021e0894a20875d10d6147cbdc95c707ae07842a896732cde0fac14681550332063405681fb023603320f0c04d0a560b7400094cd03c2455c0ac41cf8c3e000416781cf122d09d62a5851a84df4e5415d423fa77608fa133c5db0bc2174c2818e4882df03140b7870a84cb29fc1d3424589ee5ef20f1c3e10e5a042206ec1e301b90036006871b048a009a039c69f0e7a1b7a032c47300e5017e133806500bd09167c296f330561aaa0f2cb79082106d614792da830f2d041378b3a811f0314a23402185ae32640c38be119720084a8c8cc0804332e40c38be100fe5f5ca959433106a20e42be87cd0fb632d448a8765030e2f8404780212c7631e2010c18717c215f40108cb4830f02cc0f28ca2825304a440f91011292125c01f80b7048a061c0438ea90d7606d425d81a10346508416987cf0dde0b42122d101103e022a094c81f2202229c094888704c904a605d881f220200fc122812904ae3aa4177424581764404238846504ea095c1228ea924a109d605d8a7904ea207c8808cd3129109d640f910104ea0c5c5058c1503160fe213ad1010626095c60a4265a30211ac8c4424d80022314388875a846b0b8c1014219818a361a0cbc65d05bd04a613280d9128d045e0b28a3d021103a69a286da819f06bc25340c99a2e14d406740a188b603a405086ff01921542074cd411a22028469880c916e634ec074814701662b6ca458c6481d334ec2ef80e90b1215f46a189151a6903a668880a11a6250cc0948f9e819301fc19c40a18142152c5b940a1867203a406480a11a86177c68894b91072223c3408d3a819315246a040a18a9234ec6a080c919c2177c34480a1112620ecc0b8d10814308242dd8197014234d2064cd3b0bbe045c17d815f1a220e0c1f68f9f0aee161c2be8d1f1a6a1cac42b850f081615c40648062825334441f68ce112660f8c688812903ee1d4c5b98fc506ee35044138cf282533444b618cf306ee0de46a0854f16e503ae18580eb063204a20f6c1ed0e0a44640b191a883db05740b1911c83cb213c24f81e3800223f20edc5932995018603084f918c5074e02582ff13de0f520bdc09b07f505be03f817b02de1b1a09dd3d9066a0d1202ac055121e0274156811081c7251c0ac823513290316053813b03a2074c0e280b30f1613140ab858080cf0e5c1ce836b00fe057c03382a3059203140718ad915ba30f456840e389f234f42908cf0818b105c5694067872e0e741b5812f043601fc0af80c503ce15dc071806715822c2c57b8b0d0c761b9421e88cb1186223c40d97ef03b60a4c275834f0762093436884d080cf038c10d80c500fe100c0d088c509f20a4c27784fb1be6381436885e9016a3e7426881e900ce07b420d40e3825e086c06281e70aee06841cb839d06d601fc7cf81e301c60cac03c81e501862a443cb8e5b0f5a508a0f2c0c503421202071c215025e086c0f385771f3e100c0d08bff10721eec0f28c8700f209d407186e3018610e46df41e5842a2ffc41c87bb106a231c40e860d04060b641a681e508ee21fa0f1cb35158e2bfc3cd863b0c1a230c466881b107622b42178b3703b65aec7cb40c5872e0dac03f82b905f203143cd8219106a231c0f1860d0c760bf210cd3d308520f6c58241e38f362bfc57a8abf27a6086426f83db0c7620c457d96671046087c3b3876b15be53b414581e308fd031617c82b9072e0dac03f84f9042a2ffc41888090602368464395df04ea087c3b58d4d018a5292180c6e504ea0bf6319894685f30e5c03f863305250936560824d15c10ae61cb839d00fe0ae470384f916190ae61b582b90c662c9a15cc32b166a37246f484e3042a0f6c71d8427043e20c46ae95cd1012093414582b8859301fc0af82a30c76)) (q (ReplayFast.packedGroup 6 0x27454c877b0efa0d8ca0689f681eb05e417d807f04ce4f640a980ed00020f5c07a81e50512247421a8a55010604542ef87790cd649043c6411581da01fc119814502c60584079811500d646a483f846f2325058e000866b051a1624a1986f882c307b42f2816303f9051600080a10556201c107856081eb054c000814501ea1de40ca8e0106ee370a07ac14503b20bec9ec815301da01fc1eb82330f26058407a85df03e607aa07ac0f502c60654332818f03f905860a2807f04ce4f640a980ed02c206542f2818f8cd634341bb8cee82c306e42ef414585f601fc13393d902a60acc07683d7046605840a281dc82f3104417d807f04ce4f640248153056603b41eb82330456129c0c781ad01f6072c0f1816103ba05e40a2c1450bbe1de40dcc66b0bc90516000820903721f643938805106652e40a28ce9280e36b20a2c20903721f6440287d310e61f74393807f000210740a286e70402267470088f7296611ec26085a91bf908063c98201055e237468642018f26107403986a10696456a0bcc07f089905860b08179043230ba0bcc07f04722d440b180ed022a07f40bc8253079a0a320bcc0011c1a380c351954f051905860b180ed046605840f5811502f20a340f681fda19a446488e8ea50be218b20f5cc0d06f62f5a0b0c1610f2e07ac2ef877903e719aca4e41eb80fe358c0bc826c83c72cf41b041cb80fe00040e58ba5179e2d1c6b18bc2839701fc0b881cb17522d2c3cf8b431df1072e03f87930cd60abc40288d9106e072c5a08e571741072e3c9807f168a10b20b8c5df16de2da46b18b7680b30cbc40b841500b2174c080962082db1004297415781da15120a9c0ed281a0acc0a5d3d90a8904ee67884e519d904ce03f800111c604cc0e58976808701fc0214133800214ea091ca550ff2163a085c7a3052a0cca078c6e902e5025637484c2811718f41b24085a8c22cea038c07f0f3202cc1124055800201c432580ef01ce152403886f12dea1af4042804711f2185402a80a2810b152403886f12dea1c54045852f03925cbc5c0808510d61a4c051408581da01c404285490de25bd4045852f03925cbc5c081fd27b207cc0008095023e285419187cb077d022e35e80ed010a152403886f12dea1c549ec8001092a146c28e8915011610c411e81570246025450a85e700364fca04ac07f0f96042a045d3d900fe022c253806906ba0d04085408b834615a4b97830e810b01c407693d900021bc403f845b09da13ac06e84d701ce2f1c03d80f1010a1564066838d1be9021638a8001074a54cc099823d094d01c640f807113be01c400080ed103e1bc40f596f5053a1bfc1b380d50a8a0d1cb37843112461b140a985cf0bb2182c34b809d147e00bc477804713aa46ec76d818128e20c5c3f487ef0fea20841ca8163059e1b6c15894211e52096442c8929077e42aa038c0ed0a8a011603f8bb300fe00042ee40438002089a01dc07f030a1c2a01bc1e3021100d6295806300da12d48f784b923e647dc022908b23f217dc01b802d0c06147c8f880350c921a2c30583cb236900de03684b923e614ac03191f923ee1d042fb84b523de194424f86a10ce6147c450870923e100d68fc86ff0e3602548ed402d805a011409d82f8805b00b409d82d6805b5e7c979813b005a1944021402d82764bcc01b8035005a00ec34e814b011602140d48070829747d48768955010f2a0cbb5403580764bcc34e802d23ea43b401a9277047614ac18240858276172c17f403b805a04ec01d808b03520b3c038c4d1128d00ee09d92f3006e00ec021c1a925cd00ee01691f525e61a74876865112aa0cc4bb593eb140500de0d48912805b503497992df095e04ec4a292f5005a110cbcf402d805a095c95d402d80c600b418d804525be4e6442088a300764bcc977804525be04ec49587410b92107c34e82d6805b00b41b58063008a4b7c09d91f52d164bcc0438170805b018c016851d25d500b603890ed008a4b7c97984af005a00dc95d402d829601c4876804525be4e6442188ab107e1fd401d804301f21acc09d831b02da00b49fd815f06fe39a4923825d010a4b8a0a5c5f725e501c603880808277052c09d804504025dac09d8045140208be03684b51209080609d826323ea04ec29392ef25ea162c28f92ea8297503409dd79d01da43b206cc07f2df502de27a8d9881175dac9798a8302e1021e11992bb001624f49ab8200807f0b04222400b8002002c347803f2ff1002e000800b1329014e14f89168017014c19a80450002002c01f814b01b20b7202ecc1109be303a029c00b00020be2005c001010e125c029808b118a00fc4538ea90e0202dc150805d0eee04ec14c854f0015014e05d8001007e022c4628497066a252c38082a1016e1b5402e87770c8a08bc2f1805305fa0114b1782b885fb02eca8b86d4845f0004043822e811700040454023872e008a00bca83002e249a17cc03f2fe604a2177c49f00d90b7e25c806c830f061c51386dc856f0adc98b84751f190b764b386711329007e00f854908c10b462a4933280bf54cc02f42c984e242b2161c01b28650a562058751052a19b406896fe83c70f5c0f189e485772b9c48542b98212068409c4295852a0fea151cc630cd632f2146c07f051a233a04cd82b05ba0262134c26907f50a3e2a997b10e42) (q (ReplayFast.packedGroup 6 0x124a0680af030a07249eb85d311e501ae022806b01aa020a035c045043a02bc054820700d5020e05980a2801f003c022806b800202cc0518db70619003e022821d01da01fc9a291bb001e012412080e727ae080c2e981070d4a01ac2ad40458002036407b80450142020c9a2805f087e0dec09d40838106000402280a101ee08b406c80ed00fe04b452d808b016e0594143882709e222743f5408b8106011406c812d14b6012420880d3104e07dc48087711331020e02280d900fe1462022c0d9012601fc08a8083056a011405580b101e1020e06c80f7012603b404580b701fa045407781172a1a09ac0a18083076a4e6c1dd850f0c21045e116825f008a1044058889d12ba129a08ac07f11bd03f6116807f0002173c2ed862b11b6028c0bf80ab016218a42ed826102421b34b4a8a648127036407b809301ee03b406c808b016e0124069822d01fa296c20882cf104e0b8c13081f7113a1cd4036860881fb03b406c808b016e1bc42618414816f00b4141803c811703dc06c808b01261bc405b84c3021102de1eb8a5b1612209c0fb81ef016e045a049c07f0f624d1402f8071812601c2045c0f7045a036407c83d700fe0ad402288df030e22741f3808b05c60a4207bc0d901da01fc8dd804904f203dc28c82b511be061c49483e7052103e603f80010a3205a43468765030e016c10983dc81ef036407691bb009209e403f89f50212016c0b2838d06f624a44cb8a0519d1034e076800101a5036606c80ed02ae08bc2f740d981da1bda04fc0012f960082047c07f0002023c26588e2813b000424a89cd11b5024e1c6837500fe283c36b408f8002038442d84cb010f0e34b36408181da0204238969a810303b4399407388ba1142031c06321c20b2484d4063a486078201fc7a3122a5104303403d807a000e0018081211500f600193d92115000e74580870c5e023c871803d21de12bc08a90d121e201cc87585fd0e82210c01f88ab21661864863809f00c60c8c473813d0b921abc35884b30d461a7c00140738aee021c04790e321de12bc08a90d121e2180401e82331d1601cc25b90e70ca2027447f814f088a428441f8847108a203c9b3885f0f8e0364031832301ee0b3408e82090126051c7a1814481ef03e40a2409381ee0644049878881ef19442438485032a13043c440f3901e03dc41786b504a221da06cc601086605bc04f82fb218e148c12480fd21d10276257968b00c609bc1d140738aee021c04790e321de12bc08a90d121e200f43178e8b013a439c06c968b00c6011c0628685071605ac85987d70fba1fec32884af0c0200f421982231f42111401f89ab07461a8c41f86cb050a01cc30b889481b308cc043808f21c600f487784af022a4344878860111fe03643358445108622ac30c90c7013e018c19197810289036604790e321de12bc08a90d1010e036411988ff14aa00f404e90e701e603bc2d49551038a4392079c4db05a503668778233010e023c871803d095e0454868809d21ce1a7435380d901e623fc7c284d1014503ce34e803d1f41036687783d90cba42cc0138a28813b43c4877809d1cd6036432b83d881b34f7472f855321d21acc222883f0b2e217c28587e7120603cc8638063065a036416d4115a1e208dc04782e121c5023e0438233009643bc04788ff013643c408781152c4a0bfc0d484b90b2a43ac295874100c62764191808915e6138c6c4411580da000404390ef011e043c878823311fe295425c84b50b2a02cc87585a9040a1d0403183231b3613846c4408fa1e201b42fd84b9096a43ac873874102a636a2043c1612f3e04540b1802d21de1a84119804b2c4a06a4047849f0972439c03190eb0ca2021c1a490f0822b00b487786a104660cc401081612f3e24e4868816321de012c04d8a550352149c78890eb059e1eb408a82bf09a223d4333819a82c700b487786a100020284000802d21de1a84119814f2ed600820b0d79f21de00b4859823311fe1a8417790f10bea194c33b815391521fcc4648262829f2a0c47f41458a3a43a208ac02d00c609548784101800223143bf404f809e00049ed40f581be028a027c04f0da502560a7800b0cf902160be87b480b30bd4200404980fe099c9ec80ef056601240428059000209049eb940d10de101420485cf0ba2571c36d838105ee592c04a859906bd0216159805927b214cc120832f2736020e03f855080e301fc3d880010f1a09fc36b837b0acd0166115804901ce0164120822b0092039c077807f04ce01c41d5841103aa071ca0680a902da4f64a06812880e3039c024815300020f5c119822b010602cc201810100e237846f684f11bd501c605980f5000201c41bb808519cd03d60008dd51bae13c46e8408584220ddc3cb949d0cd6368a038c07f000201c45cc8b95172e2d9c3c98c3a81074f640a982b300fe00041eb8233082205e40fb811501ea051404181e5153205c438f89d715aa26743c9866b055e201446c88370e9a52e42c18ba0810701fc9ec815307ae08cc48e843514aa020c0b080851681020e03f8171010610fa0b0c28901da01fc00082ab100a20dca5c8ba50cd649045a9414580fe00045d48b51179e2d2c5c9960b06f220cc5e8880313ae5c2c15540f582f204540a9807f01ea113208ac1f727b2039c02482b301da08ac44e82ad0716) (ReplayFast.packedGroup 6 0xf400084710c7202842958154807703b401e82fb001e0acc000820305d60ba402486390076028452a8026809303b488d911920fa425c3a180391cca04f201dc00f01da01fc00086390142113c013402b801e0e6400f82b301da0004010803b15064d1402f80490a8200ac519846b18f9012603f8001128100ee00f8019001e03b4000803b0096012402886db0efa21bc0378a5280a3003c01d82cf2bfe134405180ab00a10126007812300910146a7e8a550b1d0126167803b2bfe134400082d10db500ee010800f059e0acc00f87190e2605ec54d80ed000227543ac854080431c6c007401f81ba027c01080d5015602c407782cf2a6613442d584b70092007c3ae840500b1008601d8001004213dc65e403b80fa1cec01d80510aee1a5404f80a5088e076a03ec73b00760f9403e403b80fe2d1404182890e760004010800f06d60704042808709e200ec03e408780020084007836b01060a2403f8b450e760704042866b1f8500ee0008021001e0dac041828900fe2d1439d81c1010a139404d879300762f5c64988dd01ce02242448c94807700ec00740858e76325c63182a32912235a041c00100421e4c39d800f00fe020c5a284f7192e5f541518fa9283e32cc647887d1f6901f6007836b00f901de084803c80e303b401e802d050200d2035c2b100ee039c058889d094e03ec51b890c80d321f40d6809b07f60d6c253406381da015601e847700590126007807f05760ea2023c00f00fe010e3a2855080770dac7cf401f801e21bc3ae824b2bfe16a200dc0010249003e00d93d9001d006e00f80ed001e000400d80e100761f941b997eb10b6149c446403b803e000403f803b11c6021c04f403b803e0004007864b007636dc4ef808e8077007c00780010c961c3c47d803b004223f441e807f09ee1ec201dc01f01da006c01d8529111900ee00f80ed0076010c13b827d223d010e517906a807703b48de8063001e07d400f80010c961bfc00d831b10f625942579399108622ac9fd803b04e2425428e90928077429c28e90a4803f007c024800f0002192c076807f0086040c01d88e3013e150403d89fc808736dc33f80430e76007c02483d7001e0004325801b0c5e01fc4718541014659b4108813728661e5c41a80b3103a1e0420a81bd022619841a0854905b2367433588b28087007c00780010c9600ec2a089b9014659b402195c310de168c29481328087003c024870f0036040c2e287f9029900ee01d800f000223ec04e8603003e192c387801b008636dc2e2403b801e000447d809d003e192c38a8055047a36dc08187b70d5a10441e08a6701d1007e000801f0076011c02a89b8808f011c00f800100d2028422d84f701660a1a034c047007600041fa966d00ab36dc2654047807603b4360803c8077007c007800101da0dcc023803b1421011e00d804381da436c23992c48077003c00089cd0c0a08f402180b30076028a021c829021100ee06a8644803f003c000864b0e2a1c3cb7889e50e561cb400f83730c3e00ec0db821d0dc2135c22086070b5100ee0768a10803f003c000864b13ca1cb4b78801b00fe0c3426586e10f021504b36803b168a109ca19883902821f6ca49401b80360f5c2bb875d0086007c02382870086028c00d800f07ae15dc3ae8043003e011c02a80b1015601a4387803702e601c2034c56d001d015600080212d222dec2728b7c808f00040598167193d010e00f804702ce010a023c00f00360f5c2bb875d27b2007c07c803702ca0b3c3878715067a3f3c042401f801e0004325801f00360f5c2bb875d11a20a1c27b825a807700040db401f80360f5c00787150e1e007c9ec8577016601b401d83d70eba12b4572403b815202cc36c88d1095a35f4691833d05c6193436a401f801e4f641eb819300020bec07f9339040a011c01d948d2c720bc4398830714aa040a00dc01b0aee003c000864b11f6150422d809d0166173c30184bb0156122456495c330321cb400f84ca8037006c0214051851e32dc3908cb28087003c04f8009013e003c000864b0e1e23f405580b1016600842bb80e10976010c2f98489048a570c3b0885b011605cc9a24043801e1c5405880b327b201fc17d829b0d85006e073800f27b215dc076807f0002192c47d84950e1e1c5407780430af2006c17d869b01d6041c02880b9107a5fac02a401b801e4f6407685770086018c8de87410962000432587150e1e1f7c47d8069117a220c035801b01560fec05784bb012602dc521849d2b866064396809d0996173c00fc23d094e007c0d740b78002247c24489b88127003c9ec80ed00c646f43a084b10b1a154c04940af8002043c0048976812702ac2bb84bb093a022e54d82ce803712c407780ed00fe01b400d82730a92015403d853904d20332035c1b10166006c2c84043801e00040214069801e000432586ff27b215dc076806900871f94021406980c608a48de4043801e000432582cf058e010c081806913be129ca99830d12e612ea022c1b523d5010e4ef82c7011d003e0458043001e027c03580ab0162011400080ed00fe03842a888f710b616a47cd95ff04161ec42a240438a92003c04f804501da010c2a289e1059d022e007800109ee0082041c4f717bd01ae00780dc808b003c05980dc801f03b4022821d001e01ac8dd966f0032)))) (q (q (ReplayFast.packedGroup 6 0xb3c348807300960a2c055868b120a17ba039c2cf00ee013415f80732a6603042a5807b09f21a3203bc08300fa00bc025823100e702dc03f838f013d01ae03d868d09ce01ca01cc41500ed00ae06690d300565034844402b8466033486980d921c227ec86f85f7005601ac05380b3023e09ec0d880390196026a015c02b013a047a015c089211200e408990df0bf642c406c80d721c209ec4fd802a811342c406c808913f64382044c0cd21a6034c04490e121be194c06b85f70ce61a849ec90dc8113036486d80d7019a434c45093670e06155404d406b81b2436c06690d321be00f43a380dd21ae43842fb808900d642c415384ab0137147c86c4089a1c2033486990df01ba435c06c90db007a422418482a9023e1bcc29290d880d703643ae80dd21b6437c01e874701c2026c03589d9017602244dc40e1819a14ac86940dd819a0a2c86940d9819a0b7c86940d7819a434c86f84a501a70a2c86b40cda1be0274221814b01a6033454180d3019a4224154803d0ff2295404d820d023e434c2fc8433009a427c2a2810321c209ec9cc8249107e03cc3218ee92189034e84490e121a6047c257968a818f090c4a686a7018e04e4206803d062202ba063c10109f900d64df8034801f577c00740b98312007a02fd34500bd02960cc89d08083008400bc0170b3e05dc05180170052191200bc12f014a005c391804f01720e6c020819f0346013c4ec982b1c921ce420c8359000102e605c871b009e010205cc2cf025e005c391819d009e029434880410d52063200bc0b9018e1b4c00b40c78172102402040b9814a086c05c8397073a60acae38015038e043c05680b50cea59e41ce982b06520e5c09782cf0d4e18cc4cd80c70a2a127205cc0a5009e1032052c12f0436153c0d081e703ae005405680b5010202941d082cf0f5a0b1454987ce8083019c00bc01707ae0ae43914017802e0102058c6cf0191005e00a80810c6e02d4206854f074254b44ab82cf002e0bb43e7404183160152018c04101ae036c0ff804714fa02e2002c031042e00140584035806a47b2016c69d222a425411d90bc800700b41408002800b085400240d181a2166a042c14903be038a029c08501a500560178021059e014c06c83a7002a24e402189710c6d010e0ff82c514b900560298021059e03641d483a7005e1aa400a82c50085036634880bf05aa09340518399043d014e167802f038e03d4240401580420b3c348863706ae0d6c049801507f50006000805281ab00040e940d38002144a04cc2f30131033e00082dc819300044b340bd800204fa05cc2f30afd01d60008074816f0004a9440b380020bfa058c001035502be000811a8157000409540a980020f42053c0012931029617989c8814300040ac409f80020a4a04ec001014d024e0008916811f0004b91408d85e60da2045c00114c5021e179890e810b00041fb408380023f82040c2f30bd101fe000894680fb00045d5407b80020f4a038c001092d01be17985bc80d70004b8f4069800216d2031c0011329016e00089ee80b30bcc3ad4031800200c2028c001153d01261798482808f0bcc288404185e6049a01fc00126fd00ee17982ac806f0bcc0e1402f800202f2010c00105ad007e000822080370bcc017401985e60232007c00115fd001655b8001800a02cc007800501da01fc00080a31bea01b405480d50566116c7a480810252275415482a500c60b0cbbd863703aa4fcc044803f0e0d001600080050c960064007807f000a066400f80ed003600f40168071050211d48f6401b8042129c1678019032601fc007800503320e9c1d48001006e006c06482e3052e06944b0825f2d5e099201bc0ef0042114c25382cf01ce006403f800f000a06641d383a91b6e54cc2d48037091600ec54d81972b8e06fc298403b82a25ed201bcdb70b520b3c073801900fe003c002819911f2274454d81b32b8e0f143c24021859e00640c9807f001e00140cc83a7003e03b4000889d06ae0d4cbb5802115360322010c01900021e1426880c88033003c03f8005074e0ea41948021003201ac1674019804202ac058800f00fe00141d48329074e007c4378405059e00640d3889d094e00dcaff84130b5251041b4825f08be2dd201bc01f000a003c03f83a9074e008400c889d094e101419b875e80570a9411f87488043003c03f8005075200ac202886f074e000416780370042129c1ab835b0db600541fd942102690086015800f00fe00141d4886f080a00dc19b83a72c96012c01d83590b8a008201dc1f7001e01fc1d38a5d0ee621aa01bc0ef1b3e00dc22980ce806f0b3c007807f000a0e9c1ab8959014500ae007807f000a0ea40cc83a7003e03b401b85a5008200ac025810f2c9649641ab84a6806f104400080050f52003c03f8069074d00ae002800f00fe0ea419b80218a5e0004023843b0c9604a2002c00f00fe03bc07382cf000a0e7c378802102161052010c005006e00840314005801e1c6c007802b009227cc0028399003e0acc03f803b00f6016a01dc0ed00750126015800f07320b3c159801f01da087c00d802100775dac038934502510016000802b01da00f40db800f0732007c37f871b075603b401e82fb001e0acc01d832d0092446c88c90cb212e17dc0fd87430d6a0aa445a888b101e0014752404981da) (q (ReplayFast.packedGroup 5 0xea2001c02b00220054159952d000e000c0178a8901461e9c2a882cf2bf213444ac884d01ca014a008c02b0022001c00182cf017e0ea404e80a50252241421d84b70495004601582b30006004403f868f1e220e9c2a896af02b60fc4173801909161344167401180560acc49c8003009e004c3478ef11e220e9c1d48551002220947388b332ed60b940b280b50035004e015800300260074018802b0566013c0124031809e105420882cf00622ccc05f8550803b00ac15989390006013c05a80ad003600941678031017e1d8a009c02b056624e4001804f0026007401282cf006202fc01d8a5c804b033cbb54007800600ac027804b048e00cc012806d097212d40568031006a006c167803b01b6097c31b8006804b0dc401280c500960e9c1d4806f05ca080c31b893900860b3a01ac08703d100ce025803f0056000c047805b012e255c04987a700d100c61b883a6800f01fc7fa80c8800700ac001803100ce00ba001c0310056013c00b800300fe1a3c0e0807f1de2023c003815f13aa5e7c0c181df065210440c0824f12fe0eac7c04003809e00ac0af8031002e54b4019800700060ca419b8411075603540428181049e3e044bf40338056005c0188397000e013c0678287059e1ed427c84d1295a02cc05484b708aa0ada001c003006900c60158017009e0424027841500a900ae015854f00561e9c02780330c8218fc04e870f006e04c402c93d9009200e43978045021e0d141a08a1f0cb64da405196790061011602c80c6807300cc01593d90e1e02740268009021e02841d980ea806f1a9c019c573005500c601587a7009e02ec4ab807d013a609c33087cb062202bc01c402b806600c404a82cf017600ac025828b00da1344056806b0076169c15f82c50c6e00da015c0330062025416780bb009a0afc1628045013a0db402b802b0c6e5ed418886d500e90116167804d058a0afc0198031012a02ec2a8815b0c6e00dc0728062806f00ac36a8050806300cc018867d010201b4026805f014500c61678033008a01cc201821f03aa02ec2a880a300fe02b405a80370c6e0b1402380312376111c04c4073808a02ec04e8344808b237c022802b017602bc04e8310808b237c01582cf006602ec02781c7039a07442068051015e01cc14584d102ea011405880b680e7237c02693450cea17ba031c519012a19a2019c2cf00ee013415f80730176013c019806100fe1b543da9533082a1044ab780c080670b3c03b804d057e0274039802b005e02ec027807b096e00cc044810d00c5022603c80a88067047c0158033093e1a74962814d25aa28a4934407b89a2018e3b4806280ef) (ReplayFast.packedGroup 4 0x28c06480b7001e15441d483a704060b8c37d83b50046173425d400f8f2218bc1b58041000a027c2179761106a1b3c46380a10c1a0e5c00784df01790036014802b001a062400180130d521a9c04e81e92686152c08282bc801b004c24f80070056000c9ec871b3056027400684b703d23e74a37947f002a021401e802702ba07d434e81cf003242d4846823b21f5006634e93ab0746210484c88a32751003601580030e361544412801303b6127c3538ef10d52001c9ec809d010a60ac027852f2eda14f400d811909a654cc05a946f002a00345648061037600b200ac06500a1004e001800700561c6cc15809d00260ea41d380a5059e080c54d82e32b8d004e0158041005d0046002809f019202dcbaa800f2d8e0172003c02b002a000c04e871b059e001c1948011002e07540e381cd016a02b41d3853f0cf60232008c02b000e0ca4167800307ae1c6c724862f06d6013c20880830022030c0fc81f103fe1eb416280df0d6e21f41ea877b14d20e9c13a8547016e027c002879b084e20d446396670c1a1b8c04594bd00f23212008c02b00061aa4353871b009e004c24083a7002219e41ad817b01250046027802b00061a9c3548011002701f420882cf146e0f0c06882ca8023120400f8110800f000c015804f0d4e1054206824d002e))) (q (ReplayFast.packedGroup 2 0x1c6cc15809d0022005c05683a9074e029411a8000802300ac05c800f001a001c001809d00561c6c00883a9074e080c1a982e305ca0d542298111035e10642b1856b0975004600186a70d5200ac9ec80910e3618bc027836b0142033c1cb8010801f07e4001800d03e21adc35486a7000e0274015871b009e) (q (ReplayFast.packedGroup 1 0x44a680170015000601580030c5e0dac027871b0002002408783a90082032405b809f000a028408487912ec610aa000c00d0146003c00380030056) (ReplayFast.packedGroup 0 0x8400080712c1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36522 : (runProg 6 (evenMask 217) (s36522,get4 s36522 0) p36522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h70 h84 h86 h88 h96 h104 h106 h108 h112 h118 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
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
  have good : Claims4 f s36522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z6560,(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z4436,(R Z7256 u122 122),(R u79 Z752 79)⟩,⟨Z1525,Z5103,Z1525,Z1525⟩,⟨(R u49 Z2551 49),(R Z5744 u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z178,Z3746,(R Z6747 u122 122),Z178⟩,⟨Z986,Z4698,Z7449,Z986⟩,⟨Z1891,(R Z5238 u84 84),Z1891,Z1891⟩,⟨(R u63 Z2814 63),Z5968,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4016,Z6853,(R u65 Z437 65)⟩,⟨Z1291,Z4836,(R Z7739 u118 118),Z1291⟩,⟨Z2083,(R Z5360 u86 86),Z2083,Z2083⟩,⟨Z3082,Z6186,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4212 u84 84) u96 96),Z7128,(R u108 Z606 108)⟩,⟨Z1405,(R Z4975 u112 112),Z1405,Z1405⟩,⟨Z2357,Z5561,Z2357,Z2357⟩,⟨(R u127 Z3256 127),(R Z6346 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,(R Z6599 u122 122),(R u65 Z26 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4498 u112 112),Z7295,(R (R Z810 u96 96) u112 112)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5807 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,Z6768,(R u65 Z233 65)⟩,⟨Z1075,Z4737,(R Z7586 u118 118),Z1075⟩,⟨(R u40 Z1925 40),(R (R Z5281 u84 84) u112 112),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2871 40),Z6008,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z485 u42 42),Z4072,Z7040,(R Z485 u42 42)⟩,⟨Z1307,Z4878,(R (R Z7817 u118 118) u122 122),Z1307⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5388 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3127 63),Z6219,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4262 u86 86),(R Z7161 u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5007 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u106 Z2393 106),(R Z5594 u112 112),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3274 63),(R Z6442 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z6666 u118 118),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4544 u96 96),(R Z7341 u118 118),(R (R Z911 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z5836,Z2684,Z2684⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3854,(R Z6791 u118 118),(R (R u70 Z299 70) u86 86)⟩,⟨(R u88 Z1158 88),(R (R Z4773 u84 84) u96 96),Z7643,(R u88 Z1158 88)⟩,⟨(R u40 Z1981 40),(R Z5311 u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2955 113),Z6112,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4124 u84 84),Z7071,Z512⟩,⟨(R Z1338 u122 122),(R Z4910 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2223 108),(R Z5415 u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3194,Z6252,Z3194,Z3194⟩⟩,⟨⟨(R Z696 u6 6),(R Z4308 u86 86),Z7190,(R Z696 u6 6)⟩,⟨Z1482,(R Z5047 u112 112),Z1482,Z1482⟩,⟨(R u49 Z2511 49),(R Z5643 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3415,Z6483,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R Z6707 u122 122),(R u65 Z117 65)⟩,⟨Z961,Z4630,(R Z7422 u122 122),Z961⟩,⟨(R Z1815 u100 100),(R (R Z5203 u84 84) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2750 u118 118),Z5890,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z353,Z3881,(R Z6828 u122 122),Z353⟩,⟨Z1261,(R Z4802 u96 96),(R Z7695 u118 118),Z1261⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5337 u86 86),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u63 Z3023 63),Z6156,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z577,(R Z4174 u112 112),Z7108,Z577⟩,⟨Z1388,(R Z4936 u84 84),Z1388,Z1388⟩,⟨Z2330,(R Z5510 u96 96),Z2330,Z2330⟩,⟨(R u63 Z3232 63),Z6298,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4368,Z7230,(R u15 Z731 15)⟩,⟨Z1505,(R Z5070 u84 84),Z1505,Z1505⟩,⟨(R u113 Z2534 113),Z5679,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z6524,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z6566 u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4450,Z7262,(R u15 Z759 15)⟩,⟨Z1545,Z5113,Z1545,Z1545⟩,⟨(R (R Z2593 u118 118) u122 122),(R (R Z5749 u96 96) u112 112),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3759,Z6752,(R (R Z191 u84 84) u100 100)⟩,⟨Z1023,(R Z4709 u112 112),Z7453,Z1023⟩,⟨Z1899,(R Z5244 u84 84),Z1899,Z1899⟩,⟨(R u63 Z2826 63),Z5984,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4036 u112 112),(R Z6861 u118 118),(R u65 Z447 65)⟩,⟨Z1295,(R Z4851 u96 96),Z7763,Z1295⟩,⟨(R Z2107 u42 42),(R (R Z5365 u86 86) u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3095 u44 44),Z6194,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4232 u84 84),Z7134,(R u108 Z610 108)⟩,⟨Z1409,Z4983,Z1409,Z1409⟩,⟨Z2364,Z5565,Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6406,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z6619,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4510,Z7304,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1628 u24 24),(R (R Z5144 u96 96) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R Z5812 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3817,Z6776,(R u70 Z275 70)⟩,⟨Z1094,Z4749,(R Z7596 u122 122),Z1094⟩,⟨Z1930,(R Z5287 u84 84),Z1930,Z1930⟩,⟨(R u88 Z2903 88),Z6020,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4080 u96 96),Z7044,(R u106 Z492 106)⟩,⟨Z1315,Z4882,(R Z7850 u122 122),Z1315⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5394 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6226 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4271 u86 86) u96 96),(R Z7170 u118 118),(R u79 Z658 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5011 u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6450,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R Z6672 u122 122),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z915 u86 86),Z4589,(R Z7351 u118 118),(R Z915 u86 86)⟩,⟨(R u106 Z1756 106),(R Z5187 u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5857 u112 112),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,Z6808,(R u15 Z315 15)⟩,⟨Z1171,(R Z4781 u84 84),(R Z7650 u118 118),Z1171⟩,⟨Z2015,(R (R Z5316 u86 86) u96 96),Z2015,Z2015⟩,⟨Z2966,Z6124,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4136,Z7076,(R u15 Z531 15)⟩,⟨Z1343,Z4919,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5419,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3199,Z6258,Z3199,Z3199⟩⟩,⟨⟨(R u70 Z706 70),(R Z4312 u86 86),Z7194,(R u70 Z706 70)⟩,⟨Z1492,(R Z5052 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R Z5648 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R Z6488 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R (R Z6712 u118 118) u122 122),(R u65 Z128 65)⟩,⟨(R Z965 u84 84),Z4638,Z7430,(R Z965 u84 84)⟩,⟨(R u36 Z1822 36),(R (R Z5207 u84 84) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2767,Z5918,Z2767,Z2767⟩⟩,⟨⟨(R u88 Z385 88),Z3902,Z6833,(R u88 Z385 88)⟩,⟨Z1267,Z4817,(R Z7710 u118 118),Z1267⟩,⟨(R u40 Z2040 40),(R (R Z5341 u86 86) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),(R Z6162 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4184,Z7114,(R Z590 u44 44)⟩,⟨Z1393,(R (R Z4941 u86 86) u96 96),Z1393,Z1393⟩,⟨Z2340,Z5530,Z2340,Z2340⟩,⟨(R u63 Z3238 63),Z6308,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4376,(R Z7236 u118 118),(R u15 Z737 15)⟩,⟨Z1509,(R Z5075 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2538 113),(R Z5703 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z6532 u122 122),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z6579,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4462,Z7280,(R u15 Z764 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5123 u112 112),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2597 49),Z5791,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,Z6756,(R u1 Z206 1)⟩,⟨Z1046,(R Z4718 u112 112),(R Z7459 u118 118),Z1046⟩,⟨Z1911,(R (R Z5259 u84 84) u96 96),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z5990,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z4052,(R Z6873 u122 122),Z455⟩,⟨Z1299,Z4868,(R (R Z7768 u118 118) u122 122),Z1299⟩,⟨(R u106 Z2113 106),(R (R Z5370 u86 86) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3106,Z6199,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4240 u84 84) u112 112),Z7142,(R u15 Z620 15)⟩,⟨Z1413,Z4989,Z1413,Z1413⟩,⟨(R Z2374 u42 42),Z5580,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3265 63),Z6412,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z6626 u122 122),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4522 u96 96),(R Z7330 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1659,Z5157,Z1659,Z1659⟩,⟨Z2652,(R Z5824 u112 112),Z2652,Z2652⟩⟩,⟨⟨(R u70 Z286 70),Z3830,Z6781,(R u70 Z286 70)⟩,⟨Z1129,(R Z4757 u96 96),(R Z7631 u122 122),Z1129⟩,⟨(R u40 Z1938 40),(R Z5291 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2917 49),(R Z6026 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z499,Z4098,Z7053,Z499⟩,⟨Z1320,Z4897,Z1320,Z1320⟩,⟨Z2189,(R Z5405 u86 86),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6231 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4284 u86 86),Z7175,Z671⟩,⟨Z1464,Z5026,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z6460,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z6696 u118 118),Z88⟩,⟨Z926,(R Z4606 u112 112),Z7367,Z926⟩,⟨(R u36 Z1773 36),(R (R Z5193 u84 84) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2706 49),(R Z5865 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,Z6818,(R u79 Z331 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4786 u86 86),(R Z7666 u122 122),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2027 u104 104),(R Z5326 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2986 u42 42),Z6131,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z545 79),Z4144,Z7095,(R u79 Z545 79)⟩,⟨Z1369,(R Z4924 u84 84),Z1369,Z1369⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5450 u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3213,Z6272,Z3213,Z3213⟩⟩,⟨⟨(R u70 Z714 70),(R Z4328 u96 96),Z7216,(R u70 Z714 70)⟩,⟨Z1496,Z5056,Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R Z5654 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,Z6495,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z6735,Z141⟩,⟨Z972,Z4648,Z7434,Z972⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5226 u84 84),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2773,(R Z5947 u118 118),Z2773,Z2773⟩⟩,⟨⟨(R u88 Z396 88),Z3980,(R Z6838 u122 122),(R u88 Z396 88)⟩,⟨Z1282,Z4824,(R Z7728 u118 118),Z1282⟩,⟨(R u40 Z2044 40),(R (R Z5348 u86 86) u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z3051 127),(R Z6167 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4192 u84 84) u86 86),Z7118,(R u108 Z595 108)⟩,⟨Z1397,(R (R Z4948 u86 86) u112 112),Z1397,Z1397⟩,⟨Z2344,(R Z5540 u96 96),Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z6314,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4402,Z7242,(R u79 Z744 79)⟩,⟨Z1513,(R Z5080 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2543 49),(R Z5720 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,Z6540,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z6591,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R Z4472 u96 96),(R Z7290 u118 118),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5127 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z5802,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3771,(R Z6762 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1070 u86 86),Z4728,Z7567,(R Z1070 u86 86)⟩,⟨Z1920,(R (R Z5265 u84 84) u96 96),Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z5996,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z480,(R Z4060 u86 86),(R Z6881 u118 118),Z480⟩,⟨Z1303,Z4873,(R Z7794 u118 118),Z1303⟩,⟨Z2125,(R Z5384 u86 86),Z2125,Z2125⟩,⟨(R u108 Z3116 108),Z6210,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4250 u84 84),Z7149,(R u15 Z633 15)⟩,⟨Z1424,Z4999,Z1424,Z1424⟩,⟨Z2382,Z5584,Z2382,Z2382⟩,⟨(R u63 Z3270 63),Z6428,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z6660,(R u1 Z43 1)⟩,⟨Z886,(R Z4536 u96 96),Z7334,Z886⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2666 36),(R Z5832 u112 112),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u70 Z295 70),Z3845,Z6785,(R u70 Z295 70)⟩,⟨(R Z1150 u24 24),Z4767,Z7639,(R Z1150 u24 24)⟩,⟨(R u70 Z1968 70),(R (R Z5307 u84 84) u112 112),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u49 Z2930 49),Z6104,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4112,(R Z7066 u118 118),(R u106 Z503 106)⟩,⟨Z1328,Z4903,Z1328,Z1328⟩,⟨(R Z2214 u44 44),(R Z5411 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z6244,Z3175,Z3175⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4298 u86 86) u112 112),Z7184,(R Z692 u6 6)⟩,⟨Z1478,Z5033,Z1478,Z1478⟩,⟨(R u40 Z2469 40),(R Z5628 u112 112),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3357,Z6472,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R Z6702 u118 118),(R u1 Z100 1)⟩,⟨Z939,Z4616,Z7392,Z939⟩,⟨Z1810,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1810,Z1810⟩,⟨(R u113 Z2739 113),(R Z5870 u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3877,Z6823,(R u79 Z341 79)⟩,⟨Z1235,(R (R Z4795 u86 86) u112 112),(R Z7685 u118 118),Z1235⟩,⟨(R u40 Z2032 40),(R Z5331 u86 86),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2990 u42 42),Z6146,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,Z7099,(R u79 Z556 79)⟩,⟨Z1376,(R Z4932 u84 84),Z1376,Z1376⟩,⟨Z2319,(R Z5484 u112 112),Z2319,Z2319⟩,⟨(R Z3226 u122 122),(R Z6286 u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4354 u112 112),(R Z7226 u122 122),(R u15 Z726 15)⟩,⟨Z1501,(R Z5064 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2530 113),(R Z5661 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z6510,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3739,Z6740,(R u36 Z160 36)⟩,⟨Z979,Z4691,(R Z7442 u118 118),Z979⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z5232 u84 84),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2777,Z5962,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z415 1),Z4000,Z6845,(R u1 Z415 1)⟩,⟨Z1287,Z4829,Z7733,Z1287⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z5352 u86 86) u96 96),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u127 Z3062 127),Z6174,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z602,(R Z4202 u84 84),Z7124,Z602⟩,⟨Z1401,Z4966,Z1401,Z1401⟩,⟨Z2350,Z5556,Z2350,Z2350⟩,⟨(R u127 Z3252 127),Z6336,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4422,(R Z7247 u122 122),(R u79 Z748 79)⟩,⟨Z1517,(R Z5085 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2547 49),(R Z5724 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z6555,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R Z6562 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4438,Z7257,(R u79 Z753 79)⟩,⟨Z1532,(R Z5104 u96 96),Z1532,Z1532⟩,⟨(R u113 Z2570 113),(R Z5746 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3747,Z6748,(R Z188 u84 84)⟩,⟨Z990,Z4704,Z7450,Z990⟩,⟨Z1892,(R Z5239 u84 84),Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z5970,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4018,(R Z6854 u118 118),(R u65 Z440 65)⟩,⟨Z1292,Z4837,(R Z7740 u122 122),Z1292⟩,⟨Z2095,(R Z5361 u86 86),Z2095,Z2095⟩,⟨Z3084,Z6188,Z3084,Z3084⟩⟩,⟨⟨(R u108 Z607 108),(R Z4218 u84 84),Z7129,(R u108 Z607 108)⟩,⟨Z1406,Z4978,Z1406,Z1406⟩,⟨Z2358,(R Z5562 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z6348 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R Z6600 u122 122),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4500 u112 112),Z7296,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z5808,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z6769,(R u65 Z237 65)⟩,⟨Z1081,Z4738,(R Z7587 u122 122),Z1081⟩,⟨(R u40 Z1926 40),(R Z5282 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2873 40),Z6015,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z488,Z4074,Z7041,Z488⟩,⟨Z1308,(R Z4879 u112 112),(R Z7840 u118 118),Z1308⟩,⟨(R u106 Z2169 106),(R Z5389 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3128 63),Z6220,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4264 u86 86),Z7167,(R u79 Z648 79)⟩,⟨(R Z1443 u96 96),(R (R Z5008 u96 96) u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2394,Z5595,Z2394,Z2394⟩,⟨(R u127 Z3291 127),(R Z6444 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z6667 u118 118),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4548 u96 96),(R Z7342 u122 122),(R (R Z912 u84 84) u86 86)⟩,⟨Z1712,(R Z5183 u112 112),Z1712,Z1712⟩,⟨(R Z2694 u100 100),Z5837,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z300,Z3858,(R Z6792 u122 122),Z300⟩,⟨(R u88 Z1159 88),(R Z4775 u84 84),Z7644,(R u88 Z1159 88)⟩,⟨(R u40 Z1983 40),(R Z5312 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2956 113),Z6118,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4126 u86 86),Z7072,(R u15 Z513 15)⟩,⟨(R Z1339 u122 122),Z4916,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2224 108),(R Z5416 u86 86),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3195,Z6254,Z3195,Z3195⟩⟩,⟨⟨(R Z697 u6 6),(R Z4309 u86 86),Z7191,(R Z697 u6 6)⟩,⟨Z1483,Z5048,Z1483,Z1483⟩,⟨(R u49 Z2512 49),Z5644,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3417,Z6484,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,(R Z6708 u122 122),(R u65 Z118 65)⟩,⟨Z962,Z4632,Z7423,Z962⟩,⟨Z1817,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1817,Z1817⟩,⟨Z2756,Z5891,Z2756,Z2756⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3883,Z6829,(R (R Z374 u6 6) u24 24)⟩,⟨Z1262,Z4805,Z7702,Z1262⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5338 u86 86),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3024 63),Z6158,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,(R Z4176 u112 112),Z7109,Z579⟩,⟨Z1389,(R Z4938 u86 86),Z1389,Z1389⟩,⟨Z2331,Z5520,Z2331,Z2331⟩,⟨(R u63 Z3233 63),Z6300,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4370,Z7232,(R u15 Z732 15)⟩,⟨Z1506,(R Z5071 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z5683 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z6526 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R Z6567 u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4452,(R Z7263 u118 118),(R u15 Z760 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5114,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2594,(R Z5750 u96 96),Z2594,Z2594⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3760,Z6753,(R (R Z192 u84 84) u100 100)⟩,⟨Z1025,(R Z4710 u112 112),Z7455,Z1025⟩,⟨Z1900,(R Z5245 u84 84),Z1900,Z1900⟩,⟨(R u127 Z2834 127),Z5985,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4038,(R Z6862 u122 122),(R u65 Z449 65)⟩,⟨Z1296,(R (R Z4855 u96 96) u112 112),(R Z7764 u118 118),Z1296⟩,⟨(R Z2108 u42 42),(R (R Z5367 u86 86) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3096 u44 44),Z6195,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4234 u84 84),(R Z7135 u118 118),(R u108 Z611 108)⟩,⟨Z1410,Z4986,Z1410,Z1410⟩,⟨Z2368,(R Z5573 u112 112),Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z6408,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z6620,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4512,(R Z7305 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1629,(R Z5145 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z5813 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3823,(R Z6777 u118 118),(R u70 Z277 70)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4750,(R Z7604 u122 122),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1932,(R (R Z5288 u84 84) u112 112),Z1932,Z1932⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6022 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u106 Z495 106),Z4086,Z7050,(R u106 Z495 106)⟩,⟨Z1316,(R Z4890 u112 112),(R (R Z7851 u118 118) u122 122),Z1316⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5395 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3153 127),(R Z6227 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4272 u86 86) u96 96),(R Z7171 u122 122),(R u79 Z659 79)⟩,⟨Z1447,Z5021,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5604 u96 96) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6452,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,Z6691,(R u70 (R u65 Z68 65) 70)⟩,⟨Z917,Z4590,(R Z7352 u122 122),Z917⟩,⟨(R Z1761 u100 100),(R Z5189 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5859 u112 112),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,Z6815,(R u15 Z318 15)⟩,⟨Z1181,(R Z4782 u84 84),Z7656,Z1181⟩,⟨Z2016,(R Z5318 u86 86),Z2016,Z2016⟩,⟨Z2972,Z6126,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z539 79),Z4138,Z7078,(R u79 Z539 79)⟩,⟨Z1345,Z4920,Z1345,Z1345⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5420 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3200,Z6260,Z3200,Z3200⟩⟩,⟨⟨(R u70 Z708 70),Z4314,Z7198,(R u70 Z708 70)⟩,⟨Z1493,(R Z5053 u112 112),Z1493,Z1493⟩,⟨(R u49 Z2519 49),(R Z5649 u112 112),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3433,(R Z6490 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z6731,(R u65 Z129 65)⟩,⟨(R Z966 u84 84),Z4640,Z7431,(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5222 u84 84),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2768,Z5931,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z390 70),Z3922,Z6835,(R u70 Z390 70)⟩,⟨Z1268,Z4818,Z7720,Z1268⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5343 u86 86),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u127 Z3045 127),(R Z6163 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4186,Z7115,(R Z591 u44 44)⟩,⟨Z1394,(R Z4943 u86 86),Z1394,Z1394⟩,⟨Z2341,Z5531,Z2341,Z2341⟩,⟨(R u63 Z3241 63),Z6310,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4378 u96 96),(R Z7237 u122 122),(R u15 Z741 15)⟩,⟨Z1510,(R Z5076 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z5704 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z6535,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,Z6580,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4464,(R Z7281 u118 118),(R u15 Z765 15)⟩,⟨(R Z1551 u86 86),Z5124,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2598 49),(R Z5792 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3764,Z6758,(R u1 Z207 1)⟩,⟨Z1048,(R Z4720 u112 112),(R Z7460 u122 122),Z1048⟩,⟨Z1912,(R (R Z5260 u84 84) u96 96),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z5991,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,(R Z4054 u84 84),Z6878,Z459⟩,⟨Z1300,Z4870,(R Z7774 u118 118),Z1300⟩,⟨(R u106 Z2115 106),(R (R Z5371 u86 86) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u108 Z3107 108),Z6200,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4242 u84 84),(R Z7143 u118 118),(R u15 Z621 15)⟩,⟨Z1414,Z4990,Z1414,Z1414⟩,⟨(R u106 Z2379 106),(R Z5581 u112 112),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3266 63),Z6416,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z6627 u122 122),(R u1 Z37 1)⟩,⟨Z864,(R Z4524 u96 96),(R Z7331 u122 122),Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5160,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2654,Z5825,Z2654,Z2654⟩⟩,⟨⟨(R u70 Z288 70),Z3832,Z6782,(R u70 Z288 70)⟩,⟨Z1141,Z4759,(R (R Z7632 u118 118) u122 122),Z1141⟩,⟨Z1941,(R (R Z5303 u84 84) u112 112),Z1941,Z1941⟩,⟨(R u49 Z2920 49),(R Z6027 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4100,Z7056,(R u106 Z500 106)⟩,⟨Z1322,(R Z4898 u112 112),Z1322,Z1322⟩,⟨Z2203,(R (R Z5408 u86 86) u112 112),Z2203,Z2203⟩,⟨(R u127 Z3164 127),(R Z6232 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z678,(R Z4290 u86 86),Z7176,Z678⟩,⟨Z1465,Z5027,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5621 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6464,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R Z6698 u122 122),(R u1 Z89 1)⟩,⟨Z934,(R Z4608 u112 112),(R Z7368 u118 118),Z934⟩,⟨(R u36 Z1774 36),(R (R Z5194 u84 84) u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2707 49),Z5867,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,Z6819,(R u79 Z334 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4788 u86 86) u96 96),(R Z7676 u118 118),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5327 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2987,Z6132,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z550 79),(R Z4146 u96 96),Z7096,(R u79 Z550 79)⟩,⟨Z1370,(R (R Z4926 u84 84) u96 96),Z1370,Z1370⟩,⟨Z2295,(R Z5463 u96 96),Z2295,Z2295⟩,⟨Z3219,Z6280,Z3219,Z3219⟩⟩,⟨⟨(R u70 Z715 70),Z4334,Z7217,(R u70 Z715 70)⟩,⟨Z1497,(R (R Z5057 u84 84) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z5655 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z6496,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3733,Z6736,(R u36 Z150 36)⟩,⟨Z973,Z4676,Z7435,Z973⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5227 u84 84),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2774,Z5958,Z2774,Z2774⟩⟩,⟨⟨Z406,(R Z3982 u84 84),Z6839,Z406⟩,⟨Z1283,Z4825,(R Z7730 u118 118),Z1283⟩,⟨(R u40 Z2045 40),(R Z5349 u86 86),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z3056 127),(R Z6168 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z599,(R Z4194 u84 84),Z7119,Z599⟩,⟨Z1398,(R Z4949 u86 86),Z1398,Z1398⟩,⟨Z2345,(R Z5541 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z6320,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4404,Z7244,(R u79 Z745 79)⟩,⟨Z1514,(R Z5082 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R (R Z5721 u96 96) u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z6546,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z6592,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z4478,(R Z7291 u122 122),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5129,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z5803 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3773,(R Z6763 u122 122),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1071 u86 86),Z4732,(R Z7577 u122 122),(R Z1071 u86 86)⟩,⟨Z1922,(R (R Z5266 u84 84) u96 96),Z1922,Z1922⟩,⟨(R u127 Z2852 127),Z6000,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4064,(R Z6882 u122 122),(R Z482 u42 42)⟩,⟨Z1304,Z4874,(R Z7795 u122 122),Z1304⟩,⟨Z2135,(R Z5385 u86 86),Z2135,Z2135⟩,⟨(R u108 Z3117 108),Z6211,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4254 u86 86),(R Z7150 u118 118),(R u15 Z634 15)⟩,⟨Z1430,Z5000,Z1430,Z1430⟩,⟨Z2384,Z5585,Z2384,Z2384⟩,⟨(R u63 Z3271 63),Z6434,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z6662,(R u1 Z44 1)⟩,⟨Z887,(R (R Z4538 u96 96) u112 112),Z7335,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5167,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2667 36),(R Z5833 u112 112),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3847,Z6787,(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z4768 u84 84) u86 86),Z7640,(R Z1153 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5308 u84 84) u112 112),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6106,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4116,(R Z7067 u122 122),(R u106 Z504 106)⟩,⟨Z1331,(R Z4904 u84 84),Z1331,Z1331⟩,⟨Z2215,(R (R Z5412 u86 86) u112 112),Z2215,Z2215⟩,⟨Z3177,Z6246,Z3177,Z3177⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4300 u86 86) u112 112),Z7185,(R Z693 u6 6)⟩,⟨Z1479,Z5034,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z5630,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,Z6479,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,(R Z6703 u118 118),(R u1 Z104 1)⟩,⟨Z940,Z4617,(R Z7395 u118 118),Z940⟩,⟨(R Z1812 u100 100),(R (R Z5199 u84 84) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2743 113),(R Z5871 u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3878,Z6825,(R u79 Z343 79)⟩,⟨Z1248,(R Z4796 u86 86),(R (R Z7687 u118 118) u122 122),Z1248⟩,⟨(R u40 Z2033 40),(R Z5332 u86 86),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2991 u42 42),Z6147,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,Z7104,(R u79 Z557 79)⟩,⟨Z1377,(R (R Z4933 u84 84) u112 112),Z1377,Z1377⟩,⟨Z2321,(R Z5495 u112 112),Z2321,Z2321⟩,⟨(R Z3227 u118 118),(R Z6288 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4356 u112 112),Z7227,(R u15 Z727 15)⟩,⟨Z1502,(R Z5065 u84 84),Z1502,Z1502⟩,⟨(R u113 Z2531 113),(R Z5662 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z6512,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3741,Z6744,(R u36 Z161 36)⟩,⟨Z980,Z4692,Z7444,Z980⟩,⟨Z1871,(R Z5234 u84 84),Z1871,Z1871⟩,⟨Z2778,Z5963,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z420 1),Z4002,(R Z6846 u118 118),(R u1 Z420 1)⟩,⟨Z1288,Z4830,Z7735,Z1288⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5354 u86 86),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3063 127),Z6176,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z603,(R Z4204 u84 84),Z7125,Z603⟩,⟨Z1402,(R Z4968 u96 96),Z1402,Z1402⟩,⟨Z2351,Z5557,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z6338,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4424,Z7248,(R u79 Z749 79)⟩,⟨Z1518,(R Z5086 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2548 49),(R (R Z5728 u96 96) u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3510,Z6556,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R Z6563 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4440,Z7259,(R u79 Z755 79)⟩,⟨Z1533,Z5110,Z1533,Z1533⟩,⟨(R u113 Z2571 113),(R (R Z5747 u96 96) u112 112),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3756,Z6749,(R Z189 u100 100)⟩,⟨(R Z995 u24 24),Z4706,(R Z7451 u118 118),(R Z995 u24 24)⟩,⟨Z1894,(R Z5241 u84 84),Z1894,Z1894⟩,⟨(R u63 Z2821 63),Z5980,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4032,(R Z6855 u122 122),(R u65 Z441 65)⟩,⟨Z1293,(R Z4845 u112 112),Z7745,Z1293⟩,⟨(R Z2104 u42 42),(R Z5362 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,Z6190,Z3086,Z3086⟩⟩,⟨⟨Z608,(R Z4222 u84 84),Z7131,Z608⟩,⟨Z1407,(R Z4980 u96 96),Z1407,Z1407⟩,⟨Z2362,Z5563,Z2362,Z2362⟩,⟨(R u127 Z3258 127),Z6402,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z6608,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,Z7297,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5137,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z5810,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3814,Z6773,(R u65 Z238 65)⟩,⟨Z1083,(R Z4740 u96 96),Z7594,Z1083⟩,⟨(R u40 Z1927 40),(R Z5283 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2881 u24 24),Z6016,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 Z489 106),Z4076,Z7042,(R u106 Z489 106)⟩,⟨Z1311,Z4880,(R (R Z7842 u118 118) u122 122),Z1311⟩,⟨(R u106 Z2171 106),(R Z5391 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),Z6222,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4266 u86 86),(R Z7168 u118 118),(R u79 Z656 79)⟩,⟨(R Z1444 u84 84),(R Z5009 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2398 u112 112),(R Z5599 u96 96),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3292 127),(R Z6446 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z6668 u118 118),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4550 u96 96),Z7349,(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1737 u42 42),Z5184,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2695 u84 84),(R Z5853 u112 112),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3859,Z6806,(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R Z4776 u84 84),Z7648,(R u88 Z1161 88)⟩,⟨Z1989,(R Z5314 u86 86),Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6120,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4130,Z7073,(R u15 Z518 15)⟩,⟨(R Z1340 u122 122),(R Z4917 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2225 108),(R Z5417 u86 86),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3196,Z6255,Z3196,Z3196⟩⟩,⟨⟨(R u70 Z702 70),(R Z4310 u86 86),Z7192,(R u70 Z702 70)⟩,⟨Z1490,Z5050,Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z5646,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z6486 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R (R Z6710 u118 118) u122 122),(R u65 Z126 65)⟩,⟨Z963,(R Z4634 u112 112),Z7424,Z963⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5205 u84 84) u86 86),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2761,Z5907,Z2761,Z2761⟩⟩,⟨⟨(R u70 Z380 70),Z3885,Z6830,(R u70 Z380 70)⟩,⟨Z1264,(R Z4809 u112 112),(R Z7703 u118 118),Z1264⟩,⟨(R u40 Z2038 40),(R Z5339 u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3025 63),Z6159,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4178,Z7110,(R Z588 u44 44)⟩,⟨Z1390,(R Z4939 u86 86),Z1390,Z1390⟩,⟨Z2338,(R Z5521 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z6304,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4372,Z7234,(R u15 Z735 15)⟩,⟨Z1507,(R Z5072 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2536 113),(R Z5694 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z6528 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R Z6568 u122 122),(R u1 Z14 1)⟩,⟨(R u15 Z761 15),(R Z4454 u112 112),(R Z7264 u122 122),(R u15 Z761 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5116 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2595 49),(R Z5751 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3761,Z6754,(R (R Z193 u84 84) u100 100)⟩,⟨Z1038,(R Z4712 u112 112),Z7457,Z1038⟩,⟨Z1901,(R Z5246 u84 84),Z1901,Z1901⟩,⟨(R u127 Z2837 127),Z5986,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,Z6870,(R u65 Z450 65)⟩,⟨Z1297,(R Z4857 u96 96),(R Z7766 u118 118),Z1297⟩,⟨Z2109,(R (R Z5368 u86 86) u96 96),Z2109,Z2109⟩,⟨(R Z3097 u44 44),Z6196,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z612,(R Z4236 u84 84),(R Z7136 u122 122),Z612⟩,⟨Z1411,(R Z4987 u112 112),Z1411,Z1411⟩,⟨(R Z2369 u42 42),(R Z5577 u112 112),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3263 127),Z6410,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,(R Z6623 u118 118),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4518 u96 96),(R Z7306 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1630 u24 24),(R Z5146 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,Z5814,Z2645,Z2645⟩⟩,⟨⟨(R u70 Z282 70),Z3826,(R Z6778 u122 122),(R u70 Z282 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4752 u86 86),(R Z7611 u122 122),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u40 Z1935 40),(R Z5289 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2912,(R Z6023 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z497,Z4088,(R Z7051 u118 118),Z497⟩,⟨Z1317,Z4893,(R (R Z7852 u118 118) u122 122),Z1317⟩,⟨(R u106 Z2180 106),(R Z5396 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3154 127),(R Z6228 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4278 u86 86),(R (R Z7172 u118 118) u122 122),(R u79 Z660 79)⟩,⟨Z1452,Z5024,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5605 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z6454,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,Z6692,(R u65 Z69 65)⟩,⟨Z922,Z4592,Z7359,Z922⟩,⟨Z1765,Z5191,Z1765,Z1765⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z5863 u112 112),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R Z6816 u118 118),(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),(R Z4783 u84 84),Z7657,(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),(R (R Z5323 u86 86) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2976,Z6128,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z543 79),Z4140,Z7079,(R u79 Z543 79)⟩,⟨Z1364,(R (R Z4921 u84 84) u86 86),Z1364,Z1364⟩,⟨(R u108 Z2278 108),(R Z5439 u112 112),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3201,Z6262,Z3201,Z3201⟩⟩,⟨⟨(R u70 Z711 70),Z4322,Z7199,(R u70 Z711 70)⟩,⟨Z1494,Z5054,Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z5650,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z6492 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z6732,(R u65 Z130 65)⟩,⟨(R Z967 u84 84),Z4644,(R Z7432 u118 118),(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5223 u84 84),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2769,Z5942,Z2769,Z2769⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3976,Z6836,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1273,(R Z4822 u112 112),(R Z7721 u118 118),Z1273⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5344 u86 86),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u127 Z3049 127),(R Z6164 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z593,Z4188,(R Z7116 u118 118),Z593⟩,⟨Z1395,(R Z4944 u86 86),Z1395,Z1395⟩,⟨Z2342,(R Z5533 u96 96),Z2342,Z2342⟩,⟨(R u63 Z3242 63),Z6311,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4380 u96 96),Z7238,(R u79 Z742 79)⟩,⟨Z1511,(R (R Z5077 u86 86) u96 96),Z1511,Z1511⟩,⟨Z2541,Z5706,Z2541,Z2541⟩,⟨Z3491,Z6536,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z6587,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4466,Z7287,(R u15 Z766 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5125,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2607 49),Z5793,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z6760,(R u1 Z213 1)⟩,⟨Z1063,Z4724,(R Z7484 u118 118),Z1063⟩,⟨Z1918,(R (R Z5263 u84 84) u96 96),Z1918,Z1918⟩,⟨(R u127 Z2847 127),Z5992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,(R Z4056 u84 84),(R Z6879 u118 118),Z460⟩,⟨Z1301,Z4871,(R Z7785 u118 118),Z1301⟩,⟨(R u106 Z2116 106),(R (R Z5372 u86 86) u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3114 108),Z6202,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4244 u84 84),(R Z7144 u122 122),(R u15 Z622 15)⟩,⟨Z1418,(R Z4991 u96 96),Z1418,Z1418⟩,⟨(R u106 Z2380 106),(R Z5582 u112 112),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3267 63),Z6420,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z6628 u122 122),(R u1 Z38 1)⟩,⟨Z875,(R Z4532 u96 96),Z7332,Z875⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5161 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2656,(R Z5828 u112 112),Z2656,Z2656⟩⟩,⟨⟨(R u70 Z291 70),Z3842,Z6783,(R u70 Z291 70)⟩,⟨Z1142,Z4763,Z7633,Z1142⟩,⟨(R u70 Z1957 70),(R Z5304 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u49 Z2921 49),(R Z6028 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4106 u112 112),Z7057,(R u106 Z501 106)⟩,⟨Z1325,(R Z4899 u112 112),Z1325,Z1325⟩,⟨(R Z2211 u44 44),(R Z5409 u86 86),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3165 127),Z6234,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z684,(R Z4292 u86 86),Z7177,Z684⟩,⟨Z1470,Z5028,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5622,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6470,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R Z6699 u122 122),(R u1 Z91 1)⟩,⟨Z935,Z4610,(R Z7369 u122 122),Z935⟩,⟨Z1808,(R (R Z5195 u84 84) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z5868,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,Z6820,(R u79 Z335 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4790 u86 86),(R Z7683 u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2029,(R Z5328 u86 86),Z2029,Z2029⟩,⟨(R Z2988 u42 42),Z6136,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4148 u96 96),Z7097,(R u79 Z551 79)⟩,⟨Z1371,(R Z4928 u84 84),Z1371,Z1371⟩,⟨Z2300,(R Z5477 u112 112),Z2300,Z2300⟩,⟨(R (R Z3224 u118 118) u122 122),Z6282,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u70 Z717 70),Z4338,Z7218,(R u70 Z717 70)⟩,⟨Z1499,(R Z5060 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R (R Z5659 u96 96) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z6500,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3735,Z6737,Z158⟩,⟨Z974,(R Z4678 u112 112),Z7440,Z974⟩,⟨(R u36 Z1834 36),(R Z5229 u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2775,Z5959,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z411 1),(R Z3984 u84 84),Z6840,(R u1 Z411 1)⟩,⟨Z1285,Z4826,(R Z7731 u122 122),Z1285⟩,⟨(R u40 Z2046 40),(R Z5350 u86 86),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3057 127),Z6170,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4198 u84 84),Z7120,(R u108 Z600 108)⟩,⟨Z1399,(R Z4950 u86 86),Z1399,Z1399⟩,⟨Z2347,Z5554,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z6326,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4406 u112 112),Z7245,(R u79 Z746 79)⟩,⟨Z1515,(R Z5083 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2545 49),(R Z5722 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,Z6547,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z6595 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4482,(R (R Z7292 u118 118) u122 122),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5130,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z5804,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3774,Z6764,(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1072 u86 86),(R Z4734 u84 84),Z7584,(R Z1072 u86 86)⟩,⟨Z1923,(R (R Z5267 u84 84) u96 96),Z1923,Z1923⟩,⟨Z2859,Z6006,Z2859,Z2859⟩⟩,⟨⟨(R Z483 u42 42),Z4068,(R (R Z6883 u118 118) u122 122),(R Z483 u42 42)⟩,⟨Z1305,Z4875,(R (R Z7796 u118 118) u122 122),Z1305⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5386 u86 86) u112 112),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3119 u122 122),Z6212,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4258 u86 86),(R Z7151 u122 122),(R u79 Z645 79)⟩,⟨Z1436,(R Z5003 u96 96),Z1436,Z1436⟩,⟨(R u106 Z2391 106),Z5586,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3272 63),Z6436,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z6663,(R u1 Z45 1)⟩,⟨Z888,(R (R Z4540 u96 96) u112 112),Z7339,Z888⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5168 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R Z5834 u112 112),Z2669,Z2669⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3848,Z6789,(R (R u70 Z297 70) u86 86)⟩,⟨(R Z1154 u24 24),(R Z4770 u84 84),(R Z7641 u118 118),(R Z1154 u24 24)⟩,⟨Z1977,(R (R Z5309 u84 84) u112 112),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6108,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4120,Z7069,(R u106 Z505 106)⟩,⟨(R Z1336 u122 122),(R Z4905 u86 86),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2217 108),(R (R Z5413 u86 86) u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3182,Z6248,Z3182,Z3182⟩⟩,⟨⟨Z694,(R Z4302 u86 86),(R Z7186 u118 118),Z694⟩,⟨Z1480,Z5035,Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z5638,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,Z6480,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R Z6704 u118 118),(R u65 Z115 65)⟩,⟨Z941,Z4618,(R (R Z7397 u118 118) u122 122),Z941⟩,⟨(R Z1813 u100 100),(R (R Z5200 u84 84) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2744 113),Z5875,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3879,Z6826,(R u79 Z344 79)⟩,⟨Z1259,(R Z4797 u86 86),Z7688,Z1259⟩,⟨(R u40 Z2034 40),(R Z5335 u86 86),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3018,Z6148,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4170,(R Z7106 u122 122),Z562⟩,⟨Z1381,(R Z4934 u84 84),Z1381,Z1381⟩,⟨Z2326,(R Z5504 u112 112),Z2326,Z2326⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6290 u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z728 15),Z4358,Z7228,(R u15 Z728 15)⟩,⟨Z1503,(R Z5068 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z5676 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,Z6520,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3743,Z6745,Z162⟩,⟨Z984,(R Z4694 u112 112),Z7445,Z984⟩,⟨Z1873,(R Z5235 u84 84),Z1873,Z1873⟩,⟨Z2779,Z5964,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z426 1),(R Z4006 u96 96),(R Z6847 u122 122),(R u1 Z426 1)⟩,⟨Z1289,Z4832,Z7737,Z1289⟩,⟨(R u40 Z2050 40),(R Z5355 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3068,Z6182,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z604 108),(R Z4206 u84 84),(R Z7126 u118 118),(R u108 Z604 108)⟩,⟨Z1403,Z4970,Z1403,Z1403⟩,⟨Z2352,Z5558,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z6339,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4426 u96 96),Z7254,(R u79 Z750 79)⟩,⟨Z1519,(R Z5087 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2549 49),(R Z5729 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z6558,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,(R Z6564 u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z4448,Z7261,(R u79 Z757 79)⟩,⟨Z1536,(R Z5111 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2577 113),(R (R Z5748 u96 96) u112 112),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3758,Z6751,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z996 u24 24),Z4708,(R Z7452 u122 122),(R Z996 u24 24)⟩,⟨Z1896,(R (R Z5243 u84 84) u112 112),Z1896,Z1896⟩,⟨(R u63 Z2824 63),Z5982,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4034 u112 112),Z6857,(R u65 Z446 65)⟩,⟨Z1294,(R Z4850 u96 96),(R Z7746 u118 118),Z1294⟩,⟨(R Z2105 u42 42),(R (R Z5364 u86 86) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3094 u44 44),Z6192,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4224 u84 84),Z7133,(R u108 Z609 108)⟩,⟨Z1408,Z4982,Z1408,Z1408⟩,⟨Z2363,Z5564,Z2363,Z2363⟩,⟨(R u127 Z3259 127),Z6404,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z6616,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4506,Z7298,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5140 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R Z5811 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,Z6775,(R u65 Z239 65)⟩,⟨Z1085,Z4742,(R Z7595 u118 118),Z1085⟩,⟨Z1929,(R Z5284 u84 84),Z1929,Z1929⟩,⟨(R u88 Z2892 88),Z6019,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z491,(R Z4078 u96 96),Z7043,Z491⟩,⟨Z1314,Z4881,(R Z7849 u118 118),Z1314⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5393 u86 86) u112 112),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3151 127),Z6224,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4270 u86 86) u96 96),(R Z7169 u122 122),(R u79 Z657 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5010 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2401,(R Z5600 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R Z6448 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R Z6671 u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z914 u84 84),(R Z4552 u96 96),Z7350,(R Z914 u84 84)⟩,⟨(R u106 Z1755 106),Z5186,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5856,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z6807,(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R (R Z4780 u84 84) u112 112),Z7649,(R u88 Z1162 88)⟩,⟨Z1990,(R Z5315 u86 86),Z1990,Z1990⟩,⟨(R Z2961 u122 122),Z6122,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4134,Z7074,(R u15 Z519 15)⟩,⟨Z1341,Z4918,Z1341,Z1341⟩,⟨Z2241,Z5418,Z2241,Z2241⟩,⟨Z3197,Z6256,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z705 70),(R Z4311 u86 86),Z7193,(R u70 Z705 70)⟩,⟨Z1491,(R Z5051 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R Z5647 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R Z6487 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R (R Z6711 u118 118) u122 122),(R u65 Z127 65)⟩,⟨(R Z964 u84 84),(R Z4636 u112 112),Z7425,(R Z964 u84 84)⟩,⟨(R u36 Z1821 36),(R (R Z5206 u84 84) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2762,Z5915,Z2762,Z2762⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3886,Z6831,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1265,(R Z4815 u96 96),Z7709,Z1265⟩,⟨(R u40 Z2039 40),(R Z5340 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3036 63),Z6160,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4180,Z7112,(R Z589 u44 44)⟩,⟨Z1392,(R Z4940 u86 86),Z1392,Z1392⟩,⟨Z2339,(R Z5528 u112 112),Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z6306,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4374,Z7235,(R u15 Z736 15)⟩,⟨Z1508,(R Z5074 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R Z5702 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R Z6530 u122 122),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3553,Z6571,(R u1 Z16 1)⟩,⟨(R u15 Z762 15),(R Z4456 u112 112),Z7269,(R u15 Z762 15)⟩,⟨(R Z1549 u96 96),Z5119,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2596 49),(R Z5752 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z194,Z3762,Z6755,Z194⟩,⟨Z1045,(R Z4716 u112 112),Z7458,Z1045⟩,⟨Z1905,(R (R Z5254 u84 84) u112 112),Z1905,Z1905⟩,⟨(R u127 Z2840 127),Z5987,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4048,(R Z6872 u118 118),(R u65 Z452 65)⟩,⟨Z1298,(R Z4858 u96 96),(R Z7767 u122 122),Z1298⟩,⟨(R u106 Z2110 106),(R (R (R Z5369 u86 86) u96 96) u112 112),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u108 Z3105 108),Z6198,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z618,(R (R Z4238 u84 84) u112 112),Z7139,Z618⟩,⟨Z1412,Z4988,Z1412,Z1412⟩,⟨(R Z2373 u42 42),Z5579,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3264,Z6411,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z6624 u118 118),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4520 u96 96),Z7321,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1631 u24 24),(R Z5147 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,Z5815,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z284 70),Z3829,Z6780,(R u70 Z284 70)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4754,Z7620,(R (R Z1102 u6 6) u24 24)⟩,⟨(R u40 Z1936 40),(R Z5290 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2914 49),(R Z6024 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4092,(R Z7052 u122 122),(R u106 Z498 106)⟩,⟨Z1319,(R Z4894 u112 112),Z1319,Z1319⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5404 u86 86) u112 112),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3162 127),(R Z6230 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R Z4282 u86 86),Z7173,Z669⟩,⟨Z1455,(R Z5025 u112 112),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z6456,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R Z6695 u118 118),(R u65 Z71 65)⟩,⟨Z925,(R Z4605 u112 112),(R Z7360 u118 118),Z925⟩,⟨(R u36 Z1770 36),Z5192,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,(R Z5864 u112 112),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R Z6817 u122 122),(R u79 Z328 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4785 u86 86),(R Z7665 u118 118),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2025 u104 104),(R Z5325 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2978,Z6130,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z544 79),Z4142,(R Z7081 u122 122),(R u79 Z544 79)⟩,⟨Z1366,(R Z4923 u84 84),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5442,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3203,Z6270,Z3203,Z3203⟩⟩,⟨⟨(R u70 Z712 70),(R Z4326 u96 96),Z7215,(R u70 Z712 70)⟩,⟨Z1495,Z5055,Z1495,Z1495⟩,⟨(R u113 Z2525 113),Z5652,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z6494,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3722,Z6733,Z139⟩,⟨Z969,Z4646,(R Z7433 u122 122),Z969⟩,⟨(R u36 Z1828 36),(R (R Z5224 u84 84) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2770,Z5943,Z2770,Z2770⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3978,(R Z6837 u118 118),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1274,Z4823,Z7727,Z1274⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5347 u86 86),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u127 Z3050 127),(R Z6166 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z594,(R (R Z4190 u84 84) u86 86),(R Z7117 u122 122),Z594⟩,⟨Z1396,(R Z4947 u86 86),Z1396,Z1396⟩,⟨Z2343,(R (R Z5538 u96 96) u112 112),Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z6312,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4390,Z7240,(R u79 Z743 79)⟩,⟨Z1512,(R Z5079 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2542 49),(R Z5717 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,Z6539,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z6588,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R Z4470 u96 96),(R Z7288 u118 118),(R u15 Z767 15)⟩,⟨Z1553,Z5126,Z1553,Z1553⟩,⟨(R u49 Z2609 49),Z5795,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3769,Z6761,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1064,Z4726,(R Z7486 u118 118),Z1064⟩,⟨Z1919,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1919,Z1919⟩,⟨(R u127 Z2849 127),Z5995,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,(R Z4058 u86 86),(R Z6880 u122 122),Z471⟩,⟨Z1302,(R Z4872 u112 112),Z7791,Z1302⟩,⟨Z2122,(R Z5382 u86 86),Z2122,Z2122⟩,⟨Z3115,Z6204,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z632 15),(R Z4246 u84 84),Z7148,(R u15 Z632 15)⟩,⟨Z1423,(R Z4998 u112 112),Z1423,Z1423⟩,⟨(R u106 Z2381 106),(R Z5583 u112 112),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3268 63),Z6426,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z6659,(R u1 Z39 1)⟩,⟨Z876,(R Z4534 u96 96),Z7333,Z876⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5162,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),Z5831,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3843,Z6784,(R (R u70 Z294 70) u86 86)⟩,⟨Z1148,(R Z4764 u112 112),Z7634,Z1148⟩,⟨(R u70 Z1959 70),(R Z5306 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u49 Z2926 49),Z6102,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z502,(R Z4108 u112 112),Z7058,Z502⟩,⟨Z1326,(R Z4900 u112 112),Z1326,Z1326⟩,⟨(R Z2212 u44 44),(R Z5410 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z6242,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R Z4294 u86 86),Z7178,Z690⟩,⟨Z1471,(R Z5032 u112 112),Z1471,Z1471⟩,⟨(R u40 Z2468 40),Z5623,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3352,Z6471,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R Z6700 u122 122),(R u1 Z92 1)⟩,⟨Z938,Z4614,(R Z7375 u118 118),Z938⟩,⟨Z1809,(R (R Z5196 u84 84) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z5869 u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,Z6821,(R u79 Z340 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4791 u86 86),(R Z7684 u122 122),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R (R Z5329 u86 86) u96 96),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R Z2989 u42 42),Z6140,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z4158,Z7098,(R u79 Z555 79)⟩,⟨Z1375,(R Z4929 u84 84),Z1375,Z1375⟩,⟨Z2318,Z5478,Z2318,Z2318⟩,⟨(R (R Z3225 u118 118) u122 122),Z6284,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z720,Z4350,Z7224,Z720⟩,⟨Z1500,(R (R Z5062 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R Z5660 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,Z6504,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3737,Z6738,(R u36 Z159 36)⟩,⟨Z978,(R Z4680 u112 112),Z7441,Z978⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5231 u84 84) u112 112),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2776,Z5960,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z414 1),(R Z3986 u86 86),Z6844,(R u1 Z414 1)⟩,⟨Z1286,(R Z4827 u96 96),(R (R Z7732 u118 118) u122 122),Z1286⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5351 u86 86),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u127 Z3061 127),Z6172,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4200 u84 84),Z7122,(R u108 Z601 108)⟩,⟨Z1400,(R Z4951 u86 86),Z1400,Z1400⟩,⟨Z2348,(R Z5555 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z6328,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4408 u112 112),(R Z7246 u118 118),(R u79 Z747 79)⟩,⟨Z1516,(R (R Z5084 u86 86) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z5723 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3503,Z6548,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R Z6596 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z4494,Z7294,(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5134 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z5806,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z6767,(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R Z4735 u86 86),Z7585,(R Z1074 u86 86)⟩,⟨Z1924,(R Z5277 u84 84),Z1924,Z1924⟩,⟨(R u40 Z2862 40),Z6007,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z484 u42 42),Z4070,Z7037,(R Z484 u42 42)⟩,⟨Z1306,Z4877,Z7812,Z1306⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5387 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3124,Z6218,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4260 u86 86),Z7160,(R u79 Z646 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5004 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 Z2392 106),(R Z5587 u96 96),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3273 63),Z6440,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,Z6664,(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,(R Z4542 u96 96),Z7340,Z889⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5169,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,Z5835,Z2678,Z2678⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3849,Z6790,(R (R u70 Z298 70) u86 86)⟩,⟨(R u88 Z1156 88),(R Z4771 u84 84),(R Z7642 u122 122),(R u88 Z1156 88)⟩,⟨(R u40 Z1978 40),(R Z5310 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),Z6110,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z506,(R Z4122 u84 84),Z7070,Z506⟩,⟨(R Z1337 u122 122),Z4908,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2218 108),(R (R Z5414 u86 86) u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3188,Z6250,Z3188,Z3188⟩⟩,⟨⟨(R Z695 u6 6),(R Z4306 u86 86),(R Z7187 u122 122),(R Z695 u6 6)⟩,⟨Z1481,Z5046,Z1481,Z1481⟩,⟨(R u49 Z2510 49),(R Z5639 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3413,Z6482,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R Z6706 u122 122),(R u65 Z116 65)⟩,⟨Z960,Z4620,Z7420,Z960⟩,⟨(R Z1814 u100 100),(R (R Z5202 u84 84) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),Z5887,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R Z6827 u118 118),(R u79 Z346 79)⟩,⟨Z1260,Z4800,Z7694,Z1260⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z5336 u86 86) u112 112),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u63 Z3019 63),Z6155,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,Z4172,Z7107,Z565⟩,⟨Z1383,(R Z4935 u84 84),Z1383,Z1383⟩,⟨Z2329,Z5509,Z2329,Z2329⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6292 u122 122),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z730 15),Z4366,Z7229,(R u15 Z730 15)⟩,⟨Z1504,(R (R Z5069 u84 84) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z5677,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z6522,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z172,Z3745,(R Z6746 u118 118),Z172⟩,⟨Z985,(R Z4696 u112 112),Z7447,Z985⟩,⟨Z1879,(R (R Z5236 u84 84) u96 96),Z1879,Z1879⟩,⟨Z2806,Z5966,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),(R Z4008 u96 96),Z6852,(R u65 Z434 65)⟩,⟨Z1290,(R Z4834 u112 112),Z7738,Z1290⟩,⟨(R u40 Z2054 40),(R (R Z5359 u86 86) u112 112),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3071,Z6184,Z3071,Z3071⟩⟩,⟨⟨Z605,(R (R Z4210 u84 84) u96 96),(R Z7127 u122 122),Z605⟩,⟨Z1404,Z4974,Z1404,Z1404⟩,⟨Z2356,Z5560,Z2356,Z2356⟩,⟨(R u127 Z3255 127),Z6340,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4428 u96 96),(R Z7255 u118 118),(R u79 Z751 79)⟩,⟨Z1520,Z5102,Z1520,Z1520⟩,⟨(R u49 Z2550 49),(R Z5730 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,Z6559,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36522 ok36522)

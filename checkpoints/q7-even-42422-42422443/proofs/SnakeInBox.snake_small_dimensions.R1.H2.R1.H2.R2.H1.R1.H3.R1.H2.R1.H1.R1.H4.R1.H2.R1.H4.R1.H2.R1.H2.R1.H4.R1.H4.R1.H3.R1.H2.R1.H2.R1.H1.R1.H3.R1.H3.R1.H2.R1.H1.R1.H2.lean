import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s24964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346436645261274316816) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 9298167925027583557696) (lf 22542605918217) (lf 22542605918217)) (node (lf 12691900407449987498056) (lf 127553281785876) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 17248821441)) (node (node (lf 1286283) (lf 9298023790048298139676) (lf 1286283) (lf 1286283)) (node (lf 837769598262853778) (lf 9932890132) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852564549) (lf 11409391658) (lf 7852564549) (lf 7852564549)) (lf 3227975)) (node (node (lf 5838921751) (lf 9298167911833444024360) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 1826884) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911023) (lf 972880879511175228) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 270351) (lf 117659958689846) (lf 270351) (lf 270351)) (node (lf 12101532535098123534344) (lf 134155384815690) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16980599003) (lf 12483584058))) (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 123153356161096) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725987057693) (lf 14496235556) (lf 68725987057693) (lf 68725987057693)) (lf 3277077)) (node (node (lf 5301723143) (lf 94569274638376) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 122605479493652) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781959) (lf 12348784696) (lf 16577781959) (lf 16577781959)) (lf 3162451)) (node (node (lf 10805747849) (lf 123156845821996) (lf 10805747849) (lf 10805747849)) (node (lf 1564855) (lf 122607492431922) (lf 1564855) (lf 1564855)) (node (lf 7986896979) (lf 118754504278084) (lf 7986896979) (lf 7986896979)) (lf 107212047974416)) (node (node (lf 1564815) (lf 119859653066816) (lf 1564815) (lf 1564815)) (node (lf 16175079631) (lf 74771354386440) (lf 16175079631) (lf 16175079631)) (lf 139105067245757) (lf 1335416))) (node (node (node (lf 1105927) (lf 1134986279256653840) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810658) (lf 122604673818632) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101272225) (lf 7248314404) (lf 15101272225) (lf 15101272225)) (lf 3162407)) (node (node (lf 149535729000456) (lf 105564391079976) (lf 149535729000456) (lf 149535729000456)) (node (lf 1531963) (lf 118753631862820) (lf 1531963) (lf 1531963)) (node (lf 128108541542568) (lf 753732) (lf 128108541542568) (lf 128108541542568)) (lf 3375457)) (node (node (lf 1269787) (lf 1008900880974020652) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 101162318291000) (lf 614467) (lf 614467)) (lf 1675407238955417700) (lf 981874339434151964)) (node (node (lf 1843361) (lf 138552290541646) (lf 1843361) (lf 1843361)) (node (lf 14698569875) (lf 127552476479496) (lf 14698569875) (lf 14698569875)) (lf 2105595) (lf 927847087293972544))) (node (node (node (lf 79791760605864921497911300) (lf 102265050841116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594819598) (lf 122604673859592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1892547) (lf 127554489745446) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 12013756563) (lf 8265006128515753967656) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1004418176765280294) (lf 1548349) (lf 1548349)) (node (lf 13429788191944845590572) (lf 134154915053656) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408241)) (node (node (lf 51129505521685) (lf 11677532206) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023044231) (lf 945864779774967878) (lf 127008023044231) (lf 127008023044231)) (lf 66528306077785) (lf 11543085091)) (node (node (lf 88859811084653856798556166) (lf 7896071254737473241142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511432038939215151174) (lf 891787500258377736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105473) (lf 1008919577168183374)))) (node (node (node (node (lf 155655) (lf 7895963147455695224848) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 1008919572671742024) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101272279) (lf 828753594659684388) (lf 15101272279) (lf 15101272279)) (lf 3219847)) (node (node (lf 1286289) (lf 1080949679992668188) (lf 1286289) (lf 1286289)) (node (lf 8929061901273685835922) (lf 828743701672427540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16376463589) (lf 828755797172748330) (lf 16376463589) (lf 16376463589)) (lf 3457353)) (node (node (lf 1761431) (lf 95669054717996) (lf 1761431) (lf 1761431)) (node (lf 139100905906333) (lf 14093639762) (lf 139100905906333) (lf 139100905906333)) (node (lf 13577380161132323242088) (lf 1098981670956597308) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359103)) (node (node (lf 1319067) (lf 138550679928886) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 115455969452114) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846250203) (lf 1335368))) (node (node (node (lf 1597587) (lf 119856431841296) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8265123242996786741326) (lf 1400875) (lf 1400875)) (node (lf 778331) (lf 16375513124) (lf 778331) (lf 778331)) (lf 3473693)) (node (node (lf 11745239183) (lf 7600833269868454576168) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 778276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642343) (lf 12617023548) (lf 66528037642343) (lf 66528037642343)) (lf 3342675)) (node (node (lf 14563844233) (lf 7084369473998944649260) (lf 14563844233) (lf 14563844233)) (node (lf 11806492703664705601592) (lf 1099000916571226162) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443662547) (lf 134148204101700) (lf 16443662547) (lf 16443662547)) (lf 1008895936393117712)) (node (node (lf 2214830097) (lf 138551351017536) (lf 2214830097) (lf 2214830097)) (node (lf 1974417) (lf 91268592222216) (lf 1974417) (lf 1974417)) (lf 1153060609606975676) (lf 837769597188259894))) (node (node (node (lf 9597689991) (lf 6715371533333206204444) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 74773166325768) (lf 1417261) (lf 1417261)) (node (lf 942181) (lf 972892974139195428) (lf 942181) (lf 942181)) (lf 3391789)) (node (node (lf 1187977) (lf 119858042454056) (lf 1187977) (lf 1187977)) (node (lf 138001394393267) (lf 7248535588) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315742795) (lf 118760544075846) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 10537361555) (lf 8265069181109560524844) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259681833026) (lf 6375948356) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 138554908754148) (lf 1135014318951071772)) (node (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (node (lf 14564352149) (lf 8560117987306438590472) (lf 14564352149) (lf 14564352149)) (lf 2105535) (lf 1135012670153392192))) (node (node (node (lf 11342520455) (lf 117658213859356) (lf 11342520455) (lf 11342520455)) (node (lf 131403384938639) (lf 945830694914506760) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925283) (lf 846767993974652966) (lf 1925283) (lf 1925283)) (lf 3473729)) (node (node (lf 1220629) (lf 927833887450136616) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 1044926379995160614) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584211047) (lf 15570141288) (lf 7584211047) (lf 7584211047)) (lf 3506545)) (node (node (lf 85837127663781805736280084) (lf 11677925422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 108858027245638) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 113643749955258445950943320) (lf 819749701120606252)) (node (node (lf 127005338443943) (lf 1008906380142968886) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311441649815) (lf 1044909887320719368) (lf 119311441649815) (lf 119311441649815)) (lf 8658067521) (lf 117658683899990)))) (node (node (node (node (lf 1138821) (lf 7084324422609508073488) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1008923970718318664) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 828755793682972708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681)) (node (node (lf 1417373) (lf 8855419025868775440412) (lf 1417373) (lf 1417373)) (node (lf 65424767508519) (lf 891794096455729172) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986798663) (lf 127555295051826) (lf 7986798663) (lf 7986798663)) (lf 3244363)) (node (node (lf 14429642887) (lf 783720901215895596) (lf 14429642887) (lf 14429642887)) (node (lf 1135011022429847708) (lf 14967046232) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1657395039200706664) (lf 8560262131081817030716) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539327)) (node (node (lf 1826977) (lf 117660227125306) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 7248535644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2072701) (lf 14362894422))) (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1135024762164019286) (lf 102816082665643) (lf 102816082665643)) (node (lf 1827035) (lf 1044936275599491108) (lf 1827035) (lf 1827035)) (lf 3473695)) (node (node (lf 13892706439) (lf 8855211866882985787432) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 6375899172) (lf 66524816023607) (lf 66524816023607)) (node (lf 66527500509225) (lf 12617220156) (lf 66527500509225) (lf 66527500509225)) (lf 3277145)) (node (node (lf 14564139169) (lf 7600923344060025405484) (lf 14564139169) (lf 14564139169)) (node (lf 141300197728441) (lf 101161445703736) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846315731) (lf 9003056051943247773766) (lf 16846315731) (lf 16846315731)) (lf 10940022812)) (node (node (lf 6509830161) (lf 15033172040) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668972421186) (lf 93467615510536) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1056891) (lf 963872585778118714))) (node (node (node (lf 11208351879) (lf 8264898035527627112476) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 860280996443275272) (lf 59927477723173) (lf 59927477723173)) (node (lf 106994141370981130044981282) (lf 1099005860212703268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479)) (node (node (lf 5570207763) (lf 138549740404776) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 14966636582) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846250155) (lf 134153707094086) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 12550627475) (lf 963864886311043116) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 118753631862852) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8121147447) (lf 92369916067880)) (node (node (lf 1400995) (lf 138553095848026) (lf 1400995) (lf 1400995)) (node (lf 14497235092) (lf 846751502910849032) (lf 14497235092) (lf 14497235092)) (lf 2056383) (lf 123156241842248))) (node (node (node (lf 756683911430455428) (lf 10469965852) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 1044909887320743944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1876069) (lf 101166478721066) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 1243008891726479364) (lf 1080956277062434856) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723839311917) (lf 1099000915765919782) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449731119) (lf 945853783786160178) (lf 7449731119) (lf 7449731119)) (lf 3309941)) (node (node (lf 103914386186389) (lf 963865983540854830) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 122608834936902) (lf 40136939708425) (lf 40136939708425)) (lf 113643749955258445145505848) (lf 927836092177694764)) (node (node (lf 100617059360903) (lf 1008911876090298432) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798002144061571222) (lf 91269397528596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8657969249) (lf 1135026965952036954)))) (node (node (node (node (lf 1138823) (lf 9297933711458680799248) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 1080983764853276744) (lf 128104447402121) (lf 128104447402121)) (node (lf 137453853434010) (lf 557092) (lf 137453853434010) (lf 137453853434010)) (lf 3457297)) (node (node (lf 1140973575) (lf 9298167905236374257692) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 972858889748545556) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638257863) (lf 108863999754296) (lf 15638257863) (lf 15638257863)) (lf 3408207)) (node (node (lf 14563860629) (lf 11543314476) (lf 14563860629) (lf 14563860629)) (node (lf 516151) (lf 1564780) (lf 516151) (lf 516151)) (node (lf 1990771) (lf 972886377069330500) (lf 1990771) (lf 1990771)) (lf 10939924496)) (node (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 747672307484622856) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68726792364093) (lf 15033720928))) (node (node (node (lf 4630814725) (lf 981863889644355600) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 1135026961187274842) (lf 129205167038635) (lf 129205167038635)) (node (lf 106390194929471084095537184) (lf 103361341259812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3227941)) (node (node (lf 1224996691971784712) (lf 7084333443002902364200) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953526455) (lf 6375948324) (lf 12953526455) (lf 12953526455)) (node (lf 132506789388457) (lf 13288128580) (lf 132506789388457) (lf 132506789388457)) (lf 3178845)) (node (node (lf 972878685320429716) (lf 864785694508711980) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1153027620231151776) (lf 972878680957845560) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 68727597867123) (lf 864780749122306076)) (node (node (lf 12953329821) (lf 117661569302606) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222074355730) (lf 9127362568) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 974959) (lf 102265521111098))) (node (node (node (lf 13356032135) (lf 8264916049926136627228) (lf 13356032135) (lf 13356032135)) (node (lf 12617883818) (lf 1004400582565707784) (lf 12617883818) (lf 12617883818)) (node (lf 1876163) (lf 103365233573926) (lf 1876163) (lf 1876163)) (lf 3424567)) (node (node (lf 12013707411) (lf 8855256902879259574312) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 122606687125542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68727060930605) (lf 14093746258) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 14698373275) (lf 1080958476622889004) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 7248535620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577781975) (lf 1080971124227833896)) (node (node (lf 10773348921001831055364) (lf 16107110512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1761367) (lf 972852292208853000) (lf 1761367) (lf 1761367)) (lf 1958111) (lf 10939727944))) (node (node (node (lf 1400971) (lf 864776895194464284) (lf 1400971) (lf 1400971)) (node (lf 11289920815357025861650) (lf 81370236092436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047258149) (lf 115460130095146) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 10537312403) (lf 8265105207707556298792) (lf 10537312403) (lf 10537312403)) (node (lf 106115557187741) (lf 12819300408) (lf 106115557187741) (lf 106115557187741)) (node (lf 16175194287) (lf 1044936275599589432) (lf 16175194287) (lf 16175194287)) (lf 3449251)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (node (lf 57730333745221) (lf 118753631862858) (lf 57730333745221) (lf 57730333745221)) (lf 8389615675) (lf 11678277678)) (node (node (lf 8486322021408760414342) (lf 963875881427320896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53332287348809) (lf 9932668948) (lf 53332287348809) (lf 53332287348809)) (lf 17249050849) (lf 1135030262339436640))))) (node (node (node (node (node (lf 90117) (lf 92368640737296) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 1080969471739166784) (lf 57727112241189) (lf 57727112241189)) (node (lf 1549291054346977352) (lf 9932996628) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1157563658807279808)) (node (node (lf 1417355) (lf 963856087936204828) (lf 1417355) (lf 1417355)) (node (lf 1089973376620322978) (lf 14966489108) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852564517) (lf 134151828045866) (lf 7852564517) (lf 7852564517)) (lf 3260743)) (node (node (lf 1237139) (lf 1080956277599633448) (lf 1237139) (lf 1237139)) (node (lf 106115557073053) (lf 13289119814) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040714415) (lf 103360267583548) (lf 16040714415) (lf 16040714415)) (lf 3219847)) (node (node (lf 221199) (lf 123157516910646) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 1004421478253002834) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980598971) (lf 13087752250))) (node (node (node (lf 1335435) (lf 105562780467216) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 1135030259721961544) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1567320846489067610) (lf 753700) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3293461)) (node (node (lf 5301985295) (lf 6715389554328785485864) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1099000914557960212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781927) (lf 127555697705016) (lf 16577781927) (lf 16577781927)) (lf 3195219)) (node (node (lf 12416458901) (lf 131952938975276) (lf 12416458901) (lf 12416458901)) (node (lf 1564847) (lf 1004411580500721714) (lf 1564847) (lf 1564847)) (node (lf 7718199347) (lf 127550328897604) (lf 7718199347) (lf 7718199347)) (lf 927831143100301328)) (node (node (lf 1826959) (lf 123158187999296) (lf 1826959) (lf 1826959)) (node (lf 16174932113) (lf 891787497707962376) (lf 16174932113) (lf 16174932113)) (lf 141304224719037) (lf 1597560))) (node (node (node (lf 2617319431) (lf 1134986279257047056) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 666607518017028104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153045214564909216) (lf 134148203773988) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309863)) (node (node (lf 9731956873) (lf 11274879016) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550600218) (lf 122610042732580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131957033582760) (lf 15570108484) (lf 131957033582760) (lf 131957033582760)) (lf 3408225)) (node (node (lf 3959660571) (lf 1080958476085690412) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 103361341546556) (lf 680003) (lf 680003)) (lf 1675407239156768868) (lf 981891931620196380)) (node (node (lf 12953329809) (lf 123159664394326) (lf 12953329809) (lf 12953329809)) (node (lf 16309182611) (lf 9127690248) (lf 16309182611) (lf 16309182611)) (lf 2105591) (lf 927848738507571264))) (node (node (node (lf 9740205152082650513412) (lf 105563585773596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 891817738707189768) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892515) (lf 11140956198) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 14161240211) (lf 8855301938875533361192) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 972868785353195558) (lf 35738222026797) (lf 35738222026797)) (node (lf 13429788193594314358828) (lf 15570108508) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3441009)) (node (node (lf 51131384569877) (lf 113261375242286) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 972886383981690950) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 66528306077753) (lf 11544059948)) (node (node (lf 88859811120682653817520134) (lf 8265006136212335362102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215052822) (lf 9002902895471056437256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658067577) (lf 1135020366734786638)))) (node (node (node (node (lf 155659) (lf 8264898028930557345808) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 113257751363656) (lf 31338833158153) (lf 31338833158153)) (node (lf 1843417) (lf 846767993437601828) (lf 1843417) (lf 1843417)) (lf 3285391)) (node (node (lf 1417361) (lf 85769960620060) (lf 1417361) (lf 1417361)) (node (lf 1499191) (lf 1004403881905946644) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 101167015591986) (lf 1892455) (lf 1892455)) (lf 3490121)) (node (node (lf 12282159251) (lf 7084333445201925619756) (lf 12282159251) (lf 12282159251)) (node (lf 864795044787617948) (lf 14966997074) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1657386792662171752) (lf 7969885255928744820796) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3383707)) (node (node (lf 1319063) (lf 105565599039546) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1044953867785855064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16846250171) (lf 1597512))) (node (node (node (lf 7158066364012550996100) (lf 123154966773776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 1135020364117508174) (lf 32438747504683) (lf 32438747504683)) (node (lf 778327) (lf 972875381952888868) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 11745222795) (lf 7895981175048344272936) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1826852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642313) (lf 108864268189756) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 14564139157) (lf 819749695013699628) (lf 14564139157) (lf 14564139157)) (node (lf 96718788228421268288241696) (lf 101161445654584) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443662515) (lf 8560262136579375169606) (lf 16443662515) (lf 16443662515)) (lf 1134996725959720976)) (node (node (lf 4362346525) (lf 13825065032) (lf 4362346525) (lf 4362346525)) (node (lf 131956429406352) (lf 6789149491433807593480) (lf 131956429406352) (lf 131956429406352)) (lf 140754468946108) (lf 864793393975787578))) (node (node (node (lf 10134560903) (lf 7084306414808068325404) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 122604673597448) (lf 33538124898341) (lf 33538124898341)) (node (lf 876647) (lf 1044953867785797668) (lf 876647) (lf 876647)) (lf 3359023)) (node (node (lf 1319057) (lf 123156577386536) (lf 1319057) (lf 1319057)) (node (lf 103916399583387) (lf 14966161444) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315742763) (lf 13288308806) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 10537361547) (lf 927836089292013612) (lf 10537361547) (lf 10537361547)) (node (lf 1459205866317692932) (lf 14965882948) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2023543) (lf 774711505823563816)) (node (node (lf 352291) (lf 123159932829786) (lf 352291) (lf 352291)) (node (lf 16443400341) (lf 846751501300236296) (lf 16443400341) (lf 16443400341)) (lf 2056439) (lf 113262784528456))) (node (node (node (lf 9731907717) (lf 119857237147676) (lf 9731907717) (lf 9731907717)) (node (lf 855780147877691534) (lf 1004418174752014344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990851) (lf 8560136018197622521894) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 1243008891726479364) (lf 963862685005971496) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723570860077) (lf 1044957720237375526) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584211023) (lf 134155988795496) (lf 7584211023) (lf 7584211023)) (lf 3539313)) (node (node (lf 10478164998020239958042) (lf 138550143057966) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486466157489704943750) (lf 1044943978019749958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 113643749955258445950943288) (lf 864785697394393132)) (node (node (lf 100616656707719) (lf 927847081589669952) (lf 100616656707719) (lf 100616656707719)) (node (lf 135804116164807) (lf 9003056017858387312648) (lf 135804116164807) (lf 135804116164807)) (lf 8658034801) (lf 117660831383638)))) (node (node (node (node (lf 1204357) (lf 774698305577123856) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378440712) (lf 117655797940296) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 137453853434066) (lf 11945787428) (lf 137453853434066) (lf 137453853434066)) (lf 3293449)) (node (node (lf 774704907479498884) (lf 981870488727535644) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 65424767508503) (lf 1004411578487455764) (lf 65424767508503) (lf 65424767508503)) (node (lf 6912794663) (lf 11946262578) (lf 6912794663) (lf 6912794663)) (lf 3293515)) (node (node (lf 14429905047) (lf 100067101294636) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898615964) (lf 1826908) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16175194345) (lf 1044938474623041596) (lf 16175194345) (lf 16175194345)) (lf 1597475)) (node (node (lf 1269911) (lf 123157785346106) (lf 1269911) (lf 1269911)) (node (lf 16040714439) (lf 127550597431391) (lf 16040714439) (lf 16040714439)) (lf 68727329366109) (lf 14631067738))) (node (node (node (lf 4630585349) (lf 864770298124697616) (lf 4630585349) (lf 4630585349)) (node (lf 96218878664843) (lf 8855446081551400173658) (lf 96218878664843) (lf 96218878664843)) (node (lf 1827031) (lf 101162317971492) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 13892968591) (lf 774711502937882664) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136297) (lf 14965833764) (lf 66524279136297) (lf 66524279136297)) (node (lf 108807456308923179341512744) (lf 127555966140476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359067)) (node (node (lf 14564139145) (lf 7896071249239915102252) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305118368) (lf 122607895134264) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846315699) (lf 13087506460)) (node (node (lf 6510092321) (lf 16107044936) (lf 6510092321) (lf 6510092321)) (node (lf 12470404365078690807826) (lf 97865662087176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1056887) (lf 981886984287633466))) (node (node (node (lf 13355835527) (lf 756690507358601244) (lf 13355835527) (lf 13355835527)) (node (lf 1351112876580225060) (lf 12818907144) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1892581) (lf 93469628776486) (lf 1892581) (lf 1892581)) (lf 3522863)) (node (node (lf 5570453523) (lf 819747495990444072) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 1004400584578973734) (lf 138001260109979) (lf 138001260109979)) (node (lf 137454927306922) (lf 14093533258) (lf 137454927306922) (lf 137454927306922)) (lf 3342691)) (node (node (lf 14698111123) (lf 8855446056262632734764) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 122610042732612) (lf 1630279) (lf 1630279)) (lf 7986667575) (lf 107213658587176)) (node (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (node (lf 134154915823764) (lf 8560136001704948105224) (lf 134154915823764) (lf 134154915823764)) (lf 2023663) (lf 123158389325896))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 105012488142856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315726437) (lf 103365502009386) (lf 7315726437) (lf 7315726437)) (lf 3195205)) (node (node (lf 151734483853316) (lf 92367030386728) (lf 151734483853316) (lf 151734483853316)) (node (lf 68723839311901) (lf 12819185706) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175194347) (lf 846777889579302968) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 12684861595) (lf 1008901980485648430) (lf 12684861595) (lf 12684861595)) (node (lf 57730333745223) (lf 1098987173548294214) (lf 57730333745223) (lf 57730333745223)) (lf 113643749955257345633878072) (lf 963864889196724268)) (node (node (lf 6715398561535624495238) (lf 1080969471201968192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9076798002144061472918) (lf 93468420816916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8657969217) (lf 1080987066810892384)))) (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 119854821228616) (lf 128105521160329) (lf 128105521160329)) (node (lf 68725987057755) (lf 13288128548) (lf 68725987057755) (lf 68725987057755)) (lf 3490065)) (node (node (lf 3154255887) (lf 9298239962830412316700) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 81370236551188) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638257831) (lf 12348637240) (lf 15638257831) (lf 15638257831)) (lf 3440975)) (node (node (lf 12416376969) (lf 113261241024556) (lf 12416376969) (lf 12416376969)) (node (lf 516143) (lf 16375513183) (lf 516143) (lf 516143)) (node (lf 7986913395) (lf 108858899480644) (lf 7986913395) (lf 7986913395)) (lf 13087408144)) (node (node (lf 1237135) (lf 12885491776) (lf 1237135) (lf 1237135)) (node (lf 1843407) (lf 9127100424) (lf 1843407) (lf 1843407)) (lf 114852675792889672658419804) (lf 15033983072))) (node (node (node (lf 1122437) (lf 1008885487811231760) (lf 1122437) (lf 1122437)) (node (lf 102816082649227) (lf 9298240000213807661152) (lf 102816082649227) (lf 102816082649227)) (node (lf 12987084341976450695200) (lf 108856349327396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260709)) (node (node (lf 149534722342920) (lf 8264925063722461151272) (lf 149534722342920) (lf 149534722342920)) (node (lf 12416639145) (lf 14965882916) (lf 12416639145) (lf 12416639145)) (node (lf 131957033582820) (lf 606276) (lf 131957033582820) (lf 131957033582820)) (lf 3244381)) (node (node (lf 972878684649324680) (lf 9298023798844391161900) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1153027620231119008) (lf 1004421476508172344) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 68727597867109) (lf 89620667236380)) (node (node (lf 15100813469) (lf 123159127523406) (lf 15100813469) (lf 15100813469)) (node (lf 14698602707) (lf 108860778528776) (lf 14698602707) (lf 14698602707)) (lf 909407) (lf 1135009371618508858))) (node (node (node (lf 7305658333200028598407) (lf 774704905868115996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 828737104602660872) (lf 1433647) (lf 1433647)) (node (lf 1876131) (lf 11140628518) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 14161191059) (lf 7084387486198430908456) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1004411579695415334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13429788193594314408036) (lf 14496268376) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342701)) (node (node (lf 8043618171440365453450) (lf 1135001672419835948) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 14966161476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781943) (lf 107213658980392)) (node (node (lf 10773348923200854310916) (lf 138554572243056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48934106587207) (lf 74774039003144) (lf 48934106587207) (lf 48934106587207)) (lf 1958079) (lf 13087211592))) (node (node (node (lf 11476787339) (lf 8043645193033766928412) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 122605478903828) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852630117) (lf 118758665027626) (lf 7852630117) (lf 7852630117)) (lf 3342661)) (node (node (lf 10537312389) (lf 963862687287787560) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472891) (lf 14966784056) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943823) (lf 8560181064089500958776) (lf 16040943823) (lf 16040943823)) (lf 3473785)) (node (node (lf 12684861589) (lf 105565330604086) (lf 12684861589) (lf 12684861589)) (node (lf 48933166948361) (lf 122610042732618) (lf 48933166948361) (lf 48933166948361)) (lf 8255135803) (lf 13087653934)) (node (node (lf 8486322024707295297670) (lf 9298140903429819285568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769431) (lf 108861583835156) (lf 66526963769431) (lf 66526963769431)) (lf 17249050817) (lf 1135030264486920288))))) (node (node (node (node (node (lf 155653) (lf 7084306408210998558736) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 1135012667536113728) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101272279) (lf 134150351650836) (lf 15101272279) (lf 15101272279)) (lf 3162371)) (node (node (lf 1187973) (lf 981870486714122268) (lf 1187973) (lf 1187973)) (node (lf 1089971177395601554) (lf 801722103908155412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6778560549) (lf 6936804527508742930474) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 1237127) (lf 9298239969427482083368) (lf 1237127) (lf 1237127)) (node (lf 139101174472877) (lf 13288333382) (lf 139101174472877) (lf 139101174472877)) (node (lf 8855513644349823500462) (lf 1044938474622844988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 188431) (lf 131953610063926) (lf 188431) (lf 188431)) (node (lf 12175256455500754599946) (lf 122609640112210) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846315739) (lf 12886237248))) (node (node (node (lf 1597579) (lf 9664266256) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468488) (lf 131949449314376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1826911) (lf 15570108452) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 9731956875) (lf 7084324435803647606824) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 122606686879780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15503777959) (lf 12348915768) (lf 15503777959) (lf 15503777959)) (lf 3227987)) (node (node (lf 14563942549) (lf 11543707692) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 1004418177570586674) (lf 1581121) (lf 1581121)) (node (lf 16577896691) (lf 127550597431364) (lf 16577896691) (lf 16577896691)) (lf 963859940119330832)) (node (node (lf 8191210140627507527822) (lf 131954281152576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1974497) (lf 972852292208590856) (lf 1974497) (lf 1974497)) (lf 140754468946164) (lf 16912769148))) (node (node (node (lf 4764803079) (lf 6346436651858344083484) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 1004384089891045384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 843877) (lf 972886377069330468) (lf 843877) (lf 843877)) (lf 3424553)) (node (node (lf 1187983) (lf 113260972589096) (lf 1187983) (lf 1187983)) (node (lf 103916399648939) (lf 6376095780) (lf 103916399648939) (lf 103916399648939)) (node (lf 131957033566376) (lf 884804) (lf 131957033566376) (lf 131957033566376)) (lf 3440993)) (node (node (lf 6107144219) (lf 94566053642284) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 108858027065412) (lf 1630403) (lf 1630403)) (lf 16980549875) (lf 1008895937198424092)) (node (node (lf 15101075617) (lf 131955757547606) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056095482002) (lf 134149546344456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105583) (lf 981890282822516800))) (node (node (node (lf 9731907719) (lf 10469572636) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 1004411577682149384) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990891) (lf 134151559610406) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 14161436819) (lf 864783495485456424) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 1004421475300212774) (lf 35738222026781) (lf 35738222026781)) (node (lf 1957999) (lf 884828) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 10478020867438799962132) (lf 123156980039726) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 963883583311200390) (lf 972886377539240006) (lf 963883583311200390) (lf 963883583311200390)) (lf 66528305946681) (lf 11543273516)) (node (node (lf 100617059377319) (lf 927841584031531062) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311441748167) (lf 8560262102494514708488) (lf 119311441748167) (lf 119311441748167)) (lf 8658067569) (lf 1008923975214694486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756683910288834576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1135020364117164104) (lf 57728185999397) (lf 57728185999397)) (node (lf 51133398278219) (lf 1044926379994693668) (lf 51133398278219) (lf 51133398278219)) (lf 3318163)) (node (node (lf 1286277) (lf 1134992876326420508) (lf 1286277) (lf 1286277)) (node (lf 31339772796967) (lf 81370236354580) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274567) (lf 11945934898) (lf 7047274567) (lf 7047274567)) (lf 3162443)) (node (node (lf 14429642899) (lf 783720897994670124) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730668) (lf 14497079384) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1657395039200723052) (lf 8560181066288524214332) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473791)) (node (node (lf 1319055) (lf 12482838586) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 118754504335448) (lf 1695823) (lf 1695823)) (lf 16846119099) (lf 13825761358))) (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 981902374564741206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 846777889042399268) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 13892706443) (lf 8043555127638289121320) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 122607492284452) (lf 1515577) (lf 1515577)) (node (lf 66528037642281) (lf 12617072700) (lf 66528037642281) (lf 66528037642281)) (lf 3178841)) (node (node (lf 12416458889) (lf 8264961094718503436332) (lf 12416458889) (lf 12416458889)) (node (lf 11806492703664705601568) (lf 122607895085112) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577880275) (lf 972886378411655238) (lf 16577880275) (lf 16577880275)) (lf 756694358065217564)) (node (node (lf 6509830173) (lf 14362001480) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 6936723444023752441864) (lf 1728595) (lf 1728595)) (lf 139105000128700) (lf 102265520717882))) (node (node (node (lf 11208302727) (lf 756690504137375772) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 747672311309844488) (lf 59926403964965) (lf 59926403964965)) (node (lf 942183) (lf 118754504278052) (lf 942183) (lf 942183)) (lf 3408175)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 134155384815652) (lf 138001394393259) (lf 138001394393259)) (node (lf 7181262891) (lf 127556637229126) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 12550643867) (lf 9298086849239174463532) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 115455096930372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147507) (lf 878296496611885096)) (node (node (lf 417827) (lf 131956025983066) (lf 417827) (lf 417827)) (node (lf 16443449493) (lf 7305757404690416893960) (lf 16443449493) (lf 16443449493)) (lf 2056431) (lf 117658683621448))) (node (node (node (lf 11342520453) (lf 123155772080156) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 972852292678778888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990819) (lf 846767996659007526) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 151734483853330) (lf 981877083783888936) (lf 151734483853330) (lf 151734483853330)) (node (lf 68723570860061) (lf 91266713640998) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584210991) (lf 16375513196) (lf 7584210991) (lf 7584210991)) (lf 3178869)) (node (node (lf 10478164998020239958036) (lf 864786790799114286) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 48933166964805) (lf 1044943972181205062) (lf 48933166964805) (lf 48933166964805)) (lf 113643749955258445950812216) (lf 94568939323436)) (node (node (lf 127005875314855) (lf 963875879145504832) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076798002144061571270) (lf 9932406804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658034785) (lf 1008926174237950042)))) (node (node (node (node (lf 1335429) (lf 8264916043329066860560) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 1135024762163740744) (lf 101716168335497) (lf 101716168335497)) (node (lf 122060489244826) (lf 12348489764) (lf 122060489244826) (lf 122060489244826)) (lf 3326217)) (node (node (lf 1171471) (lf 8855446047466539712540) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 81370236403732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040927463) (lf 103366441533496) (lf 16040927463) (lf 16040927463)) (lf 3342667)) (node (node (lf 10134659209) (lf 102266124582956) (lf 10134659209) (lf 10134659209)) (node (lf 532543) (lf 15570821224) (lf 532543) (lf 532543)) (node (lf 17248952553) (lf 1044938474891575356) (lf 17248952553) (lf 17248952553)) (lf 734172510832263184)) (node (node (lf 1269903) (lf 131953878499386) (lf 1269903) (lf 1269903)) (node (lf 13893165199) (lf 134155384815724) (lf 13893165199) (lf 13893165199)) (lf 68727329366077) (lf 14631329882))) (node (node (node (lf 2483200005) (lf 927820693310603280) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 1008926171352268890) (lf 129204361732267) (lf 129204361732267)) (node (lf 1827023) (lf 103360267517988) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 7600842263877932630150) (lf 9297933724652820332584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023593) (lf 108858027065380) (lf 66524816023593) (lf 66524816023593)) (node (lf 108807751456828358694338600) (lf 12617351228) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835)) (node (node (lf 828750302433935496) (lf 8265006130714777223212) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027620231151800) (lf 945857083193573432) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16309182643) (lf 819744752848519196)) (node (node (lf 1319069) (lf 983112) (lf 1319069) (lf 1319069)) (node (lf 12470512451469747699730) (lf 101164197019656) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1056879) (lf 981891933633462330))) (node (node (node (lf 11208417415) (lf 94568469331996) (lf 11208417415) (lf 11208417415)) (node (lf 1351139265865949226) (lf 9127583752) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1925349) (lf 97867675353126) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 10134659219) (lf 7896026211044618059816) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 1004403883113906214) (lf 138001260044443) (lf 138001260044443)) (node (lf 68727060930667) (lf 753738) (lf 68727060930667) (lf 68727060930667)) (lf 3211625)) (node (node (lf 12550627467) (lf 1008900882584829996) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 6376095812) (lf 47834058006599) (lf 47834058006599)) (lf 16577880279) (lf 981891932425502760)) (node (node (lf 10773348923201055662114) (lf 15033368672) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 16376283284) (lf 846751503984590856) (lf 16376283284) (lf 16376283284)) (lf 2023647) (lf 131952334995528))) (node (node (node (lf 1171595) (lf 7084369465202851627036) (lf 1171595) (lf 1171595)) (node (lf 11289668611578869858322) (lf 74774039224328) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7852597349) (lf 11409063978) (lf 7852597349) (lf 7852597349)) (lf 3227973)) (node (node (lf 10537312403) (lf 1134999473396187176) (lf 10537312403) (lf 10537312403)) (node (lf 68723570745373) (lf 93465736896554) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194343) (lf 846777892263657528) (lf 16175194343) (lf 16175194343)) (lf 3375481)) (node (node (lf 10805813397) (lf 95665565270062) (lf 10805813397) (lf 10805813397)) (node (lf 48933166964745) (lf 1099000917913403462) (lf 48933166964745) (lf 48933166964745)) (lf 2056315) (lf 1008900885470511148)) (node (node (lf 8486322024707362447522) (lf 105561169920064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9076798001593970114710) (lf 101165002326036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657838145) (lf 123156242038880)))) (node (node (node (node (lf 1335431) (lf 783705504831881232) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 1135026961187029064) (lf 101166412513416) (lf 101166412513416)) (node (lf 53332555816989) (lf 606244) (lf 53332555816989) (lf 53332555816989)) (lf 3522833)) (node (node (lf 5301739535) (lf 1134992876326813724) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 1044916484390510612) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911047) (lf 115461069619256) (lf 16040911047) (lf 16040911047)) (lf 3457359)) (node (node (lf 14563860617) (lf 117659287601196) (lf 14563860617) (lf 14563860617)) (node (lf 1581247) (lf 16376389748) (lf 1581247) (lf 1581247)) (node (lf 7852679251) (lf 1098987168514752580) (lf 7852679251) (lf 7852679251)) (lf 837759150552727568)) (node (node (lf 1564823) (lf 113262583201856) (lf 1564823) (lf 1564823)) (node (lf 1974479) (lf 828737101985251336) (lf 1974479) (lf 1974479)) (lf 114852675792889672658288700) (lf 16107462768))) (node (node (node (lf 10000343173) (lf 1080943082922901520) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 1135030259722158176) (lf 129205167055019) (lf 129205167055019)) (node (lf 12987084341976450662432) (lf 118753161936932) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3309861)) (node (node (lf 149535729000462) (lf 100066832859176) (lf 149535729000462) (lf 149535729000462)) (node (lf 12953526441) (lf 115455096930340) (lf 12953526441) (lf 12953526441)) (node (lf 1080992019110461608) (lf 14093533252) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277149)) (node (node (lf 972878685320429704) (lf 963864884029227052) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 565315) (lf 122607895281720) (lf 565315) (lf 565315)) (lf 1675407239156768882) (lf 927831143905607708)) (node (node (lf 1319057) (lf 131955220676686) (lf 1319057) (lf 1319057)) (node (lf 16309215443) (lf 118756383326216) (lf 16309215443) (lf 16309215443)) (lf 909375) (lf 1135014320964337722))) (node (node (node (lf 1122313) (lf 95667980976156) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 860290892048072712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1925351) (lf 118758396592166) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 12013723795) (lf 864783492264230952) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 91265841053734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13429734148749317144620) (lf 127557845188696) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3285391)) (node (node (lf 1286173) (lf 102266258800686) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 134155384815684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577650871) (lf 1134999476013858856)) (node (node (lf 1368103) (lf 16912449656) (lf 1368103) (lf 1368103)) (node (lf 65426915254343) (lf 1098953083654275080) (lf 65426915254343) (lf 65426915254343)) (lf 1827007) (lf 138549404860488))) (node (node (node (lf 11476885643) (lf 8265006121918684200988) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 747678908379611156) (lf 133603213631667) (lf 133603213631667)) (node (lf 7315693637) (lf 11409260586) (lf 7315693637) (lf 7315693637)) (lf 3162439)) (node (node (lf 1286293) (lf 8855446054063609479208) (lf 1286293) (lf 1286293)) (node (lf 103916399599773) (lf 1564740) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943791) (lf 8560262128882793775160) (lf 16040943791) (lf 16040943791)) (lf 3506553)) (node (node (lf 846764701413228692) (lf 12214403126) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729259970569) (lf 6376095818) (lf 57729259970569) (lf 57729259970569)) (lf 16980599027) (lf 878304193596047406)) (node (node (lf 1384489) (lf 8855446067257749012544) (lf 1384489) (lf 1384489)) (node (lf 66526426882121) (lf 9932718100) (lf 66526426882121) (lf 66526426882121)) (lf 17248952545) (lf 85771570872336))))) (node (node (node (node (node (lf 90119) (lf 756683907067609104) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 963883575726948424) (lf 57728185999399) (lf 57728185999399)) (node (lf 1777879) (lf 11140382756) (lf 1777879) (lf 1777879)) (lf 3187075)) (node (node (lf 11611119761) (lf 1008892084880998428) (lf 11611119761) (lf 11611119761)) (node (lf 1089973376418857106) (lf 1004400583371014164) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443580645) (lf 7305739408983605051434) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 1499287) (lf 1134999473396580392) (lf 1499287) (lf 1499287)) (node (lf 139101174472861) (lf 14966898758) (lf 139101174472861) (lf 139101174472861)) (node (lf 1974385) (lf 103361341325372) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 12214796342) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 1044950569250971730) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846315707) (lf 13087801408))) (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (node (lf 127555698237576) (lf 138546787582024) (lf 127555698237576) (lf 127555698237576)) (node (lf 794719) (lf 884772) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 9731956871) (lf 774711499716657192) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 1564708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1908841) (lf 134152767569976) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 12416360585) (lf 138550008840236) (lf 12416360585) (lf 12416360585)) (node (lf 11806208975238779568160) (lf 1004421476105519154) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846332147) (lf 1099005860212703300) (lf 16846332147) (lf 16846332147)) (lf 981874338628845584)) (node (node (lf 1318945) (lf 12885884992) (lf 1318945) (lf 1318945)) (node (lf 1843345) (lf 1044909887320260616) (lf 1843345) (lf 1843345)) (lf 1153060609606975676) (lf 16913031292))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 105012487553032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 876645) (lf 118753161986084) (lf 876645) (lf 876645)) (lf 3326251)) (node (node (lf 10805715081) (lf 117659019165736) (lf 10805715081) (lf 10805715081)) (node (lf 103916399648923) (lf 127550328922148) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925227) (lf 16375513156) (lf 1925227) (lf 1925227)) (lf 3473761)) (node (node (lf 6107389979) (lf 1135001672419442732) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 122608834625604) (lf 1728707) (lf 1728707)) (lf 16980549861) (lf 1008913529384468508)) (node (node (lf 303139) (lf 14362280022) (lf 303139) (lf 303139)) (node (lf 16443449555) (lf 7969822176946659196936) (lf 16443449555) (lf 16443449555)) (lf 2105567) (lf 1008911880586788928))) (node (node (node (lf 92918464454791) (lf 113260167282716) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971407) (lf 74773166637064) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925315) (lf 8560118003799113007142) (lf 1925315) (lf 1925315)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 9298023796645367906344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 122606687322150) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211051) (lf 16375513180) (lf 7584211051) (lf 7584211051)) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 131953073193006) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035941177349128326) (lf 1004421477447696454) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66527500640313) (lf 13087637548)) (node (node (lf 96218610196615) (lf 100063611781174) (lf 96218610196615) (lf 96218610196615)) (node (lf 135804250415315) (lf 972852293551194120) (lf 135804250415315) (lf 135804250415315)) (lf 8658067553) (lf 1008923977362178134)))) (node (node (node (node (lf 1106053) (lf 94567664025616) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 981902372551442504) (lf 57727112224777) (lf 57727112224777)) (node (lf 104576584825608357357961242) (lf 11408850980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211529)) (node (node (lf 1417349) (lf 963856090218020892) (lf 1417349) (lf 1417349)) (node (lf 31339772698647) (lf 122605479165972) (lf 31339772698647) (lf 31339772698647)) (node (lf 7047274535) (lf 118759201898546) (lf 7047274535) (lf 7047274535)) (lf 3195211)) (node (node (lf 12282159239) (lf 8264925065921484406828) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898730652) (lf 14496292952) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1657395039200723048) (lf 103360267632700) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506559)) (node (node (lf 1564833) (lf 113262180548666) (lf 1564833) (lf 1564833)) (node (lf 12322848423038629232654) (lf 122610042896472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9298289549712696230074) (lf 13826023502))) (node (node (node (lf 1409359877) (lf 9664659472) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 9298167937122211463254) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843423) (lf 972878680487821348) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 11745222791) (lf 8264916056523206393896) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 101161445556260) (lf 35737953558569) (lf 35737953558569)) (node (lf 62129453998121) (lf 118759872987196) (lf 62129453998121) (lf 62129453998121)) (lf 3211609)) (node (node (lf 14563942537) (lf 864785691287486508) (lf 14563942537) (lf 14563942537)) (node (lf 11806492703664705568800) (lf 1004411580903374904) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577880243) (lf 1044943972181180486) (lf 16577880243) (lf 16577880243)) (lf 774708756574732316)) (node (node (lf 4362346513) (lf 14630469704) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 8560036922513145774088) (lf 63228026216531) (lf 63228026216531)) (lf 140754468896956) (lf 927843788759089210))) (node (node (node (lf 13355786375) (lf 8043537106642709839900) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 1004393985495842824) (lf 59927477723179) (lf 59927477723179)) (node (lf 942187) (lf 127550597431332) (lf 942187) (lf 942187)) (lf 3457327)) (node (node (lf 3422724115) (lf 11275272232) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393243) (lf 12819152934) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040943787) (lf 13288439878) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 14698127515) (lf 8265105209906579554348) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 122609640030276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147479) (lf 13087604776)) (node (node (lf 1368227) (lf 14630715482) (lf 1368227) (lf 1368227)) (node (lf 16376332498) (lf 7969840191345168711688) (lf 16376332498) (lf 16376332498)) (lf 2056415) (lf 117660831105096))) (node (node (node (lf 11342585993) (lf 131951865233436) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664260750) (lf 1004421473286946824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929278100447367282850) (lf 97867943788586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 151734014066692) (lf 1008898681950765096) (lf 151734014066692) (lf 151734014066692)) (node (lf 35738221912093) (lf 122606687453222) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927759) (lf 846774591044419634) (lf 7449927759) (lf 7449927759)) (lf 3277173)) (node (node (lf 10537361557) (lf 927837185985019950) (lf 10537361557) (lf 10537361557)) (node (lf 57729259987013) (lf 108858899685446) (lf 57729259987013) (lf 57729259987013)) (lf 113643491687329514818043960) (lf 107213927022636)) (node (node (lf 127004935774343) (lf 981890277923422272) (lf 127004935774343) (lf 127004935774343)) (node (lf 8191327264458147414166) (lf 801722100888141844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658034753) (lf 1008926176385433690)))) (node (node (node (node (lf 1597573) (lf 774698308798349328) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 1008926169741606984) (lf 128105521160359) (lf 128105521160359)) (node (lf 1126021967331868826) (lf 12616957988) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3375377)) (node (node (lf 1140973579) (lf 1008892086491807772) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957927) (lf 945837291984273428) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577798375) (lf 12348588088) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 12416376981) (lf 105564659515436) (lf 12416376981) (lf 12416376981)) (node (lf 516155) (lf 15571083368) (lf 516155) (lf 516155)) (node (lf 140753663541480) (lf 9003056046445689634876) (lf 140753663541480) (lf 140753663541480)) (lf 774708755769425936)) (node (node (lf 1564827) (lf 12483231802) (lf 1564827) (lf 1564827)) (node (lf 16040714383) (lf 81372987424776) (lf 16040714383) (lf 16040714383)) (lf 68727329235005) (lf 15033172003))) (node (node (node (lf 4630683653) (lf 963849490866438160) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 9298239996915272777818) (lf 102815948431499) (lf 102815948431499)) (node (lf 1843297) (lf 1044938474622779428) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 1187857) (lf 95668786282536) (lf 1187857) (lf 1187857)) (node (lf 106115288719529) (lf 122608834625572) (lf 106115288719529) (lf 106115288719529)) (node (lf 132506789404841) (lf 134153036005436) (lf 132506789404841) (lf 132506789404841)) (lf 3490139)) (node (node (lf 972865490509791368) (lf 8855301941074556616748) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9445602264933595545760) (lf 1004418177973239864) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2007157) (lf 837759151358033948)) (node (node (lf 10805813393) (lf 16912449608) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668770955282) (lf 103363220307976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1007727) (lf 1008908582051905594))) (node (node (node (lf 13355901063) (lf 774704902646890524) (lf 13355901063) (lf 13355901063)) (node (lf 12684992683) (lf 14966390792) (lf 12684992683) (lf 12684992683)) (node (lf 1990885) (lf 101166210285606) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 10403094675) (lf 8264961092519480180776) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 91265841004582) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68727060930661) (lf 884810) (lf 68727060930661) (lf 68727060930661)) (lf 3309929)) (node (node (lf 14698111115) (lf 9298167914032467279916) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 127550328922180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16577880247) (lf 1008898686447255592)) (node (node (lf 88255274378863047984037892) (lf 138553498501216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16376332436) (lf 9002857859474782650376) (lf 16376332436) (lf 16376332436)) (lf 2023615) (lf 131954482479176))) (node (node (node (lf 1269899) (lf 819740902141902876) (lf 1269899) (lf 1269899)) (node (lf 11289920813158002606098) (lf 122604674187272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047258181) (lf 108863060230186) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 1220755) (lf 8265069178910537269288) (lf 1220755) (lf 1220755)) (node (lf 106115557187757) (lf 14966734898) (lf 106115557187757) (lf 106115557187757)) (node (lf 16175194319) (lf 891813885987291192) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 103914654638229) (lf 1135002771931463726) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259986953) (lf 115455096930378) (lf 57729259986953) (lf 57729259986953)) (lf 8389615707) (lf 1135001675037114412)) (node (node (lf 8486285992611741450374) (lf 1135012667535720512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1777753) (lf 103364025614356) (lf 1777753) (lf 1777753)) (lf 17249050865) (lf 123158389522528)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (node (lf 127555698237606) (lf 1080987063388209224) (lf 127555698237606) (lf 127555698237606)) (node (lf 68725718605853) (lf 14093533220) (lf 68725718605853) (lf 68725718605853)) (lf 3178773)) (node (node (lf 5301723147) (lf 6420241649148895789096) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 81371108990996) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911015) (lf 118759604551736) (lf 16040911015) (lf 16040911015)) (lf 3490127)) (node (node (lf 14564139159) (lf 119858310889516) (lf 14564139159) (lf 14564139159)) (node (lf 1564859) (lf 1004403883919212594) (lf 1564859) (lf 1564859)) (node (lf 7852679219) (lf 1044953867785797700) (lf 7852679219) (lf 7852679219)) (lf 864780748316999696)) (node (node (lf 1826967) (lf 117660629778496) (lf 1826967) (lf 1826967)) (node (lf 1695889) (lf 846751500763168776) (lf 1695889) (lf 1695889)) (lf 114852675792889672121417788) (lf 16107724912))) (node (node (node (lf 1220741) (lf 79172890853392) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1135039055815180400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 17248821465) (lf 127550328700964) (lf 17248821465) (lf 17248821465)) (lf 3326245)) (node (node (lf 1224996691971784712) (lf 102265856147496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 105565532897448) (lf 122609640030244) (lf 105565532897448) (lf 105565532897448)) (node (lf 1080992019110461608) (lf 14496235588) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3318163)) (node (node (lf 972878685320413320) (lf 981879282807144492) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 581699) (lf 1044936275599810616) (lf 581699) (lf 581699)) (lf 1675405039932162148) (lf 963859940924637212)) (node (node (lf 1581217) (lf 13825409102) (lf 1581217) (lf 1581217)) (node (lf 14430134419) (lf 9127559176) (lf 14430134419) (lf 14430134419)) (lf 115457138689183988937637950) (lf 107215269199936))) (node (node (node (lf 40134926016521) (lf 100066027552796) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 74773166587912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990887) (lf 11140825126) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 14161207443) (lf 7896071247040891846696) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 945847187588923430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429788193594314407980) (lf 14496399448) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375473)) (node (node (lf 51129237069845) (lf 105564793733166) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217821735768159698950) (lf 108858027098182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1112522164304265398) (lf 1135014319756378152)) (node (node (lf 30239724216359) (lf 864791188845625398) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834326425623) (lf 7969885227341442498568) (lf 47834326425623) (lf 47834326425623)) (lf 9445859000902036996286) (lf 138551552344136))) (node (node (node (lf 1187979) (lf 864776898415689756) (lf 1187979) (lf 1187979)) (node (lf 133603213598867) (lf 1004393986301149204) (lf 133603213598867) (lf 133603213598867)) (node (lf 7315693605) (lf 127554758180906) (lf 7315693605) (lf 7315693605)) (lf 3211591)) (node (node (lf 1220741) (lf 1008898683561574440) (lf 1220741) (lf 1220741)) (node (lf 139100906021037) (lf 778308) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911055) (lf 891816085010546748) (lf 16040911055) (lf 16040911055)) (lf 3539321)) (node (node (lf 270363) (lf 113261912113206) (lf 270363) (lf 270363)) (node (lf 57730333745161) (lf 7248535626) (lf 57730333745161) (lf 57730333745161)) (lf 16980599019) (lf 13087719478)) (node (node (lf 31338833174565) (lf 1008911877701107776) (lf 31338833174565) (lf 31338833174565)) (node (lf 66526963769417) (lf 118757188632596) (lf 66526963769417) (lf 66526963769417)) (lf 17248952513) (lf 702640711539064848))))))
set_option maxRecDepth 524288 in
private def p24964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0435045bf8e1a16fa369c7110b7d1b4638785be8d9f1c242df44518d9e1142319c6d308a118c63688450830f18cc0c3462f8c62061a302c62f030d0036302800c85870c5c161440f8852103a1f0c42b07c10f8e21583e2871f10b41c74391885a0e421c2c34107090e261a0838887070d041c143b786860eda21cc4270871388e0d98e2285b30c7c16c4d618862358236bc31d0dad0cee0e2833a9c07073c7014de9886637a26fdc31f1bf537260d88dc89b4f17d46d3422f899a08ba6e2c5351b8935ce19e8d729ae3074c6b84d95867e36526b1c3231ac509b6191826c84e70c8c1394399886a0e6211fc1d1047d090e0e882428483074412044138862104a6a3c1d31a8d0a9619082a485530c8415442ab86420aaa16fc31f05bd0b5e18f82d683f3073c0fc41f5839e07d20fdc1cf03f509160e882449a8701ec6a1428183a60a02142c1d305090f161a383c483e7073c0f94369868a0da21fac43307e90fce21983f287e310cc1f842a386420a8a153c321054d35160558d449a930c7c6a4428983a60a22141c1d305050a1e0e98286848f07441234367868a0d9a1b1c34506c50d961a2836487db10cc1f643ef88660fba19ac31d06690cde18e833686670c741994443885e110a20bc431082d10562188414883310c420c436b868a0daa6e8c1b91ba135ae2198d6a9b37074c6cd4d79864235e2271c1cf09c5390e2438e2e9c83121c2a44e3f83060592137c1f303f2127c1374e3d8346177a71dc037069d38e66ef834e9c6f03447094e3588be1522322c6f90c89196637c86589c6701440d24e319ab609da717c4f90a2d38b60678e129c5706e419c4e29837e0ce2378c6230de1389e2ef826903490dae02c84a506d5389605780ab00550d3e19e834e9c47109c2fa84389c4306b436681690c5b19bc3164e0d8366383270fc1bd02690b662c182d8887b109c21e4e1d8936130270dc4f509e611ba70cc321020e0a8a70bc6c50def1be437b4e158b86172c2d24e13867a00dc0778ddf069d38462fb85a69c1f10cc6a58e030ab20fca706c4270bea10e46d4832c85b70c7c16d4e0b8312064c09a46478cc2191a704c191033e04d2703cdfd1c0b06d40c9817c9c0701340fc4e018946127c2ef4dff84620b6213bc1cd04ed37f60da81349bf7160c16d4d9f8bee367a36bc5fb066d1afe03186d70c271afc3094df9837a04f26fbc107055137d61a2849906cd35660e7849b03e9192e6ac864a9be7026c13042dd863e0b726f8c31f0b060b72138c32304e137be18e81b9066512d623b84b49a5709b468fc50109fa11ba68ccd2b1a3e0ddc68c4d2b86fa0dc4695433b8c020cea6f6c37d08ee0d3a6f5c5e50b3937a608483f09bcf06240c98136845f072c039822e9bcb11f41a846798d7e19e26f1c189032604f26f0cd6701dd188e35f86229bbf19ec312c6610c49352e2528d4a9bbb17ec2d54ddb8362376604d8dd78d8e186637386190179375630081c50671374e276831b0136097a6e8c3071b9f17ec19c4dcd89da13642864dcb8bd20caa6e4c4270be210ea6e3c1c30671355e23d8d568c3f147c06780ef04ee195430f422d80e608b232ac7010ca934a66e3848308fe34a26e3cc4108f6310a09fcc190402316a09dc13b031604fa6e2c0e50789183e30786729b4f0c546d3434d80660d326e1c34500a602cc1b54dc1805605240d24dbf8e16192a6decbed04022fc20b3c4270876059c6ddc6c30c4f1c1c3134db9837e36de084813c9b6b356434b4db38afe15f423741f7839e07da6a5c1cf1a9536c618e833a9b5f060c05e4dad89da143a6d5c4270366369c21d8da98cd61b2636586c89b4f06cc1974da5807e03540154da3820e06fc15c813c9b430c7c2c58d9f89e6177a6cec431063e16342ef4d9b8a6a03941424d99819e03c26cbc47903b13656249804706b9364e31b860f8e06183a6c8c0c900e1363e02280629b1b160c2ef4d8b8bee16926c4c6d90c71361e30386709b0b164c2a04d83836a04e26c0c09302de05d40d24d7f859606926bec4e11af719d436cc6f30db1031e0bc80c70125182e30586ef0a8135e62ae8113054d35de03b8d768d1b1a3438086709aef01d46bac121022a06926b9c481006e0d426b8c5330b1a0a1a6b7c0d101e135b624181da9ad7157408983f09ad303c46b3c63b0c431b743104d65831a062c13885d30551358e27c82708caf15c432b870b0de935862c084169abf01e404944e38936085c14d805503f1137e271844709bd357609180d7822e069206ac0d701aa06926adc6550e021bb26a0c32304dd16be21a8503073116b62d685c10b5d1a160e98d408c87190c35f86849ab31c2c36f467d8e021a32303c6070cf9355e2ca84e08dab04240d246a78c161a9a304c6090da919fe304867e8d2700cc0188c1884d70c8c135460d8c1a1a4a320c7010c8135563638d538dce1862088c10d022200aa6a8c10f021600aa6a7c105020600aa19cc31d0671353604d80be9a9701640fc4d4985f206e419c432d862a0cb26a3c0d9050935162e485c5046609ba6a1c1cf04c608fa6a0c0d90a560a1269fc1b5020e04f25efc36f06fa0de45ef41d7838e075a13ec1cf08be09f40fd4d3d8b9217040a682da9a7717242e38d3980a201540d24d378576041c09d434b867a0d2a69ac24f04a2303a699c1b30655) (q (ReplayFast.packedGroup 6 0x10422d8c2e11d3d142646782e113b214242d88307134e3a6c2f989d503660cb433586690c361b9434389a713b217cc73388ce8b63276428482e110e216c44d381ab0be63a9433586c91cba3a8e4ea8e89087a10744e78e7d8b02104c1dd89c707f226d272ec2e113b2233c43885b1134e3a94335861b03560e9c343cea3105d18a66c484e08b6321c446789d90a1218a4170830505f624944cb81430b6227542f881ad1cba20bc738841d139e16044da84af00be03043438ea89ce306b473e4e5d93b20b8446786290a120c1449282fb132e16c44ea89b5035a17c473386e90d9210ec72e841d139d16c60a183a7105e26d42578eaf00be185c30d8eab0cb61ba42d882c3049a142a284c9d9119e0b844ee8ead0a12275473889a703663a86744841b139e053c0488511061939c646789d913ba3ab428489d50606249426c89b5095e142c374861b011220bc0d88ea08e2315e438884ed04561b7c6df865b1ce2097a284c5e505c206ec74d8443134e0e9c1cd8303105e26fc4da892509d612bc26c85090dd21a7c2048e77138d3ab64ec89dd0bca0b844388ead13aa10840d6843b1d123a7c4d38e5389b2394c4924eaf874e20bc0d4805f1cd53ab643889d913ba179446783a7105e26d4257805f1d5706a41cd8e6b1d5326fc30d84eb0dd2143a753c1331b6116d60ac85118b1a1062285c5110b6a142a752c1ab1cf53a7e36186c70dde1b942cf85b70a1939ee2f9832c9b6b26d402f80bf013a39ea314ce9f105e36d43148307134e0b844678e9b13aa06cc2fa832d0cd6186c751c9b51d43017c0604e9f9b6a18a418389a705c2233c74d89d507523a764d382e10366233c2fa832d0cd21b944ec8e67873e399c4da4e9b874e0e941cd89b5105e27644df805f035e17cc74cc09d065a02fc74bc61b0cd53a560548d409cf317d419646878be2106420981950776271c1fc843d0d8a1b1c34386e50702143c1a984e5073118a66da862910e239e44ea841d139e160474984310f461e8474a85a50a8a386c28b84c1092e2a9c2ef4e95919e36d431488711cf2275420e89cf0b023a4c4ec89b5098a12bc6124e938a8e169272ec5811cba3a461fc8e8f938e3a361dd84128c5321c473c89d51b6a3a34314882e9cfb3a2c6e44629835a0b8474489a705f6265c0a1816b0c52189c6a986c3017a372404e8e7c9d1b36d44388e7913aa06b41708e89134e0bec74683a913b13a364cb8143035a17c421d8e8b8d86189c0b54e898bea3a0c1964e8782763a1608382be9d0736a421d4e5d87520e7c4ec89bf095e17c42758e5d0a1d3a0624384c09cff1b942874e7d93b239ee1ce89be9cf321c40e088cf074e20bc0d48443136a102402f89c71cd6185c34b8e7787360e944df89d9013a39d62758355072139be33686ea9cbb398c21e4db5984639744da89dd119e36d44ea841b139e10c40da8089105e017c5cd8aa71cdd36d672e89b513ba233c0dd84430812271c1d283a70736276441789bf0bca12bc275809d06aa143c6da83909ce70d541c04e7183060b0a737c173007639b66f680709cbb27744388e5d184539ae05f809d073626fa734c66f017e25a404a809d0462350428189be9ccf26fc2578e6589d6143a731c6c90dd1187630e80be9cc313e46a04e5f8a06350272ec42113aa396e2058e598382110a72bc40b0885395627882609ca71b0c31382e105ee265c0a1816a9c9b39340b54e51817e393e30e850e9c9b354c3144e4b8d4e19da724c577081d391e0cd813c9c8b167c37786c29c4f37246aa80be9c1f0824612433b863a0cea6ffc34f0c8f19e431846338c8e18ca6fbc0f7027137ce36786c09bdb012402581a49bcb06fc6d846d1830e1b426e6c0bd0a1a187630e86ea9b9702040154dab813a02fa4c3c98703be25a26cfcc19090230a26ccc5e7084210e26cbc4f904d9197e32f86cc9b0b08a41614d8181ca14d41434d6d8646389a6b2c03f1b0109be0e7826e9a570c846fb461f864634aa0e6c1cd0c3d059e0d681669a67073c70747118bca3732387c47b1b091c3618a8daa8e1700cc6f647098afe367a383c31b1be51c161918dfe8e070c546e54701867a37921a6c33d069908b6266822c8df3063c6b246f3806a35b2373c1c71b2d031e01d80c68d9700dc6cc46b78076364213ac1cd04e90cbe18a832e84bf0c6c12f438b86820e2a337c1af1a9910ee213843a86af0cfc1ab435d867e0d7214ac3190529078e0e481e283c307240f042618636098212ec31b04b90e1e1a0838683b3071c0ec41d5838e07520edc1c703b509e60e68278876b0c54699432b862a0caa194c31506510c9e18a832686930cf41a44351867a0d421a1c34307690d6619f835886b70cfc1ad435f867e0d7a1d8c34307610ee61a183b887670d0c1d9441188521042336c66f0cd9197e337865e8ca719bc329461d8cde18720c3c6cb030d18ae365862a8d3f1b2c34f468b8d961ada30dc6cb0c351986365868a8c7f198431f46158cc21852372c6e70dc91a76373869c8d131b9c344464f8dce193a355c6f90d551a1e37c86868ddf1c1c38246b58e0e1ad232ec7070cb9192638386488d9f1c2c36746b38e161aca34bc70b0d2d196e385865a8dbb1b7437746bd8dba1af2358c6dd0d611aee37986ba8d231bcc34846af8e061aba228c70108a10036380800c8d43) (ReplayFast.packedGroup 6 0x2f230cc82f10e218644678db51da226d44d38601038a3abc30b86971cee271c20484429b6b27544388619105e06a42848e691b6a354c3638eb913ba17dc769843b0bea3b9c4d34eb98842179c21d4db59b6a233a734c9d510e21864467882f035214244ec85f11dca277477389a71cd20bbc1728925132e3ae42c189691dc2372420e8e4d139d3b9e2fd8e289dcb17c446781a90a12108474d843b134e32c417a82ed124a265c77089691dc738a411885c10b8a0b740ca8ea89dc31b1c3728d530d8236fc04d84ed1b5a1c1c10480be8c3320bc28486191da237544d34ed1874a27640d485090be6391473d82e505e63b3e4cb89dd0b0617e42d54e9b85e639c230cc9d5105e18644d385f50352142474d89dd1d9e17dc769843b1da2265c76ac5830b553b4e284841d0b5616044e74ed185ca06a4366866d1cf13b3e4ea882f035214244ec8e6905de0b9449289971d7225a404d8ddb1b92107405e89cf0c2e05646df8ecb9be208a46e94eb98b0608c46f881951d5217142d54e69905e27644ea85f503523a2473d841d0cd6273c3648e6908793a6e0d482f31d3518660df86189d6b15e416146198a120af419945098c320ea428446d588661b524dfc5e90b3d14264df85088b3f0cb42cf86ef0cc926fe1d286188d131a2436340fb81f603d40154509905e275428489a70bea06c41708619073a26fc04e8eac8a13186476085089cd71aac1f14d85881236da30ccd8513b218641708eb5060e0e9c4d3882f0be606bc7354eb59b0a3ad41d3882e9d6b36142848eb5035e3acc4d34eb593b227742f28d8505c23ae475a8d849d73269c735ce7b1c8b19a4372866b0d3e186c7354d858c32022441782e113b2275430c8e45060e269c0d98309124a39ec331865b0cd6186c18089971db202f44b48095030602744df8ea10a06273c6a0857b1b093a862c08e529c8b391404486189c8b27744ec89d50c320b8441781b11c8a3a844d34e69936a0fdc4ea8ecb07f2172c4e383bb1bd1391630c850905c20c0c17c8925132e13642bc8e450836273c0a789870b821062722c5f11c8a372230cc6191da239a44ec83a90c3139f6135827109fa0912734c871035a39a41708e7d134e3a2420e8ecf139d39f67708871035a39a417085fb134e3a2420e8ed5139d186673e89d90c323b4a73ec82f0c3227541708e7d1d72269a73ece690c3227542fc8ee08c3320bc30c89d9073a26fc04e8e690c3227642fb88710352142417080bd1aa619a473c8987134d18664388e7d1cd20b8430c841d139e16047718e4d06153b8e43882e10c3210744e78ed51dc3261c2844edf890a00e41a481d91dbb18fc33d4edb9aaa10f276cc09b045602f46e98ed79b7e185a76ace6910e20b842fd8ecf134d3a8e0cd81349cfb3a8c73e8ed3874a2752764c23509a539f67348305134e17d443881ab05c239e4744866b083a1b244e78e7d08793a8e7518ec91da30e9c4ea4ec990e239a418289d91d9210744e789a705c23b3e4da8e918be606ac752866b0d923a4421e4ecd81460e42764c9a703563b22751c9d91cd20c144d382e1105e3a8c75cc8711d4a19a4372866b0d3e186c2f981ab1cd73ae47354ea385c227644388e69060a269c752866b0d9217cc0d58ea29d2316047484ecb9d22275275ec4210c3139c60d58e9a9cd3277443885091cd2275475e8925062639c44ec8ec18bfe261a74fc58d082d261e0df89869ce30b8421084d90bce06b474f843a8c3306b46e48e710d8e060c30c4ebd90e2277473489d5084206b47608ebc9d930b847444ec787f23b161aa8ec38aa604041f14ec18842179c0d682e105ee265c21d8ebf828610840d68e8a9d7b0b8474489a69d77041c1534e699cd20e944ec4e698a1239a475983129cd327742f2887105c23ad44d3830f03560e9c4178ea50cd619a430d869f0dca39a475cc39b136a26fc2758eb7813a0e441bb850e9d6b1424759c601038a261a758c09b1d5b0cb4755ce97017909fe2c3815104fe0b7a754c2311a81399e737850c9c9b056420c4987857a36c22d8c1470af60b0a284c5091cce16c44ea88cf05c2261c4388307134e06cc73c83a90cd620bc30d8db4930f399c28485f70b62275446787a30f42393420e89cf0862160474e8e931c36145c70e84c1092e177c1918321130e2b3a726c5b113aa06b47338509119e0b8474489a705f6265c0a183a9105e39346da4e9d8a8a169274dc4211d1110460a384109d0b04ec74281369d3306340cd81369d1f09346294e678b6227544ee85e70a12233c733882f03623a3c438839d136a26fc02f809d017e354c363843b087a106c1fb83f9139e271c07e83bb07a13a3e2d889d50362179c170842108761b0c36386271aa636be6d7816a9ccf0ea428446e1893607da343ce97065916c61d28509919e0b8428485e11cce27542d889a703660cb4335861b0d0e16c47338e9d13a916c62d88e6713aa14242e085e113b2233c17085fb06060be44ee8925132e13642bc89b5095e142c37086ef0b3e106c4e78e53829e10622d8ce6713aa14242e085e113b20b8443881ad0b62269c752866b0d9226d4744843d083a0fe474789ce8b63399c4ea8871035a14242f089d90bf62774210843b1ca616c2733c5090bc2233c1708601134e26d41d3839b105e26fc0d7805f1d3139760a2841f0aee))) (q (ReplayFast.packedGroup 6 0x184e33d863f0c1e2a9c0c7820f0dcd183e553803915f906765538031033a0d3a0c7c18f162906760c78acf1f0e0df41b88b6a831f0c8456783231ab208640ce818f042e04d41908acf0646356410c8a530c1e2a9c2418321159e0c8c6ac81fd006207645538031159e0c84191849b03f601046ac81fd1f0e18f43098f9315f92d8e10c813c948f06740c7813c8c1f2bf456783210646356410c8a53159e3e1c307837106f62d8c1e68b728c1f2a9c2428321159e0c8c6ac82190c1e126c0fd804103fa1822307c0390066291a030c033069e183c0304f9380c60dc4581422f899a18cc1174a6386de0df45314f83863e0c8419182411f0608fa144c0d9051112d601c84b503b13e2e2b183608c6f11942a446099f160d3a25ac6370c1212d27c8c31f06420c8c7c7c2830502117c00d81fa9f1b01e41234f8b8cf618540314f639ec61c3a7c4c4cd070d14fe23a853e9b27364c0314d67819e359a29fc51f0a7d3e1e19083231f0b129402c81fa9f07117400c81fa9f0312341ab4f7f87ca3df602783689ef719e41a84de19bc2076a29fc5610a7d3de632986d29eef0c7c1918f6c9eeb06740c781349ee714ac1414f7185ca26627b7c86310c20b9c4394f6d80f208fa6b3c0ef1ace1b9a7b3c0351ecd12d61b7848d09693dae24c83689ed3148c06983429ecf37840ec4f6583b614fc7b1c6dd0c753d866aa8f309ebf0c841918f5d809a07ca7adc3170af21b3a7acc99b05ce26327abc5f31d5b06bc7564f5580720d247a9cedd03ad14ce0e881cf04d914be299852e846700ac71282329ea315142a38d1e9e9f3504138823503d211ba7a6c1c10212110c2e183f29e97153c1fe85689e93042409b4f478b86174c28b4f45837e0cca7a1c0310416120c7a0c0631b26076279fc0430066018c1a5c60f06953a7e0ac8e9e814b0294053802a924b01ac4924f3d9d2e0cba79dc2ff0b553ce62ad82aa9e6f179c20d843a9e6b06ec2214f338bea3cc269dc5c51a7609c24eac1b113a93cc60d8843c852b154c08082949e5f09c473e85c51a913cb6210816a9e5733341b88cc29e531b942df4f2784163092792cc27041a33a2791cbb51946083c60a4da580f207446d24e8b835a051420e8e8b08713c862a882949e3f12ac4834e65895a399278ecf1d1e3e0fec50d841b144d3c7e441842114293c761ff83f9145a106c5184f1b82260fd2071c54f0ad9037e07180df03493c6618f814d03490b760a682dc9be303f409b427d84fa37c278bc2e31e2b08ac2d84f138976088a788c2c31e220cb273cc22b05c615ec0a38e7905863c4632e8664905f0c044174eed836639e2208c57b082109ee735815904f60b72262c57b1dd9130e2618453098936be0d4861b0c5636ba787c09d1e1b06a46eb8eb883e302bc0f882709e1703dc07f802a8c5f18bc05e4f098076024a783c3bb07e13c1602181e29de7140c7794f0389a2091234ec69d0d8d3c061518557050d3bfe08983f29dfb04241f94efb878a0f5277cc0fd02f93bde71282709deb0d1c20a4ef3816609c2776c22b1ba63bb41614dcb820a040c0468dca9cd7055c20c4df79bee04f409d80ff1a9d37de034806d1a9e37dc0154dcd8bca06a426c8dcc8d3739ac34d4ef18202154c3684eef856e36c4772c5c30b8a3b92776c65d0c993bae01f8d5e9dd300fc049423384663502771c1e504da09ac2e98ee29da317142e080b304e20e6420981e903ce3b42772c1e504e23b8e0cd82a89dc30eec6b54ed3894a01641b44ed187760da2767c0e902753afe17b8ee29d6b08c472fc0b31cbd3a4630486729cef00f46f6802a9ca30bbc4ee4e4d83663a2213dce4d047d08de11b827a9c8b1aac36249dd865a27660b5862b0cd5275604e80bc939f17fc71449b58b9a3aa2284c18d06710d861b083a90a1109ee13d802a8a130d841d38508934f050c4d348718292052c015450993aa14240d688708a1314244ea49a785da3ad2438c9a710e1142628489a781120d82492c065005514264ec887106c226d42848e45124a39444ee8dcf134e0bbc744841d1d22273a6e7c1c31b9d394621082f51961391604583609be30a7c142462f9aa618ba4cbc4af00be3942417c14d1be118662e185cb0b550d861b083a51d7e249428483611baa269c4178e7713b217cc2848e451cf60b8c1788ece86c320bc30c89d506c23afc49285090f46269c2fa8ed105c60bc44ee89970b0617dc28485aa92d315542ef452f8a5e177a3d1c1b90f4317fc19c451189e2097a1b0c9d5105e39dc4ec89691d7e24942f88619105e14243d187a10a2227746e889a7011a02042d68ed105c6265c0a6858305b637c420c85ab0a5608f44e785c31da6094466b8ce5081a0d8466c4ed3939e14ac3d187a1184630742068c1f06c3151c6e283bf078e366c237811307e60d840154ed19cee142473c8ca90cd61b2430d843d01820dec4da45118a1213646728cb508360bac4e78997029e1442757c66b0d9210f273bc509035e06c44d38dd513a925a64178969013627642848eaf1baa269c2f98ebf124a02f473b8eb10c2e093c6df8dd29d7f024430c4eaf93b220bc04d861913aa17c475f89a7017a39dc75886171b7e374c1278eae9d7f17c46e889dd1cee1364757c091124939de04d84ed1b9939a617985e9065936d60d48eb9138f0bb475f48cf8136) (q (ReplayFast.packedGroup 6 0x29ca802c03503b112d623b84b49b1b0c7c6c64d3b815e34ea801c1af119d3af617a8ebc9d1306c47444fdb890a3f6a7fec2191ff93f762ff8db0821f043c7ee4fab85de3a92782c2091e093d360838faa9d7310247a64e69835639a26c2c1ad1d712bae0e08d84845b072c11646f3838e1bca1dac5f507690d0e1a18aeaa003074c0e8830d0626053416f434d88ee0d325c1c48517053ffe240837b069d3bfe2ae8efe9ffb121c70e4ffb892a125c2ef4ff980f201d46a04ff788761a741c84ff58776053c20b4df1836a37c27f9c46108b212ea7f7c05706c93f8624e83669fbf014c0d24fdd83d60aa2793c2111e4d3f460678ad294a7063c1008a529f9f06640cb8fb78a5e0a1a7b4c41d0871038e1fd80e29ebf0b944364eb785ca21a2748c4eb013a19ac334861b0d3e1b9475b80be9d170c146e744fb89f611ba728c09b1bae37226ffc1ad0bea3942386c5f50e19371626c85e50a192e3e04e84eb07212e160e2860108852e0e01c8f5e96f701e41224b3d8b8a17342d24b2783720cda585c4eb1f6d29ce0a28a13835a05aa071c5ed01c509de28f82768e1710bc2188a17110a108450e44b586de38ea225c4b506d60cfc7f28a37160211dc5858a830796284c2258ac3171e2e0c59381c70072148c6ff84c916f5112e5098b0b15060f2c25a8b0115060dac51b833f0896049c59e8aad157e1c2c1ed852301a629ca59ec47700720d3c338867b0d4218547e78a6b14b20f6c7b4470b8e16292a59dc17b00f2095c7744a1396162a0c1e584b506d62c041a18685052e112e51b844b15862cec1068a371fca10bc21a8fd11d220324537444b886610c42258567166e0f6c5078b33081a2cf2225c43314260f6c2258b8496172c0423b84b506d628dc70980cd01a235a45854b2581a2033c5924d69886610c4573c52907892b96295854895a700d46b481d8896b2c04569812b15060dac01b836f08ee0d3c33d8615155604cc7f084b495ab17b47454ad395a62bec1068aaa95a70dac1b7847715a62a0c01b834f0cf618fc0ec8aaa95a70dbc23b8ad3069219ec30a8129149600cc6c74ad386de11dc01c834f0cf6185409484b59b1e295a1a1c4b515a60d0c7ee8ae4896b0d0c5728ad315062a9423c836b15e204ac56a820d0ac612d456c4ad386d62b6423b836f15b23fd4709434395b20dac1b983f71fca11dc7f98dc515062a940e3834315c20f2c5738fef08950d0e19f83db069e19c430386a106860d7422880450a3a148c5278af11fbe2b4a6e2cdc515cd3fd6219843101a2033c5708fb115a537167f9836b06e611dc1a7867b0c4a19c43038fe5085e10cc2188dc5141e28441ae841d001203aa6e2c36b06e611dc219843107b62b841a38dc51c5a2b4a7f9c03915493fc6000834e9c63033c28f8e310a7d3fbe578856115c93f6621984351fb10dae2198435160e0dac5684fed860216a27f5c433086a0dac5834fe5891a122c7f24fe982562a0a7f3c03501dd3f965838433086a0d8a7f1c07904853f861078a569fbf067c2ea8685024e0aa27eec3cd15053d060218f409fb700e41a74a3786e60dbc5a9489b946e226a316c62d0da528de51b841d147507862478043041207827eccaa506d62ada7ebc50707553f56445841d144128b651683f91435112e21784311436288420e80fd11150d0e227844b06853f4e04e81b11db73b6c05f4fd1808a12341b78477085e10d474880b700c13f3e1078d8e9f6710cc2188fb29f9b10341db4fcb8a563f2606c82869f2f12147cb4f9f8a563e7a1adc04709260d6a352ce170ae11a3634687008713132435286a70d2219dc1c480030e013f1e3058676962b2c5433d40a18a560a1a04fc0190125003604f80a100193f16162830c9f8710cc2188fb094c700e45314fc184023cfa378c6f10a81144605185109f7f3ec41ea4fbd835a398c21d467388061abc3394fbb8be613ac0d78fb99cfe0cba7dbc5f11b92398e731850e9f6b17cc1944e7f9cfe19a27d9c0db07893ec61a38dc49f5f013c1b24f358bf23cd22cfc5e90aee167a7d6c4c909bb11f426e4d8d8bee36327d5c2bb05513a4623b83ab0a0e0d2474884b29f53011c0f04fa789363e6a1a1c34300120d727d2c58108253e8e121845d03ed3e86098811f03493e7e16282869f3b12341bb804506b50e1e26483869f370a5c0fc4f05891e3c127ccc29705093c6e2ae8f1a9f2f00e40ed4f959c960d427c9c63d0cf23e1e01c848506a13dfe1ff83609ef704dc10d813894a317d421d460f95fa2a9c307848514a1183e5538afd090a00e43078321063a07640fe82be93bb06ac4ee43b781a6148c1db4f5f8c1e076a7a9c2e7122d1bfe33686fe96e717bc19740f181e2188433b835096d7120401b8b6b0cf60d425b5c0cf162b18940774b0389323dfa528ca510c2700e43094a5194a2063a26ec3511af61372567c20103b129ce725834294c7183c0eb4a5183fe2be2309c60f03b10d361be834c8c1f3dec31e419d9b1213720c7cafd0c26183c553818f08f229441078f5303392946309860f154e063c23c8acf14a2075c0fe8f5f14a52946553818f08f22b3c7c3863d0cf20d3c1b78b028c27183c5678afd0c263d7c0fe8aa7031e11e45678f8716060dbc1a78edd0dcd184e3078afd159e09247c18aa7031e11e47c38a63069e184c528824d14e5) (ReplayFast.packedGroup 6 0x319a627c47d08ee313a692c47908fe12146924d9f893e07da5d5c203175531ee6cf8483090a331a635c51f0a812fce1268bf2986f31ec1268cde975b30dc5e08bad173530de61b8e0f180d30de107820118c1302e5e0820d17352eb6107820317512e7e6058bd3173e080c5d64c0b98d630dc1048c0a98d708041078c6aa1ab2f0c5d8cb9b049a2ec2869c201184143466648cbf06e22ef2867ccc317063092795cf2b17822eec1b78bb89e573cac1bb837d197143365de8c21041e337246cc8d91205432e47988ef07f623aa47dc8fb07fa0ffc47c426584ca422a864cd4f0279431e23f81d89a5311f469450c5992e32641b88bb4999b33146678371178531ce63990c5199a0db466150c586e60de465c4c73999232fc1b78cdc97bf32046394bd997b22f7c861cbc106f6330a63fcc7f18492f7e1bf8bdf177131fe63f824d19d134d663a824d183131de60d824d18ed320669a8c810496309a639cc73196a093460b50c18be2398a73fc5f31cfe3a9285fc1ab214542c62f790b1065d42f682e84ab1cc542ee255850ea17317cc197450d8be6143285bc2ef064d42d67578da68ac7327c66e856319c142ce0d985f5087a36a477650778c560592838ce6f1cf5407e16c90771bf50f862a783e0934f08c417f8258881f15dc0a2841f081d197e6c2865f134d223e2b9840720e1038e2f683fb203e038a2edc5db0bb2133c123888f00f60692858c6ff0add42be6c08f1a808f011c0f1487b883621ea856c1b3087938ce113821f00d207ea697c5db0bb234bc71981fa8d4b17b42a783fb0d4942ae1878258a153208c853c3610562207a852d08d07e9428e2a882b117d5415e02390569fef179c7fb50a18362412a84fc83105e61ff284ec0db079d426e6c08fcb07a13a762e685c51d3941662ed85d901ba4162447c07d111d1a2634483808a0b118c2348504865717bc19550998a560a124fec5ed0bde27f25f5c5ef17d5029e053805aa0df173412b82db111d34be02a8d2e9ddf26dc4d8841b135d27ee4fd837906fe2f2a4fdcd0506f62f4a4b8cd111a020df45e7488f899e091a440c48709fd1fde24e83628fb7220420e89fa8b6741bc2d947d38a563bba3e7c7db0fa6223c1fd87ce8fb71f6c3fb488f87fe1f4a3f5c3ff07f625c23f3c3f9111d1f6e3f583f90fb51f4e3f383fd0fa5425e1ff83fb13d927e61fc89f882db06b40b6509593b60bcc43750938a8e2cf2848c54f1301421e42e82f312d534be2ed85cd0bb217148434d2389562fa469783711a45423e03b807503492f8e2ed85d904ca099c5f14d7f8bb6176484190671afd423602983669a33153c1aa8d1907c5422e267824291f723fc1fc88faa11301f40d250879c0207ea842c28705553da61a383ce9ddf3bbc1e9457b884e15ec7b45083899e0902840c76f0eda11ba83fc355087a1a74766507d803a0d9a83dc1cf043941e642a82e5122941de0aa8242a0eb388c40c43bd877a0fc26b0c1931ac10a960e781d3054941ce2678fe289ff125425d44fb89fe13ea2b9c4070ae541c6837846e9b83353c6e0503ba0764054575506f868e0d141f64eef83a60d1c29a846e856f0adc77781e50df12546837895507f22542837c3ff07fa253a458c4ab096222c2836c1d1039e40622d9c11107e515ce1de8de88adf15cc2d9856ea0d702d40d250698212101c78350338bda40ca833c07b0485154e051839182020d542a98390a0cb0344569485985e62162831c5ed08794186010801b0169417e08982aaa06340c473e4e219c4210ea741c5ed12051a6e0c4841687231a6c1c84e2388420bcc71143b58bea3a0c1da505d8be210f268cc18507212f6668c8bd897c72f8c0d2505b80720d4282cc0e10349415e249835e9f53044c1544d2d80720762690c4931f51195e32b82949a3703848204be783560bcc3814be18d6a19925edcd1b17ce2f841b68bda9a3734b468d83751a4134b61b8837b1a5918b6213862d1e5941562058b849b7710145c2416d884236146dd816ca0a70d9c057826a91b3238c15888d8a0a301540fc504f80ee40f2826cd810555412e2f69026a0930efc015504780b207da5d1c055174540c60559030a06f17144c34beb86561bfc2b84bd997ca2f7c5ec4be3832a40dc1354bdd97c62fac1b78bdca08b05640a78310a087015c1f48368a0830b1c143503f87760f3a025c04d00960aaa04fc00f013d40f60b98092987b086c2614c3b857a130a5d1c29b03f12e8661e8c3b17420db45d14c3b86ea0dec61d502b836640aa81dc4091df930f65d28c3d06e23112344c689087940e60178ba0a06f0b2c03e8e7ca06b0b2c1225033835a409a818c07904d540be1aa83e2a05b06cc1ff902a9c47388c6d483b4a05717d475783b49be7070c6d8457b8af637ca814c0210125409e1ff86a58d4a10f2812c1e51e99408e2a885708c8f191c6b95021809e37d280fce17087940760a682daa0371bdc3715019815209aa80bc4ab1231403e80788b0a02b013c1b350138caa09e2808c2bd126d0e4e1c98fe0a01f22cc25588a6a01b033c13b500b8292039a117c341045d08ce29982329e9f347c7a75009806e0d427aac4851ea9359e01a8d6684fb015413e4f2d835a3cb213dc58d04f51c4617587109d6306bc758500788fa0d227e7c0e11f9d3da60d68f689ca306c47284a73883a)))) (q (q (ReplayFast.packedGroup 6 0x118c22d84bca263117422a84ba84e70744139512f9dfe411c7d44fcf9c36145a169c1070642177c15582d31f9d154e2788552a25b0abc0ef8c56a25736c42ff84c2a25310cc21a9110a24f17fc28b5125a08e02cc2525123864614042ef511189320d8a0abc1572221448618187a0a23f042488ec1b5026d446e3038356a233070c1995117890e12ea88ac1590b1a0b6a7bec4991ef9444e37f856aa223054c01545858b0a1624237510f892e155423744cd819a3d9a001c42d0852000a039c42d085201cc266838aa217442c52450f9a20643e488240038d02181c3488671070a000c1a7510d82522a72885ca7902522b02884c429085614741d851058852109c882510780f200aa882c59308452a460948a90a20710b421484c907053e06216842b1f0144061069004a1ff1ac420150fd9c9643ee214842b01a20eca87cc67d0d7143de06d802aa1eb01141ac50f38bf60cd282ec0651bf1391682e8e4507c508b60e5822c876b06cc1da50ef8be6265a252c059094934e669c81fa894b12941b350e38ab20fca781c2cd1e0502ae27c8d63015609b2865c45d08aa13027b2c52f05052eee1b68bba8a63120c7b2452d8a6214b42ef40ab815609126f0c0cf1bc1149e6fa8499211a01646b145258a4e14942ef50c3842e387285dc1a905ea05aa85ac58305bd429e0d782f1065941f60d782e3065939560518e54a09313c40ef8706a05f06cc85a4f3d835e3cf280dd01b0fbd3cf679e80bea00317c479845698bd63cc436286c70dee1b942b48f798b72143a378c4810d96147c378499789da026c4cb4f699ed22ef466e837d197d3da6861837f06f22ee24f3d0e3040f279c1068207180d3cd60998c729e530d8c3fb8f138942177a733cffb097517262e484c29ca70dc46634e4f994232942c98ca68dc70ff43714dc59da609c428187f69b833cac3a84ae78a6600ac712804d04e127ce25588cc84e7073c13949ef87ae2b9c1e849df835e0cb241ec1af0be63a44196464b89da098432587df8bd642ea390c42d063613c47bc82608dc713ac2f584ab0a1e1b8c37486ab0e411f2e79e80bc8f87041c09a476f839e118c22d8f128377102c0dd47218d3e34622e4c21d093612ea10ac4ab0ae106ee7278081011a0e940dd842f170a110c79a85c30b8217241cd8e53042a0d143b787211f5e013c8248de88e430d14040808d0ede353c877872100a603ea3b7c46320f908562e18efd042a1dba3dfc91913360bc44db476f8ede1efc22d802708da0f142a483ce8f7f02040468d4f1be11dbe22c846b0a923da2390c081219604da10ac5c31dfa17242e285c10bc202440448081011a08543df806900ba1c843b781a505c240046a7871b0f0e1f0c75647218f961c823ebc54f07fa40ba3e1c181013a1f0c343c68701811f0e3e187c11b811efe2f085c30b8217142e48efd042a01a40cd80b50a661efc3e5c21b18e51efe09c80fb1fe631ca390c19302de04e210ac069042a02540ca80b50a6640943df872105c205f407a80fb0eda0bc43ef47219d5a429c39047bf93ea27ac49789ed13e627dc4f789df085a13ac2a7857706323ca46e247219d5a20f441a8841102613642758e66842b08541708173200206946a787210f961efc3eb8e85813a3d5a10ac2150edf35d40be421580d2064c0a6814902de04e410a8e7d047e2f7c3b6c76d0ede00aa727c089074a06ec2058b850736130c8798c731d0a01747274e8581fa3a12879c089011a43ac07e90eea1e3117c84650ef9e923fbc09b50e39946438c60a4e4f918626ac1b089b3104a027427585eb095a393c05d50ed91a2017c4184f53922a3d4c49350eb809e01c2874ccc106fa2efa85ec3051dcd41362e685c10a2d3c462f590bc9d5f044c77f8d6b208e413273dcf8d04b10b0e2f781b31b4e0ffc757425f820e0aaa0bfc2e3045617cc276817f04be06040c18f1082ff19346df865d0cc60b0c0bf8e7a9b6712dc25c8db2a1cf112c58b4e678be6399c19450e5890a03ce0688f6681db03cc00280eca19702440448d649f7b085c2614cf18be23ef2519c0d1019e33c246dc84b11ce0bb446d4895946628ec20f8894a183338c665836f198109f606e827c9cf306cc73c4c4f890a313a1dec555077927f62f589fc9d9b13c47664fff80663ffa2b9c5550ae53ea62ae8fa8a08f12948234c999946325c1b78c989433430482e49e798c207fc61248d391a6279c15982b513bd23ee47d90ca93cf279c15789f49113287c50c841d1111438e1018c56a1c3136c6bd8348a1bf158c2b2856719d543761018c62a1b7084c32286669fc3013c7f050d9984233741018c5c882f064c20b46bb8d7619d24f4ccb3182e080c62c49e393c60abc15a89e88c67127c0fa422d899a18cc11648d391ba23cc15888d2981330245da50d79c1a23ba7c4c8dd0e1a23ba4fdcce91786083c613497193f625c24ffc8dd114e0bbc426450d8a1a39ea4f1c9ff0566278a76ec8e111ae0ac447f4e0f836606b44254d319946325c1be8bb498df0df41b88d308a1b39bc2864c5180e63e22618c1d104b130366a78e1e979312046284baf80663eb25d4c20b17512e9e1268c6e973b3e5c76e8fda973330345d58ba71732081c5ce4bab975608340ff8bae97572eac5e44c0d98120844102820b181930266338c09041230c2633c20f0402) (q (ReplayFast.packedGroup 6 0x6b453184390f1e1b0436784ed073a1e7a1a3c3470af215dc3c18e9f0f291d0e27684f10f3e0e8c3c74461868a0d1c2a785510eb50b76230802508ce1d0c04382430f0e0b8423580290ece0bac17a87830e66053416e82d70b820a1415c8b268e870bc43b3446188d611642a4834708c200942338743010e090c509812907a911863a1878708c20d14795878a8ebf03f43af446188b211842608ec109751d0e23584590a9230dc3a191651889311e1e7812b07a931163e7879b0e661084706474388d611642a48347188a02a43a14c458f9e38343cd4c37868e102c1e74c2b89da3c425d1c06f1c3d298e278907e8fdf06b4352456d880e1fba290c5210a7215b2509c7cf0f7a007a3e7c3f70fde1f3c1a383f7079e11ac22c81c10c8615224e3cf5518291fee2f9850e8fe30ae41424169835605140b44315862a0c6c043877a8fdf0d141a3916c8f7b30dc61041998332177a3adc77f1e361e423acc039090a3e547e64749984207fc62e440d890a34b21dccd0b06de344219cc42b08520ee200fccbf002e007c19c874900e207f41a3840d0ea63122206c017003e0ce43a4807103fa10343a98c46881b005c3c5801f06721d2403881fd19b610343a9c48514c5103600f8017067201c41a28c4506de312c10c840d068e0f4419c812701fa0f3c235802908b200947848c4d07123f346158287050a34ac2e185cb1e7615220f1c2850516078a3a4c78b06721164230806f09820d1463944bfa2be3dc221dcd7108250d2e018847f033a075a19cc34521a22ef419c81fd197e00cc664834b1b1d0ce622c87531842434c1078c5d1c3a3372199cd87069d011e2498046838707947718e1904620a1a0dbc1b11bae10ea054c0fd07a9021e25f8087036e1e1c235802903863afc14380a9003e11843a6833303f2406413885c504ae371a199c9872276171412b8e948387070c76082bd00de3fcc11341c386723a5405482710eb2070c00f846103f20ae43a682c506651d0e3a1875b0e910ce605481c30bb20c8c2e28df30eb20ce43f782cb01ae1ef23f7c5c51be602a4191801f08c209ac81b826f1f361d323dec46b08b215243afc34707a91d660e1802508ce0c44122914f067106de04384bf0f0e459c6e782fb004a119c74582451d2a17640548e7d0bf637cc0e18323005211840ad81a5130e2e8a043c4bf0f0e11ac0148459004a119c1a38dd1010e06dc1428759048a152474a85c50f7a38aa0dbcdd108d611641a382b70a921ef40548025010e3cbc0db801f08ce118419c83330b8a3e6c74a82450eb30be48b14755853a07e23a6c1bf0572041c8a982a68c0317ec6f244bf8e361e1c25f8dd10c020af43f746018fde4594191846b003e009423384610c0213e42ff81811a9209142c780ab1a8207e414e8e3c8c0341f43008303138d18068b2907d0e9a0eac235802508ce005c6ea82f9207a163c300474d868e1d643af87550e9a136466b8cd9081a33923f7c1b9066611ac22c83470a921ef60bd83d48f6b06e418386d68eb71fc43fd44bf8f0e009400b80930e661ed425f907d0756116423085ff1ef112fe012801701261ccc3da8ebf08d600a400f845908ce11841a28dd5074a095c1828071097e35b40ad858f0c021d643a9875b0ebd1ed67598ebf0f361fbc3da90bd0f791ed66c286c30c4e284c7968a730f691fbe3a387ef083a1e9c8b387948fdf1fbc509c2e122751fbe0a181a91426189c361843b0bc2261a3adc755083e348c3ad4601803e11642308017085e0cec0e2860100e212fc5d681f917461fba6b6c3471dea104c0ca85cd1a811fc620e87f0938f37541d547ef853a35b23dac7b502823bd23a3c9c71b091d0e3a1841f08421fba3a1c74708361d0a8b6c10907dd45ae114865ea2d31b1c6a989d49e230ffc7885167868e3e9283ec503068a02cc1cc4f3384563b5a6d4c5f51e6636a483e5165829e3bd276bc9d51dae14422d7c0b30b5d458e69e8e2aa2c306d478c515f85e63dba7b8cf711edd45760df85ff057236c28adc39d0949456609990d8a2af0ae470c4e21835a1074710468987fe12c43445155880e37a2835d08f20d5454e2e18db08c6f115431b51519e060cc42ef4d25a0be03946b54c4f877e0f42620cd25189e31042398c3e9bdf0c0c6f7514f8b8a3a52883c1d1009e0d1401d9106846b119411a514d80f209628a5cd811af1452605482708d3b02741fc8e750d3a40028a3c1ad083a10ea8a2c2b312f5418e0d89062a287041c8284e399c7203b282fc55d20bd43fe0df87c28b1708e42c582de846b08d430f46438bf2110a0f0cf9d0c860782341d0ff0d05450622f8457097544fe0fc8d5900a2350289ec1e504e11a1e0d782ef0d0d3a5e74b80ba842b153c1fe8214a2770af47a24ea585ca3a92890c14305da05aa857d0af1af143de01b8b149d4f06fc7534969886625a27bcc4c11c5d0f0622f8457098106060dc912082a7054c1e08414818300f487b40bb81760604060459b8bd6199c33486f70dca3de42b844d78a76135c2cd49dd8bd2051420f89dc866b17fc19a4ddd8b063772879c30521e544e62528efe80c311dc1be80608a0302a480c8d41034a14048285089847e01ec8444da7856a369a89bc1ff04022ed25d4cba918ad398e27685f11cc6400276cc1a91db144d6231845b09752f2623b8bc8a267) (ReplayFast.packedGroup 6 0x1934750865d1e2e1fb2345c2730e360b842fa8eb08b3f1c6c17082730f821f2418083090f561dac11585110c9a3a8432e8f150f89167638d82e11d6209ca28dc71b05c209cc28d87c70bd23ac228dc2730e360b842f38eb103621f0428d87ab08d61f148b48f368a370b042c8871b01220c32248c5fd0f39072e13984f1085a1cc40d487a50e360b8418d8313061e1e1412482c108d617a473487930cd6198c3328577083e167c345869f1b7e1b3c377859d08f6397476685110922146c0e545fd8bfa396a62ac1bb0e5131360dd87c68e231c443db4c498a7e04da02bc0571fbd15b60a6856c988b0774700849b21cd30de058802a86570ac41954c31829e1d72606c3bb1ac23c1a5f0c1451c922f845f34be38362389a5e9c3ed1dfe15541424bc9800200240774bab88c6126c24c805b00552ea6053802a964f257c4cd899d12f6154c4cf4ae7880e36da56ad0af094a3ea2531c46f0e1212ea529c4050886062c783461d8c3a1f7a24ec49d1e250f0e1e1852b01cd005e00b8ef6846b005c11a40c1802e03022c2c0170b09285e00b910e9427005c7e74157802e055a4eec01715cd21c600b8870924b005c6d9480b802e4322404c017181908de00b823689f7005c27d47fb802e3d423fac017124908ce00b8232814b005c05247f1802e3d3a07dc01701f51fa600b8f0a8fcb005c6d247d9802e347a3e8c0171b951f3600b8e768efb005c6fb4769802e386a30fc0170c3d1c4e00b8d508a7f005c6a74111802e0442015c017005511be00b846e8a7712ac7a545318b26137a0e6c1cd039e2eb44f38531024e1f32298c1cf175a279c0938bf0839b073c5d689e722b214ec13981d30a62077c29f8035040632440e68cea8a7f074c6128c131c6230a2298c27303a6073c0e88c0718c231546298c65006a147c067853f0ac214c4376822b202514ee0e78bad13ce07f438d827303a21c4c099808721b214ec6078c0703be1df415f82fb060a1ea411587688efb074c0e7905f0ef914ee0e789e7175a049c0e9853b08fe1f443f28c550fb22fc23f2c1cf13ce2eb409381d304061f3464887d9806a37823e8c1cf03a231fc126820318a51f365f68203180114c628f85308efb1df43ec87d107f61f323bec77d07fe0fe43f4477d8fea0ff43f24199896240ca0cbc197033110e622b877c80cf019c21c47dd89da1fea00fc551003d12fe19284be8faf0bcc4ee42158bd608523e9c5810b491f3e0d790ee8ee31dc45d5477997c61de23b9c0790ee51ed61fc85528f4f17d4856479f94a62a9a3cdc4f922791e562c084188f2312145e4478f857243fa3c5c47922011e1e082905c8f0706bc85c438f80f20e3a3bfc01704b609cc712477d88be1f4a3bdc2ad21bd1de62678d7e8ee741bc839422f87f2298a0e5c1cb045d1dc61058c66893f127c697435586aa301c60a820517351d9e23e84da898b08ac3b14147828e13123afc2b106c11c6e38d875e8c5b179c316475f98621d8a3aec1b51df11cd639a872583a6073c8ab42738ef2073c0e8901904e514262e2850888db073c5d643dd87ba1c92139c77904e611b41d581cf03a2365a3add0b506151d3e2f490a68e87027479e43e3835e17cc1f14733856a12b423042738166140c139439187221dca236c7790a6607440e7826b031a1cca1c8c46d08b611a423187710ed20e4484047338b8a395a38dc1d117bd0b660e981d105fe0b620b4c41f02d11c4e236845b0a911c0e1828c3088d7056423546d78bda408a323c80d10120fec405460989360864701458d87ca3b4a2bdca23110e107c50b456d860205f229dcc0319d2318c6138c930a43080c6b344ef8eba1cac02f87dc85db0bb44d4446b83a607442c682de88cf005c0cd80ad016204f4060813888c317cc7dc445988b22f2c1bb8d0488b30dc41b78bd28873079c05343e39d2242e21f0c481069d0e8e2fa902e871f095c7814355a26e2ea21a3c0330c110d1629d85390c8d00a63388d72804b160c17f8e10802f0d842b680170f21007e25882b32141005e00f80870f3600a40128017068a0924049801f0f9e17b43c583471e621b3433686c50dee06c41a2875f0a6e038c7a582ad09561ed43c38da91dda1e0c3cf82e105cd0d1e014871a868b00a438d801f0f16459c1a280910ecd0d1639987cf0bda3cc43638d530d8a1bdc35581b1068a2b543ca43458a9e1f3c17085ad017a02ec29b81851e960ddc1f140298052007c3cd80878bf2396a014c78b00521f3c2f690ad0d821a5c36286ab010e1dec83e878f1a3213ac1d4879e810f06cc2f687cf0e86298c3c783a31e221e7a014c5ed037a153c00f91670f9e021c3c38e8b00520d146e887950e661e0c3bd87430af500a6235802908ce0bec80f87f10dad0d1618b831b0ef90c562fd8df285cf17dc76a42dd86de2fe20e1cc71182a0934652401f8f4e1f3c16e8249003e11ac22c854900520d842f1856d08161e443cd878b08721dec83e80870f1e06cc21e86c50d563b1c3bf82e7055a0ad40e1874e85cf41f43c78355010e06cc3e785e3087a1b0434b86c50d561f5c0c2838f1d8e1dfc230842b068e0c5436784ef07c21b3433686f70e2609241a2870301c6409c29082e70a7612c43c1822f0e9e08c415d8c86887309242b6879108561f3c00f878b08161e6c1a384610bc60c543af87330842))) (q (q (ReplayFast.packedGroup 6 0x19ec31286710c0e00e419e81c7085e10942188d9506b63f045208a4514d6112c06883df02ba057c0b0800d0c0a1bdc2b787028a3310d40f18b1722522b6c28c8b670266182a28cc485069219ec31283f70a32049c305cfc114c91466219843113de2a4c0668fe6886b078c58b9129086a2c041b68b06886b2c040f18b17162204cc894843515b60dc45274435962204cc21a859c889729146b78a6a886b080452b41e38e1603a40e4844b03c610d41e88fc30c16080c76f443583c6072422582030266146458041e38e1611e40e4844b04061c441e381330a42078c0798b4e83c711e422582031fca10cc21a836f20b60df43388a6514b219041b2852b0082006c0f1471188f2184c51b8433086a2d4c5a3837f1f5e2982385c1c9094e2a0c1e6844b040610bc2198b1111f6049c11047039faa286a376c41b109d1b3e01b8e388c172acc2908b208a333cfc52b44f194de293c53583db1b29124e21784310af61c2c20e841b11191146217843507550d0e48f89210836249a19fc3c1078907261a18433086a072419f911116e90cfe0e48343067e10cc21a9111168d0cfe0e48343086610d419f859322222dc219fcaab0906416c33b86dd03920d0c19f8c47086610d47e1911116450cfe2418c6a83932aac0e484f10c16120c19f812b151e0f5482d8fc30d9e147c543433f867e141428c845109262bbc56c80390721114624181c70d9e416c5ad85410dda11442648b4a8d9f120c7e3460b83922aac19f81c715e22a8c5ca8b5d092634a482d86710256141428c860a89e3072436784f115451b3e0e48593154213c609584f08d2f2d742c98b5a89e32aac19f81c70a0a14642788d290b262bc45ae849320b619c4305c45109922e02278caab15de2e545ad84830c2608040938a7687f313c42178433144e28c41fc8a3c89e310cc278851d87fe0fec50a44f1885e10cc51783fd144507263058aa515762b3427881c915961b3c34b44f18a3a147c2788abe8d9f10cc21a848b09260d8c55b469786821a5c566847b08a21bb4387469789922aea305c60b08fe120c5ca460b963a2b4401a80e9068610cc21883d707aa182c0fe8201078204cc1e28a610d170334326460b87aa3f0c30981d916ba2d6c590863b0b26147c30541d584a2075431d86390dba1b642a0844f1aad13c67e18aac86870d0c58b84f115562c041018612881b18fc206465d88ee4022326d0f71ae5167e0cf8191027916767c9840c8a370064038450587ae3ecc1e744f188ea11e456644918fb2005a1eecf35193102c605680b10fd10e4624085931f8e1c0216ccbd3021a0fba0a3c48715c9008e436841f1395005638c81470e36008c00a82d90f4a0e443c2830701250e462ce85ef06c10b660a387a509e21e7438d830505b21e120a3c147073a0e6c38c85910a0a06c40d781a907ba0e4424845058f3a1e6413984ed0f123c441b044f1873a051a277c6c71aa63532262c1d3039e0aec70c4491836231321eec1b103521d121c8c3910fe508be0d880bc8373107c5f04147828e06e421b8fd684570eec1f741cb8362026c755414784e606e438d82e1045e026c0a3822b1eae1f1a0a3c147039606e411583918e3609cc3fc874506060be438887748457072c0dd8730828f09cc117809b0372072c12d85070a0a1c6c1708391063a0c1c18282fb0bf61d1439e872f0e6e10bc0a3822b0e82374c2c086510bbe2e14209869f07ce1cfc73a873a872309cc117809b03721c6c17083911eae1f021c8c22f0372072c38d82e107221ce441e873a87231644139809b03721c6c1708f570b3d08be0e58c550e29072e38c81b9039608bc16c849104e6026c276801d08c60f741b384c50eea2e141fb87251d720e42262c1a904e6026c76c88cf0f6e1ebc30b86971cea36ec3d8449184e61dac76c87aa87bb06a4139809b017a185c6df8dd304e60f7411587ac87bb009c00e8023002a1db2117c71b045e0c140dc82d9010e1f1a16cc27301361c6c1708f56845f06e411782d91d661e6216cc50705b241543ab42d9a2660732117c1cb02ba0c3c38d41cb8372072c117827301361c6c1708f5705b21fe482a87c885b31c6c17d8784845f057438d8023002a1cac17f809283971c642c8815d04e606e4276809b1b9a1d8c38d82f703961e320dcc49103720f7438c822f0f321c6c34582d905ee1e0216cc7c10f560b640e5446b8c4e42ea1eec719045e06e43ce8273013613140d884ef0e0602f430b8dbf07ba0c94139873d08d6412439a44ef898a1a2c3c244c589221e62235c7391d821cb21eecdb50f4908be01181b9002a024a0dcc79d09221c6c13983dd06060be418381b90e561ddc3dd87e30ff208ac0d885110ca2186c6d58ec109dd06e61ee8491004609cc12d801d016a1c643cc871b05f20c0c0dc831d03a6073c23587af045e1ec482f87a909e213142a887b889e315dc3d9814f0da908be38d82f9060611ac3d785e704e606c411787ac898b09cc27885e7084e0c6c367861713a911ae3c6827308d61944262851088d7186c4ea43dd89221c6c17082730a361c8c394871f085a13c42fa90b31dda393433586630d3e3b34326872b08361c9c0a7846b082a1c741dd83dd1eb5193638d827306020c24750871d0e2e39e4393451b8e3609cc28d859f0d161fe43f0830106121edc3ba822b0a22) (ReplayFast.packedGroup 6 0xbd44fb43e987d20d923c6c12d023614123c4c12d023606923c2c39f06c91e06097811d03491dde43881a48eeb164c2cc8cb68e8b0284141810b0e891db64dd886d13a613ac73f476b8a7e360a3b1c9130ebe245a2c2c58508251d5e08180e68e93102c1d547458552125c25d474198ee333a39fcc2318fa0934672473d8906401239dc8a911561ed444f47398db214c239bcd890a611cd608883ee88031ac420047318bfe3a9a32bc5510cad1cbe41b883b07f620fa396c43305091c5638a880e8e57436c19742d585aa091a394c58102b51c9e1d284c28e4b07241b047239b0216d47d841c983920ffc1fe89c28e3f25444a2893d07f6250238ec4210836221238cc15502a200aa38bcbcf06e2342a38ac9211226007c48c471189da1f7a32bc1df0566195a385c18d1d451c26190810703491a262f681b100be1a22365ca170b651a5e2038efe8c47015402881a4838f0df40e34613890a38b2308c4811c75182e3658ddf07c116a62c182fb0b51182603e81a48c0b30a4675820f1789177e6748cc506fa0dbc5e18fe1199d015e45e836105622302006c00d00ad1276006849c8bbb003453145d9801a3d922eac00d20d5173e00691608b8f00348a8459f801a3e82297c00d2111140600685008a5b003489142d3801a0b4a292c00d1f6d14660068e668a0b003484744f1801a14b2249c00d0a49122e0068f2888e3003469c4457801a39b2228c00d1ae9112e0068ffa886b00346c64433801a14ba218c00d1e3110be00687e481bf003406f4425801a1f321fcc00d1bd90f7e0068d6487b7003438443b5801a38021b5c00d1b410d760068d7686b700346ae40d7801a035a06ac00d01a90d2600685de834b00340d2433f9e4e302a146c00d00ae0d9a13ac04d04321b820f1c2f3076907264d883fb1359071e1078ede83470514710419f806208047a0400d801a2c4a0afc2171f4d003600681c71556057c58b81a321ce080c0cf8d67163e11e421884331f6203cc59b419f838e00342ea819f02be068c87381dd05522aac54183cb0d0a2cb459b8b1f0eb22cca0e3c15f0346439c58b8aab0406072454183cd038e159c1b041c9801a17540cf815f0346439c0ee82a9162e2aac1018479200a3d9c31e80cd0c4635a4592852b0691068e0af8b17155609d410684790c263e2c5ae419186fa3b7a0b0c0cf01dd008e0118421083621aa0afcb0102be06441e681610392068c0f1835b06e2292a0e4c4850c2609d41058a570347057c094819182c2068c1ea8b010322072401b8fc3051a2ca419f8351090a2b3219fc0cf16290a367e18433086212045b5864d019a0f1422f8457098207f43098aac8393067c00685d51f860a9c3048a8b15462a1c53f8481051a072482d8a7a839310cc21886710c821954023827703fa033419f4191833e00340c881348347068c0e48a8f006a2aca0e4c037007229ea0d1c1a31566068c547815f078e2d3c068800d165a38247f38ffd0c422b6431d81ff218e2d6a0d1c1a3090a416c309867b0c4a07f40af8487078e00340cf85d51c3a0f0415481c906933f9c06682851649068e0af83c7157e29ec06880ef0c4219dc0d141c9951607fc53f41a386a21c042428aca82c344a455b9129168e1214309800d02be44a4597819f0866175421881ff04162b6c5328ffd0c120a9c0948fbe82bf068c13a815f15861d240e3415fa2522c1c0b083a9002a171c2ec8275001a06440cf81391b6217540d182a902be173c1a485a50a8a072446984b70efa11bc03c84d2869300340c8819f027203f4217843308623c7401183f883930f2c34281c884eb003457d416182c2130c0378450839310cc1b68ad916422d3c14683db1301071e2ce8b52834700340cf819116c6057c70e4161801a167a0afc487069100360af8feb0019057e0b0800d0b9e067c2e381c9024e057c13a8b17038e37c40d1435b81fa124a1a4c4570a0909d6006821702be05841e0850483c7173c2e385a48393058400681dd0b9e171c21784310392439c0f185a51ddd078e0068161039228dc58b41c987ae121c86141c786e60ddc5374161826605820d1c5a50925058600681dd02c22c5c1b581a3038e0584006815f1fd203a41ea8fc315ee2c5c23b8b1d069219dc36e867b0c4a147c365854102ba164424941c782c22c5c00681dd06d6068c530804515662c5c10780311b261b9a0d1c37706de29820b0c00d02be07742ec85cf0346171c2178433086204cc10b849b1f7a04ac70e83c1219611c474983d51f860f14066801b03f207dc1d4828b1dde35040b081c70d2e43b453041c79706416c12486710cf62dec32a862505823f9c13a8a8682c33f6452583711565057e0ee85dd0b9e171c62290e7042e3a02006caab0392078c58b9129086a00340af8161079a0f1c5478ad9168e29845a7803501a208046c786110c423f9a0b0c161001a2d4a0afc15f02c3003421a81e3162e44a40e483f702c20fdc0cf842f0866064421881371be20f2c5a78b4707b6283c508841d1105003621a81c903c62c5c243819f032212141a480390ce219ec30386150a3200341fb8161026e0f2c27880451b1e3f040fe8ae109820f6c245835c82c310cc218821b024e130c4f7801300360ea4038400d801a057e0998b10801b146421a81c903c60ab45888537079a0f1c56884850692)) (q (ReplayFast.packedGroup 6 0x150c224853c98ab19a43728c5497cb082c5f24c6187963a7a62fc6230dc10fb66b58d4b07da0fbc251905098ab136428549cb81ba0a1a2f3c5e71fa506e643689cb134606e44eb4aab9556318a626c5a10895312e3078c4782f205cc0d24c458ba62542070c4531c69037606e80e0985f172c7fa4c1b8e460f524dfc9b7131a197c43248e3937e238a4a1c8a7128a12b44a14c0b91820e8c4654c0793620e8c4cd4be18b6a36024f9c36113e6230c25689b293e712c44f94bd39eaa32a25d2c2f505de26a2501ca0319f20db467d4a0386e60de467b49bf89622e9450148e3974a238a2dbc5b7137d2b6656c892e979f013c1c94bc7a1ba309a5c0cc5f19c6080c611477b9702330a2b1c77b0ac6328c2b08ca6976307c41194ba5895e12ac4724b95982e2e746544b8198b6080c60c4b758a76304a467c51f1825224612b88ce88e310dc448427584ea11c202acf8300a92b3e0188ace96e30bbc7564a15820e4212233c18d08cd1fe650a90788c17098c3fc453b806e182a299c5eb0a75005e2998016846b115411a443988ca10e23f8cb5d0fe1187e5ae861e965b2cb457c49dd8bd627725b3c1ad1b312d8e2c48e8c8b5317ec2d44b5da0da00521dac1dd0769171e2158ef08a030c742e343238646140226bc5eb1cc90d062f584d6845b0d041164b5b8aba3aba11bc1d3046d2d4e64b8b9d182929865308cae969f216c49c4b4b816a0692517c3a9002a28ba495c8d3038624ac453451b8022146a5a3c3ff12312cde4eb89a305e621b2522c4bf14892cce3e983cb08252cbe2898515032d0a9615382a50e2529167ac89f6854729140e782a289e313c41f840e181c2069252ecb0d14ba2bf2596c18f03fe2a9a43ac84d11ea0bcc46e42b390fe0acc43a4b2980ae2c96465902b11812c8e4d1898306c242fc4364b2193463d7c4c948d58356428c5f5854f11a929761bd8a5c83df07bc11042ed85da262a58fc46509a2298c1a4411182220fc2517c769145d059e1b085ed07fe059c4324b1d977e317c1008c22963321944cd82f3136d236e25f88da8daf385c36b4b17924a0d222acc55906912b864938ae1122d2c5682c828095a32b444904b138bee16aa42cc85912692c464a083a3125d2c1e27c8632925724ac486912d125d2c065f6820317e10b1e163831095f7305c5c18ca895ef32fc5c18c208e430b2429240a38aa2178c05181df0af21c82579c31319292bc60d5832e85a71c243e482d295df0ad41b0485b90b60bcc4ad4ae185e621524aac3a312a92b6e2e685aa90b321644ab4ad9928e0bcc42b43298bde0ca24c0c5cb13011fd60a887f495a3245c4938e2310a91d6e3ad831295770c7c55d4acd985e33f41078bc69587424c5614acb83ba07d41dac18f07692b0e74e8768943b3fbc50e494f92420e8c48b436b88ba11942af836a929324b44a78553129128768238f3906c522366828bcb041231a22bdc57b0e3a223420e8a1c957f23d4477842110992aee38c8780956f218c178887295670ba44314a1585c60bbc430433f867e3c8a086c10d14291d6664b8c9b1942322c64e8759182904fe09f8bb89093214c42482b110952ab66428c2d049a33d2555ce8f180d2846508880a954b11f42c990e0849732241258cf481ab14fc01580d502712a8e46e90b311dd2a8646e83a311dd2a4e4d88e0d1335240664a8c1504a2329245ecca906f62eda3dac8c7117a22dc46587b51189239e48090b311cd0fa600683e903492a3e6838bd506fa3452545d13920bd2a1e62582111749015e02b8361056a4512541c4071e9129fe1be8bc294f732cc5db8a7786fa32a2537cd35198929ae3a08ccd1a6a0dc45d84a6595e62c641268aa694c7125c2af4a6199be09446104a599736306c1b88c1894af309460d836f18310b7660082dd17f5293e23b84731989292e01b8bec948b1f241534a41837e3f7251dc497093614b41c78d9689c7066c2718270946f01f481a423d847a0b143e482aa88e306fc18e8da31bc611c2518c4070abe1f8e24987e2945f134c2374a1f88e2087250dc7d11bf928561df83ee942300fc09d49dd8bda178c51d4809810a01fc4044519890e168428c489b890e124c2a44471893611c2448c89b0842106c44849d58932438a2c3c31f06920dac2c3498189a6285a4b4cd5b0e1d25462e5895090f7108443d48a989a222a24a8c4d30f9124f62fb8516919f357c03c82f9047d22a61668240913f452c6b5427d84fa0b7a442c00d06d121e631181f290d720dc282815a909f0ed423847f99f0606343fc4837819603140d247f9a0ce117423847f38b960b2415347ed80a207e23d6c0190f591f9646e902b11dd0b666cd82d88b0f161c23747ad801e1eb22acc9690ab211ba3f1c4f107a91f8674a85c51be51f36191849d1b851f262ad855708dd09ce12d8273064608ec165853f03491f1e165815a8f8b17ac2f68a1e8f33096c139826304761e623e0c2cb06151eee1ce83668f7324942d547b780f602d23d9c7b31a0a0dcc67f47b386da0de468647a5823204940d2445988b21e9467f47b180ee024a3aac4a30ea91ebe0fc88710e2606923d6c01b13b91eae0ca818d02f91e4e3d5879310f11eae17882ef11191ea647088e507f6237a02ac0791dd201e41ef817500aa10ba3d2cd0d06fa2f323cec1b50da91e6629f85ce8f27) (ReplayFast.packedGroup 6 0x17641348b148ddb1bb451e4bd1835a10f25dfcef307552d2e60c8cc3041e2ee2522ca4517292ca60d6886285cb26344cd82e510c92b6611082bb1f0928063e4825e920b188c14d8b4a8c3f397c252861f21e209aa481ce5f075514ee5cb8bb9176614ec5e248f18efe350246dcc2319c6083c5df4633863a0c7c17641f3a08e07cc319805107310bb625f82ed1edd02b60568c3684bf097c15f48998f22120c23c8d2690fb2f44681837d1a2521de78f89048a17142c85c4859895a36b2425cd47050a040c09b450b9cde142a2acc5cb0ba6175c2ac484981fa37f2394cbe5114107d60ee818f03ea07cc43c83b50032006c39444b397ba31bc68e83771a4d123e22784da855f0abc42442b38086123c25942af85660ad4157887686ff21641bf8a0105ea21f21bfc2f105de22620b6c16d044a29047a38d2b00ae05b4112837f074a29041fb890282db05b407e816d0752005450d47d786c2268c158898282db08740b64237880e298a0b6cad914820f0411b87d702da0bfc7e48e1900ae0d56124850711e105b63eb823705c20dfc520835501d20fdc20588cb11ce42cc0b6884a91570e541464875989a3a023ebc355046e0b841bf83f714821f5c1aa87c30382232c85988c08faf015c17083f708162c9211bc37f07ee2b64520823707920e943eb83cd0b591f5e865825906aa0f043eb82311f92236c70c8b288faf0d5473d8e9f0fad08de8658ad90a261c2c6b1823710ea125c21a8e7a90eb432c74080251cf508de3858d6321962b6443a8e19020e09644558f8d00b6023c11b48759482015c608837f07ee102c1aa90c510e930461bf840718212be66608bbf06e2332a56ccad914820ea457c8c61043a0dfc02b8119024a315a630cc6114820c4c18585831eea1454225821d1d02362a630cc6106aa08744504c618e16358c10e90cb1fc62f7a619cbb719520dc46554af9843a0dfc6198119024a2be262bc32115592be61d48af9155930ce10e837f06aa30546528bf5192e2ed462b847f21ca067c64e90c507ca30461ce9110981300340d2828d015a00aa56cc1b50752005456c47b98bee1ee246ec7c91a5521d646e8875157e435a3ebc8c111a2211c3eb88c8977b14fc6fe460980f618225d8c36112fa0ac44cd4baf802640a256cc0fd0fa204d2566c119155b14147744a4781b214923c9c79315b128d62c98766942f06bc85147b9875200543dc4a11924a362a481cc09120522be49d83a312ad2036168880c914b22bc1d188a4925732dc65a859319610676265819c920f01d41cc47678ece1c02481cd31154123c664b8bb5194a2ebc64d48e9a13e208a40ac8110746205226ec4cb09b91afe45086bf11a122ce2c1830a81f303e40b7800d00551d9e6bd87668ddb107c51a46bf85ea211a127c4210dd9092e125824f155912ce35f84b290a715142a3846e840b1c1c10280be86ff0e941bf44f193aa11bc50b84f0833b11fc0ce81da86ff04ec4598a41034e03fc07b885300ae23a4823837f21a21cda1bfc1a7027603fc07b8a4110a6015c474837e90a7069c124885291d313e45d8485390a62d4a459c8b31482327c02b873711564342459c8b318d2358c520837e91670d5442988c28cbf232c46888470cbe22fa38bc7171a0122ae1ce8684908b13e400b473798ce230a1bfc057225e1c9219dc47f0e6e075a0d3c37f108a0cfc45381a7067622944598aeb1bc631a40e087091156228c1fe82b1193d22b6257895890a72ed464b837b193d0dfe0d381c1027a04146348de30e1204ec523833b085e070c3de90d5108a234c1bf8c7e908b1c9c0d3480d89a2163a400c8f109b223d2342c4a51599159e06e828487bf23ec64f41a7827603f40d342df80fe28420d3c2df034e31f463541a785be3044170892b186604ec0d388af1166211445288010ac63a2420e830b18c222b20d3c2df002a04ec60882e1125631a461980e91bc60f7c02b8709034e159c47f88e510a620342fa8eed16e219ac0c190768acf2ef43de856718fd0f7e1ef81c285bf04ec60882e111d224ac61980e91bc606fc6d18db9027a36c408285fb05be31f434288af108a05b445a468591f61ef216fc1bf1b6217ec2e088a1002a240c2b1868506221fa403c82de920723fc4298903101a3af44834b338b022cca608cc3318222f7c4504c6b986637e408381091909304638d8bbd98d204ec63b83de91d30e7409d892b1866290407e83a91ed2229c47788f3100e23a442688dd0bda02745b849ff93fe2a8a4a8d16920c524ae2618c7118d23984495912f1a7e0ea400a813b1866027c6088d2b0ba6125c4a88369090e23ec8688bbc925731ac6388c331256321664288af1166229445188ab05620fec64f4c8580ae070a495cc7118d239846ac8c6b186604246db89d5036a24ac3dd8a6b21a222bc1ff88b298e331c42614c7d83a231de09d8df9007e01e429f4c71827631a41d483df83a200fc03c8f770a7e0f7a635c1bf22552ef662e8c2119c2327c5de80431e8531a60c68e46910b12644424c3398660cfa633caef133530ce09d84c306aa126c8a1813d031a06d4608c3a9013e015473086e097cb2bbc48b4acd9f520d8c7f784a105511eee1d4809f0f752a1e5668a87041a2f922b0c49b227d150e00c815b0c45093e12782511821092e1258c32880319dc2b084008a7b))))) (q (q (q (ReplayFast.packedGroup 6 0xc4476987a503ce3a7c165839f02a215ec39f87c482a329ac47c40cb999a2be42c98bc4810b06f40308ae705c20c4c0438085034e0fdc0374085837a018483d82df00c2019410e80f701fe41ec185831f014a1e940de87c1062605645738ed3010e03a417083a9010a2ec40e187c4810b29ac042406b8ebe2612032c0c90116018409d840b07ee382c38581bd0186019418e83a900d6130c19f8809073e07445ae875107d21cea061c407016f042409c406581160192037c3a909860cfc3f282af11a616a446c81ad1e5642cc61b88b918562392035c06107521dbc404406580c206f41d483130616021c18f80b700d601bc06180650f0209cc36a83de80cb02dc03780c300d601941858061037a0ea40c987c102aa04e4231845b097a015c0e1874a816f018470588e3101102163b18ace80ff059c0dc406181160314064807f05c206f41d4808501d204ac08b80ff01ee0e9c030839f057e0c741988c3b01ae02dc188904505960b3c21c857302a20f2c1f680ca82a312240a881cf0efe2b2a0a8c3a901972eb47b481a2816f0c7417d8b3301950186042812b057a0c4c03080b7061606f445880d702b21f040a083a7055a0b841cf8c570442019c25383a906c205443de83ff0ed90546490902d122d02de77e916d07963852033c9b1133626bc48c8865083a37fa030c085057a03fc0de88b101ae1f0407b83a7022e0ea41cf892900c244d410b8ba880c324a40fe80b70442073c015804100ce0c8c63f8a6f00c24352042c1bd010a2a0c0a88931037a04dc082860f04de0ea42618bad0fe902160de8a8302a2183c2cf811f057e021451b877908ba11942af8500810b02140de8a8302a20afc19883a90986183c2cf811f08160fdc1cf84390622122c23688a304de07d400d85431a821fec47648a3a0622eb405381570e76229c4778a0f0e7d1cee53588bb0e76228a245c3650916006c2c080ca88730cc415682cf02b20bec24583dd0af6236c39f8c7082a30af41858313037a05446f38439216a24c60e88085189123867b58c3715b1054615e830b063e167c0a8811f07ee0af4189808705c20ea404288e1039e44d411048e1875200ac1cf892900ce2382494ced3222208821efcf5d0986015c4f383de8aa72adc57043238ec6154a139c1bd0e1209cc19148b1863e0c2a456d00f128622c445648f39e4a32923a5c30b0e962aea476c7d32089068e479884d11da068c4774857937e26c23e2c857128a250449f81a38f8a068a46ac9a312420bbc43648c78e4a24b22a9c71f0aa5212e1b086a5135910e609b81070872212a400cb9f12e2229c4008c391a0e2f547e08c6c88db0af42368dc08fdf232c42387ef118d154e48c8929188623541d189310aa624ca4f0cf2b180d25265d687b491f3246c48e89130aa6242247bc53f0fd204e2471c1d103a61d6c38d489d9da6088a42dc85b05e20bbc44e48e1964e42cc42889b08e9707343a548df91f6302a2c4ce9f048a1624209476d8eda268a46bc4ab0b3523564a48c4290a30d844f089d28fcb21443f248bb917623e446b855311ed21464288e0f2056237c47288e30d49214647788ff10a2238447e84ab11a91ed63da88c293c312ac59147f593e631fc45045219842323c2908bfe849f232c12788d082ab05543fa47e793c21f9a507c8ed083a21324f0c3ff07f627824fcd09713f227d23f3ca2d1faa10743f349e19106107450746d78d4a40ac21e86d713c102b60cd80e7015930d62c38a46974b230472688ca920b367414c911490f70054389890505551f6e43d87da822300841df811085b33bfc16c4b7583ca3bca55bcba5156d223e2108c348e5b0054015888f01250a06140872c93c7278c60c8bf9163f3f4464649e39dbe278c61447ed9cc21fb41364acf922e1c7c518d02b124114b62ad852c93c73b7c5ba8bec9127224c1b0498186c21fac4b24897987e268a449c82b07f6209a031c00900c5223e43880e683ab16540ea486b8ab2223a35fc5c10d7d182e2418ace899f0654305423596ba08d2133c4cf04cd1f5600a83a90fa91ebe2e18a308e8b14ac3a24345839e1eba065c0cb10d50cf619e83448e43174c4c045c7899e2c7a28cc5a30a3108f60e8823c83ab11ec0ea43dd87ba3caa18cc3190b8d1afe2e687208b53278c76e42e98d7e16a4174453d8dba14f2376c6ed112e227420d88929887242c1d1890e9473249c42a8421124124b6568892d156d1bb63768421083a28e2496cba515a124a649483a312590ba642388a105d222fa559c7f913162acc48b426784ce419a3ecc1e51f511dfe3bf87d91a8115662e18558987f06c44114c2d985a2e746794a01838203720f9cd4b0b5e07ca44cc9911d6e267a13fc27f061d08ce0f382328f67280415f43b98f660ee4680445f9f32117c7cd479182ee05c41fc4603887e180a2edc5db073111d644c8791188611d461f4c359a06167461a42c985320b241a44c7198461d4c6604281863e0a02637c9f3219d2f166688e53178931ae198860298af187c7c24bbba1a2315c1bd8bba98c315448484c5797720dd465c4a1da0be2872626c3cf17ba0f12169c2d3057d187e72f861e986f371405780b306c930468748ce28c3f187c252845320a514266148c6504022f1207cc17501f109ae135850904d92f9602980b497bb42741eb4b159f1e) (q (ReplayFast.packedGroup 6 0x432c8ae81bf063a0ea428985210a76138c1888283048205740b9856114de4354133837b14d61ef424c811f0a85138e4e783a91d82290412283c11c820c74290853b0bfe06fc6a48baf0b6a0f5454183c4803f0d848ae89130752203c760801f114109161b08ec122ba0ea485e82451142203c489801f9232007c1d28920848b29044e790bd1d8245740df90cb05f6374418e83a90a2609042b080ab013e14ec1ce83a51bea29ac4b088251356263479989b08483090412284e30c111f061768afa8f4b1404468479f9b7e0972250c3f107de12841b347958f2a17b42f789f08f2b28842fa89f48f1f1f5c3c3cf61045d1e163d68d908eff087c1da8e328eeb33042ce8c228d6b245c3b18a3089fb15840b644718eda03f4092426f88e222520fdc1591169059e730826f0d6a07ea0acc92b02ce0562021cc59176e010c27e434786f60d1a27ecbb7196a32a40aa834788fa0d1a25ec4fd09791dbe6228eba8edb2a9c57e859d0f3e049c596475586c2262415889a8885f11bc0f688dc85d7012422840f1806e03c2171c2eb1352249c171899885d716447a982eb05e2262a133cc7b085e278a03dc07b04cd1d4600e80150fa1109600e8015084a202a3a6c08d0e591d2e02e80ba8e0b26d4382473b8bda0ffc02f8eda8daf06340cd81388d7703f43e8911c8d6b12dc113453d9ae614f433b469b84164392319c499222d17662618e1d02d9120e2418031041607622e6c01d21d517160ff90048b4f08642b3c04d0d6d0496092856681eb007407a8bae8acf0074566454382f222ac623453b8076413c28d80c708ad14860bd8123022e2ab2280c84705e62302270c2bf1e36360482f428180e20a02268ce970f0512f62bf8ec8896703d4805449d8bde15aa245c19502922eaa236c6bb06a1099e7818267069111a66548c171966071c5db4463824e0f5a22dc227034d110e3f48e9888733bcc293442f827e31ec29d86cf1b790fb64e58287004209fa1f4c2170ea90f7e46b8782879f19c41a843c98d6a39221d3c3fb20c50e7e1cf85f11d050e7e47e85eb11fd0cc67258f86864741c43ee418f831e0c4a09bc881026d0c8664b875318290c7e2e28ada862b3dac44e42f58f2a16d418842e99aaa02ea16fc3a910050b5600c80111b210b3e0bd803f00f2095c165c01d01250b1e1dd8a530886172c34d42af86920a642ec405584c60152151c59909c101c6009801b00e109fe02480b484fb32445d9820f182502b60ca80ac84e72fb4600820f172d07d662e852119b907360e6895283bf188c3aa41d5895e28fa0e8d0471439036606c8280839f2f5c684837d1a2d07368158936837b29fc66241b9848608fc268901c834716e4825419990b6281417a887e832f255449c418f84ae09fa0b3c5970eea33b20accce50b2a339a0a8c433101a0d2209bc5c50b9a169a08cccab19520db465740d7963237ec17240c59bea2eea053c49d06d102967958aa2811701f40cb84d105a9022650f822680cf288c85989f680cb169445985ac80c315440cc401d8112032404580650752130c0328061020e019c23181cf08d2116c00e81d3039a0a8c82f82ad06d202161ee88c280cf019c07b80ff00c206f40528709010a0ae43a68315058e4462042c06500ce06f4030810706420e7c1d385050fd2021402c8f2b014e1e1c19f83f713fd029e795812b1186433477f8724810b041c0538bad0d0a04ac7b488c280cf019403081bd020e04dc20583f70f860ab4541878f00ce021476989e0810b2eb44ff87851e55019e0de8107026e0fdc3e182ad0f1e019c02c89e080cf2eb4605406580c2041c0de83210a0a0aec5d184c50fd207ac10e40618192022c030871b037a019403382de80ff077c4c14067837a01940428f4900ce01841d4807f18763b9c71485c31dfa37a46a583cb175a0ba4400408580ce01941d483a7073e01fc61d808511861c9486640859776352c61b894880ff0afc033c3a7023207f4032806100ce175c57e8b0d1eee2a9c3928de9079616b4532863314ba3d52033c119022e03a415e80c5055a0194030871b037a0ea428280d70fd205041cf80850ae6054489889d508de121c2d683cf207e0eb403f815500cd01fe4968ab7147201fa0aac8bd195d05460fe822100b208ac8b683cb00ce2e845ed897103aa12ca042c2ad1252021208cc2bd00ca06f45418137020a23841d382ad010b2eec3928c0680df0e4c795406580ca0f34095840b080e0fdc03081bd07524464042806f00ae16b44964085879a0464095840b07ee1c6c113821d226207740c785ad0a0a1fa40f38fe317be1d8c568406580c21c6c40480650816101c04282ad075227cc4d88865035a212a042c0650816101c15683a9098627cc1b087ef175a352c795406580c21c6c404840b080e0fdc03081bd055a0af460382ad07ee0ea403284a71f7a021446383a902a10216032860f0752450425380c50ace0214559815186c221444fe902b16521b5a042c3a922621c6c80f91490ff616b2032c2211da63caa030c0c90116019403081bd010a0c740a8878718d204f46f181a7085e261c3f08315043a170413e831082a302140328061023205441d484c3063a20dc18a833f06220b2c3fa4151837a019407f8085063a046428283c908160fdc0308ae701ee03a417083a90ede0c5410e80a50fd2) (ReplayFast.packedGroup 6 0xf3e345802900662c6c24083ce91272c6c5b4846d16dd214658d8ac508da2b2235ccb1b153611b454f468b8d162c6a014cb1b00521a2e5ac8b5521f22d22014c02917222b1401c83e18d1a2df2014cb1b0d7200dc2368a75007600a45c683e116de1734564840183fa1672014cb1b006e11b400e84011726169c57680e90d162dbc43c860700511a2e58183d4880300ec58d803708da00542008851171a2dbc027811d025e1414345802a8d731ae48858b1b007211b454f8a7502522e3235ccb1b0d722a7c53a8ac9007210045c985a7024e2bb45a081ff83fe167235ccb1b220a11b435c80390cfa440c55c446d890211b2308c371008a361c3084885963612041a886770d7a1a348828b7c88db11b48824875885a10ac213836d08061ab435886070cee21d243fcb8d15322de401b868c90f710ac2138fff06f619ca346c68d220521e6216842b20ad0f8658d842b084e0db433983e090ef19c443acff106b110062158427080121461b783e1109f361c7c0440186f210041f0484b909629241088ac6909708341058a70906f0dbc7c04045885a10ac022837106b1171e22a84650b8e284a40fce8722391f2e0d787ca8bb716bc2ed480d803a0054036806904650d9600683648e9f31543a74809855a37ba400ccdd02662f02067c4a7019d1fde16282ae8c5311fc31481d68feb20944cd89b31d0a26aa3f7c855035606a440847ed904a26ac4cd8fbb13651f9641e88c48f1b14dc2d6460f8c1e1e32120c60f048113ce30784f28f13183c3c447e38c1e226a175c60f05d51096307842482cf183c0b347918c1e1e422a1c60f0a850fb630783ec855f183c15740a78c1e029a0a8c60f02a1022630780888593183c16447e18c1e30d23eec60f10f503e630780f88f93183c52344f18c1e13c2122c60f04891f163078c088f87183c62f47b58c1e272a3d7c60f1109037630780dc8b8f183c2e340d58c1e035228cc60f0a311e7630787e28f03183c3d7477b8c1e1e023bbc60f109d1db630788788e8b183c3ce46238c1e188a1a2c60f06890a36307828c801b183c00645dd8c1e17722eac60f0ba9167e307859e8a5f183c29745258c1e1492282c60f0a09124e307849288af183c22b46d58c1e1b52228c60f08a1112e307844a8867183c21940df8c1e037a1fcc60f07f10f6e30783da86b7183c1ad43498c1e0d220d2c60f03491cc630785f70b02112a20bcf070776105a38bc60f075200546c583db10a51afe02786b68c870d8448c892312361b8c48e41c5838a102c32146758336429229ac7171849068e78884ab034500460088021002d0a8e0f2823516ba13e429a82a309721f22119c60f036a1dda042c1c10109005e119801683c710840f145359e8e0a8e30785f7162e145a103c60f08960ed41124203840e033c6128c7f17061dea067cbad13ce033c620813321b21dec1bc86bf006e0d3c33a86d913d2081c1018bc71902132c1518b808407314c1018c0e819f183c5d6801d13ce1e3401d86bf0266436409680150ef631041bc8e131c6e1b3c06680cf02ba00ac78483f904922e7460f8c130a6a410238bc25119d11c16843895e85af0bb416b8552840f1c140fe8bad0d7e2e044f48163040e00743bd80711882441c1ee86ce8e0b095c5d681fd0deb007429dc60f0a751afe5d689e7024e2c0460046a58c1e007409784568caf007c15f464f8e2e193c1ba836d1795193e67f837b179918be48c899b05de219203fc60f00fd18b603481348c13217c4bd82f31311178e20f81450356276216bc23105ae065438245d78c1e28022e8c1fd1f462eb20cfc47f033d16fe00e83aa8b7b01a4036802a8b770074854457187ca44422a5c5f315e1148600e880281db189407644f38a2a144c44d44e390ee23d21dcd0eb0771098627682608967006c0098d908343082c7b3407b834201ea092c76d02490d763b6852083bf175c0ef41118026044218ec76d06b9040e08184b285f70bec6ee42c7880a0b1a18bc5d10d7d099e243874481f300fc07c42458b4621d20c0cf91162904063b68aac81471a1477f408588161df203fc6090485018682683a9002a17dc2d285451425007e00f807f0e6201848ae8ec1224e2c1c27b85ff1c5e2e143da872521b101fe8ae8ec1003e449c5838bad00c2007c89384f70fee290476082ad0109018600f912709e613d47a381bf07520054435840722aa3bf45e78a830796122200fc5ff073a007c0c08a4122ba09144e782f704ce01fc1d2831d037e04242828ec104ae15c46ac824906c2129c15683a9002a144c86583c10146018408083d717ba40fc09387e90b1e056c00683491742152c5c190a1027e232a080c40700ff45744e785ff1d822904122801f05ee060412b8571094e0b8415685fd06c20ea4271807f0b7616f40808991104e21a46da89c282030d8418b882b130621b44b281010352026c317814313250c5e35281ad03621ff203fc36118c20c5c215807e8ae313e451d87ec862f264443489c3062e15e40a1862c80ff0d842f1807f117e25e44c9895d07f6195a03fc3610bc6318418b85791eb616fc37a864f0ae223ec449898107f601fc38344e3875221cc4eb8831139206a435242679d820f0472040a3918626dc4be89ab131a028c4b040618ffa207c40180611055007e4e78ec11482007c12283c11c82))) (q (ReplayFast.packedGroup 6 0xc0400e81bb02f205cc5bd89030ed901160488dd1037600a61b087291242245c005c2c3123100265b18558800f1e4c1d48007144620ec4f885e91d5a02741ce8a08800f1e4c1d48865084221044fb85f51d5a02741ce8a0c800b121c249846e800705cc2a1400180062c3c00080450052121c24c84bb034200041d48015008a12640148487085a10a421383a5073a16145144001800200145a28003000200145b28029078e00040028b6d000e018c55a4005800e000c002800b00122e2c0318ac08013002c0028009000e00a406480d3167e2e1c34d83cd1539034e064800b000a001c031c20f06fa00cc214842b16120d34338867b0d42185403183b28193002c002800700522b1c55e80d5079a29e2005c0050012001c02e80030856002c5608ac7155e0f942c6837d04220322005c003000e0174004800b150e16343b840c9844623aa005c005000e000c01483c703222e2a002c029000a002c1e38b4c80172d5c0038ab1041e11e4079802906be0012004caff000e000c0048b8b038e2b02004c0290256002454e800b078e2e1a039c3950b3d002e563833121f50026095800703422c2406a8008800f000c0148073000e002c5368a490256290c7c386710d4243ec1e38a688017000c0998b0e800f01cc00180290852001c59c8a5b02522cc454483c716822cd41c490fa800f01cc19c8477000e29244258f93000629b40149005079a290a003c0730672000c0058ac1041a001c2068694800f000c003400b867201cc000800b15220ce4000807300162ad43c5863d0cf201cc32e8338801703241c58015007600a402790eb025200ac0fe80cd078e002c01b835701a5002e0648015007629e40058a9686af11dc7b3433980e6000c0008b8b16da29c4563804f019200ec24290eb025200541c581fd153a13340154073800a297c5588073025204cc34a8a8d165618fc3c58b568667058c36740d5a1fa0d32002cb510007000c06a8a5515fe0dec00240d5808a00ec57f85cd03fa1674554400380062bfc01b80d3882e2b22022c001160901060df8f4880072bfc014800307962a02001c00314f22a5401c868d153d0026014842908560d3433886410d420ecc06980cd150a426414582970665000e001800906f6010402280c914a90116022803914ce1a3453a4045802a00fc18e800b800210b4214842b1f0e19c433e86a10766002c06683850056013c5af404180022d84534801d009e0c7400a87e88013000c002c42b084e0022001c00307ee10ac2138ac7157a0014524803306f6100c214842b0d5a1ac43508677076211241a7400580022ad401f801d024e013c810831d002a04841ca80d4800700fc1fb8001000a000c55a804f0192049c18e8015024223da001c03906f211dc2158427000500161bc842b084e001452480098ce63f6a002c37908ee10ac2138033000719cc1a7400180020014246835317b2000c1e74005808a0004002842d085600ec19c800906da0dcc5c38a9d0192036c00a835706b2010418e802a86af0d5c0224373808a20dc1abc00906da000e001804480130114000848d17160dbc41b860700122b0219cc0450002123419c842317150ce6022842d0856109c1b68403067221d2022c001091a2d5c5a88373089a3e02000c48d00022d44039868f0cfe21e456b83e10b4e297a000c48d00021a04348800306da001e5c6910316f1000e3038671000e1a04348842d0852000c2238382800f401c5bf4001894e123421684290856011443c852306da0d641ab8007000211141a786710cfa0e1453385a715b9123601483c7091a00140148b4d06de0dc45c38a691ffa2e2456f88790d021a448818b76891b00140d08b77000a06845a68b89085a10ac23e9103000619f443b444d8d021a44039c07316b10e2e03a80770ef506861e38028801319c47ed4005801200140148b5103420d7e1e68a8c8343001406890fb0d521a8c312867f10f22b5c216842b03422d5c2468bc906bd068601484871ffa430c52f8b5916562ac423f81a080130014215842700121a8c33f86af10f22b5c201837506e6297c2d38b5680130014216842908560ecc1d8800b0012113c226835f0d021a441c58b4886673c1453e4005885a10a4215859706da18441d983b1000a0cca308c42d08561a8c353867f0cee0d5c1ac84451fe1165e2cb86710c0e1a840228879106e43ec3084597885210ac2cb83b30762001422483508b2f1a8c33f804510f2165c41b86118a4620dc43c80290c2244347fe812914f918460228a43079a00a22cbc6a30cfe21e402286a90c7e00a4211859714e229342438e1d14ea07f423e90051491165e01b84230d4619fc43c86a90c7e165c574804d158e1adc24281fd2009165e43c85a70e022bb2291ca6d15c6169c5c54333801211241998358882f1a3455c42c7858e170c2e08416896b121c28a846d889613021e7cf81079e29c219cc44522361ab2069c52301a60ce2211c36f109e12d21f0c42b084e0dd434183cf885a10ac87a4073a2062d22014c68b005200cc00e83cf10a22c6c24083510cf618fc241807307c22e42039cb1b09020d4433b86bd0ce219f4214842708da108c5bf8b410b2e01cc5a18af504ae0d721e7c68b005200cc58d86b9079e21ec30886a1112644244428d7310fe2e2433d858d0c7e2bb456482010e79) (q (ReplayFast.packedGroup 6 0xea400a848703a6095c0448545124a28ba044c48707520f1c0e3838b01121524034803b075200540158ec1031d022601d801502f205cc04483f915ca040c01541d3890e0ea41e681c7002a00ec1c5904f1e12031c1fc8089005604741e18548838f121c1e08549025e3a0424b84f50e6210d402283a900e2146c0ad803b08ad06862408350832301e4784418786c221b41fd886882170074052c0a5058a042c2d185a10a56151c030844b145d042e2a3852b008a029417f8baf050a0b140e98c45015213ec04383aa81a729bc86a8f3f1555029604380d3008a14ac1438baf04ae0c1429582830b46168417081d30216029415781870a56074c2a387688217168c2d0852b03a6187c25e852d0b5e11bc72183aa814b14ac14380710506042c00d817f02da099c1548b991f52156c47d8369014905fe1da81f681a701142958287175e095c141801b004236047e58d1b0b461684069839d054602d415d83d10ef6151c1038a2e81a714ac143828300360084069817f054207940548191073602d42eb41918a56074c0c3c3ab0a8e13ea0bfc2bb043d034e022852b050e2ebc12b82830216006c68d85a30b42074c243844b188a11bc05484bd09f617540e083aa80c73554800404b81361f2a022c089012201146e881bb036a03f42b680630b4215fc0258b7b07ee2f7c394894e80c70114031817f036a03f42b680d3009602a42d180891ba2151c030801d002a06ec3e881b5103e05cc1fc803b00ba00542828139189600ac15682bf055e077c04a8d25040607d41cf86471e7a1ea2025c0891ba203f4022881f036a15b42a2801d002a18643d58e05007608cc3da813900960afa069c063008a101c2a38061003a06ec0698c37030316bc1d540d381223db41fb8063008a151c0308089012200746e881bb01a61ca445688a5102a2c44651805f100105fe022854700c2151400e8015037613ec1d5417b8fa204e2031c17b0112018a0bdc0450a8e0224236417797da300c1288bf682e303f40a5ce071c0a05263d5880c80030004368410f8002061a064c0010da502a62d185a1069102860bd8a608113032405480a1057602240b981b5021e140c24f8221072e1e22087c045019202a4050808902e606d400e80150ff60aec24f822100d2046c2ea40c9815201144408045011202a424a85d30b421c5a054c0a1057602240bd80450b42168c0da8493069202a406482371ef503260da808902e6011404880a10b46124c2d0834901520694282830105763dcc0bd801d0192043c74c822107ce188c3a6410f836a141415d8f7302f60054036806900560efc39640c9808a168c24985a106920c0415d8f7302f606ec2af84a3044204cc39281f481530aec08d810914c6157c2518220814302240b9817b008a16842d18301036a007400a815d01420d240548c4b0e121b5406480791ff2134c3bf8497000903262d085a30692124c29f803b14c6089a054c5a10b460d2424981fd002a16440cd80750e1604e4316806d005602a4064821f092e001428c84c7078e141c06a80df0b3a2fe46628cbd08fe419206fcc270ece306206ac0d51496306206ac039006a2fe2064c3b503ca157c0c083e70ead02a631681390b42168c2ea839d0a32087c3bf82a1078e1d5a050c08902e605ec02281b5003a02840cd862d01520e5c2ea40a989f209a4440821e814303cc044c0fd0f5638144068e07055a06d40be8149008a0534050814b0c32024400e8015150602a41ed913104423b4c0468871011206e45ef83dd123102a60da87ab1c0a20340be8045003a0054429808d029621c424581ee8113079c0348220808b03542d68e15060201140448d811d75022604483d4808b00740548015008a2cf42d6817f060203540648f8f0506450410f40c98112035400e80a91ba201142d682e103fa06ec2c8815d06c231ec4f180c921521f5c0d883ff2166418c6ec895e8193325c6538bf50de2322a044c081008a035405485ad1c2a022400e801501f502260bb81710f22043c04440a98122032400e81bb1206011406a8191036a3a8407e8b7b08ba115423280a9018612ec1e2821f1a86037a0c8c1b5003a00540a6882f060208ec0c8817d1a7603ea0c8c5831fd905fe508893c81ab16b418080d51b0202a206ac0c901fa00740dd815d008a07f42d680d502fe0c0418482e11ba20eac05983951eda0f5c1fb813314d60aec35a417f8b5a03ce00e80150fa2312a06acc7b13c50326022801d002a28442fb8b3d0a2d011607e804480c717dc2614045812216b4022801d002a14ec50d4045855a024403180450b5a0c046e881bb1c2a0f541eb8d8107ee04cc203825f21963b4c5bd8a6b180d018e0228063019231fc2fb89f2819316b40b981791ba2024418080630b8617dc00e81bb1eda2dec7508d3b08ba119406487b501660eaa064c0c9055a3aec02b40c980f205e417080d504c607e40648c4b00260a6c08983c50eb103561b0820304be158c1fb8b248193098c1a2406380c601142d683011ba205e40b980c901aa188c6cf82690e11035602285ad0a2e16941c780d393e631fa064c203167a169428b8575071e09b446088bf119a05fc45b4063967a01142d68301012237440dd85170b4a16042bf80630406032413688c1119622fc4648e79116d03262e588a900f609c2031c0910b5a) (ReplayFast.packedGroup 6 0x251c40c83df12750a9e5ef84c3057a0fdc15684a7008a215415482af12721e3415342af8a9606ac2cd846109da2442154c04510aa130c25382ad07ee256415e893703561e3485842a7808a21542b785eb0b361bf437d854b0d921b945e8850f09da242c0e2890e854716b40ac8926851317ac42c4111898a0a22013c02702210a8620282c6853f0fdc221429b8fba0a9206bc2e101ad0a3621b87e685130aec21742878b6e14320f9cf0d1b0a060c23586c282df07cc77940f5861a01141854081812202043b581b502de03d4212406b80d62692141c1ab035e1ff2140cc1917360df4612427f8086089a13cc01f187509de2e587f30f920a9a13ac0650625031e00c800f018e007482783f884e330bc83441e3928e25040f1892e84df450472042698a6a32ca133c26f0af612ac37640dda0c20372125c089098506660cc879307fe0dfa029c04f00a508ee1cc83aa8183042406083f282a7054c21d4239890e172211bc499208508d61058bb68467154c5794035806e00d481c422b88ba11540fd4223836a03f45414211843a08444748705166e398c84a4211a166084443681a91055087641189a512be398c4d14211a166259419189d2841f112c0fd420d9ec61cf20ccc199169d081e83a881083f7130402184ba83f316b40fd41f79da60872077c351170619c433d86550c4a03bc602827717dd07d602184f90f5a1ada09ec515027907be6148b83198d04f602184f903ea04f401e8784827b010c0fb8c691ac6126c8a1813d036a070473084f9034e3aa400f81ef073a12941148043034e092412b85ad05ae197c3278c67185907de24385d883eb0f5c02184f9090e387436b827083df010c27c843303de07d40d38c6902763aa414441f5808613e41d4828083df13e402183a903de1e140838071007a04e40c686f91cc20a841a482d10a4907be0b68043034e13e414f82a1069207bc11887f304b107be3e4813a83d7007400a41e5a22e010c74041df808612d20ecc005096a126c2c180aa83a7410c00141c7927a06e6849806083430774101419f8bf239620c9c0430441062e00e8bbe8183007400a81091b6e37a409c804f0a360302065c0cb11cd06261b88bfa822b286449a8323121d0436174906281f3362437940df8496229206dc5ef0f9501ee2f6878680a701241cc404b92e6012c41d404380f607f40218cbf0b3a3082021c3a5097212dc03d87250212010c034806d00a63dec0da83a9002a036c0158083073a0d9c77e81910e41036e086839d2029010e3928ec1097212dc03d81fd00a634dc09d8217223e379c1d480150ae621ac26380db0c6e010c1e982491b36162c18787c080870c4c2a9804281b703541d480150a0e16442ee80df07a216741f58c5b198a2ee45dd819e80a7014c392807b0752028457b40b58752005408a8069024214143f4405982162b92029c0b500a600640c94053816a01ec02c84b9096e0ea400a818b0312036c1f58193009e014c10e83bd07761da407c85150b0e056c1ad4193873a37d20c4c0b5096e01ec0c583f1073a0d9c00d800f00b2408484684b9075200542ac872100121aec10e819303120d6a0c9c3a9002a1f140ad82391dd5062e0c9818b073a0a3205ac10900f612e41d4801507e61c8403c807b07e612e41f780db0aaa0ea400a872100b202d4007849103422cec04882d9037106861d4801500f60fbc05a81fd04560f2c5088ee9049231c42bd8069177502d606d803f005501ee03d80b5096e0ea400a85070a2a144c1e6800501aa131c0d08c270ece164427941a183fa167405a407b83fa1dd405a81fd0b3a01ea0bacced049a320a03dc0b500f6141c5cd8c27185200cc51a84c91839052e5cd8c27185200cc2988d7b034102d6662807b097212dc0fe8507198230645dc847f0062052c0ba834b03ae132c31c8c750db2137c2cc8ca904ae02d20bac1fd1982306403d8bb90062052c23f84b9096e092453782511952076405ac3a916762fe460c847f1982005428386350c72195435086d902ea136c2c883c715ca32f46468a33076e107c05a417597f2113c263846f16f614ac29482c1191a28cc13c414b983211fc1d48507198e164c19d8a6f04a232a459d8bf90e7a18ec31c86dd0db2123c38740b595a603c460c407b8112086410d84b70752005428a851302ea01b40348ec1025204741c5839d01262844406814b016a09b403d8fc51c321e020c7c3f5072a19d20bac4070a2614540e38175031d071e094879c831f3b0428a84b9096e0ea400a846f14c60dac2e385dd012242aa0bac12f0432086c25c84b70752005446e8f4d1c32155c11a85cb145e08e41ce83ec82cf0e7413f40fb90e2175202cc4b92186016476980fb03ce07ac1d282750e4a12e486181671762327a0b3c219177503ee1d480150fd212e4861821900ea01e40b3851300f212e41d48015188a430c25b818f0edd016625c90c3043212dc1d4801502ea062c0c6805901f601e40b387211dfe35e434284f7031f14543f040fb807e0ea400a802b01b60e74250405981f600fc25c90c304320ea400a801900b2027c36585b30e6a0e9439083cb0452095c11c8a11066a0bb4327885682eb12e486182191b6d03ee0ba816f0c460ea400a808101f5028612480a11dd61ef2081d15b1775022604481c70f7213ca044c1c7096e)))) (q (q (ReplayFast.packedGroup 6 0x10c2b390471775065e75a83aa83070af42de813482cb31ec12480d503de05940ed8b830c72330439c8cc482cb09246138c0f09ba306206cc2c901b1057e08d880c82af07a4779415592da0e8c4b9415181aa11d4145860504062d2c14b835104fa19c432a900d04e504fe55985830aa5033e0ee80ce825f3bbc549411d86c21c54450407b9196200c03d88b6821b3df40fb40ef85be0d8408685a881af10840f940af8356107452840ab8be606bc7d582ef0d0e2dc433590b300ba060c31583f71d9e0592045c9f505e6222a02dc015023a04bc03680690a5e1c643db877a80ab010c32b8055074a00d41ce81d100b501560218657045601548a682590bfa0a6403e8035048e1454289890502a101ee04d807a80b7015412c803504563e348a682490752005404787130116172c14e82990aba0b6c39281950e32016c0998af681170ea400a8055229a023c38980910a26096401a822b1f1a1454482807d0492022c0a882ab0536169c00f81310206035c57d4035803e02ac09580ab026602bc02a8c7b04b208c4114807d0492010c0aa808f02ae211406683d501ca0afc176865f05162fdc09f803501dd055e02a82590462010c1e0822b09f20ea400a82630b3e0afc0f8829d02ae163c597415581220152055c0550122015403e825903ea08c4124839d0a4e02aa057c4f300fb07142d6405587520054283807d00aa0e9405785910bee144c0aa8c2119be137c36d863f1f2e32fa0aac22b0e3e042427884870b5902be1d2815f00fa015442a80af055a065c00f839d03c605548108118832f010c156801f10aa0ea43f7837f03320ea41038197115e310c2778b66839b183c784415f837601543d1800b855a245c1b0800b124102be0af8e5f045602ba0afc05509f2057c24d85150752005402190cb074a00140fc415f89f2010c13690cb015f010c15683a900aa057c7798d630a4e02540c680af0d6e1e840038bbb1026251406d892e82bf0ea403c82650936015400a8b7b039a057c1f4843503b208042ff81d48403015416b8afa83b334f40eac005054507361d4800f0f32027a02acbdf049208ac7f1800703ea298428a84f900f20ea400a80551ac602bc14f40559fc6005424d8055000a0f5a0e2c5f70b5618641d4801503ca12642c180430782121c861822b008a0ab400f82bf0f66138450a909b00e22ebc1fb82491cb6301c46f8a59170604fa0bdc5f7090e16841074179807e052e00e8d5e824736045454117856a12b4399832f0b72444a054c1e501c2125c24a80a8820300740918117020104de00e811f81fa06d400a817a81f7005407d411583aa289a069c5af0ee60e62055cbbb1489019e13f81a680cb3c0469540519c2a10d2023c78f2151001e03e800300a200747de84c3094e0fdc0338045000e019402282e1055a0eac77982bd0fde073408a84ed1885001e03380450b2201f40018051003a130c0fe91411f7a04cc63d80ab14de05d45558baf000e19c433b86410dba01941d580d31a360a14145859f008e0e543a040d38b3a233c2a04065887e071403240ab80fa000c0288b3d003a3ef411580ab088210fc12082cd0b4902ae1d58ef31fc5019e033807d0006014400e84c303fa3ef4115813302620af408f8603061a09d421881bb07563bcc1ca807f14d6034a033c003003a130c1fb82ad1246203c1b0891907be0af448b40518a3209ba001c07d0086000c12284f28007010c09982ad07ee000c02881d917710146099850700062e0c0a58c22800701f411581330006014451b820100ce33040998c23163a1672033c07d045604cc0018051146e0ea410080ab058a019c60c8c8d198e331409f851f167608345fc406780fa04cc0018051045628dc10084390a0e05e409b8ccd178a019c51a4137826605e403e822b0006014451b81370403098c2cf4179806600e45cd413798f605e41a786710c8204cc001825b087204dc6328cd10a12348209bc507026d05e603e822b0266000c0288a3719da309c5e18fdb0cf618fc2cf82630c16318a028c0430a2a144c1d4850704da187c7308a6f21aa0d7451d8a6b00a200cc39f8f9b02ea04dc6138c030c26324a0bac175185104de5528067889e0e42001cc7b026604dc00386710c0e0e940014007a1aa29bc0198350800704dc1d4807d0e7e0d7409990d500860f0417082ad07ee007c003804502f205cc3e18aab00ce29ac11b84990005019e5508067040214242c98c26800f010c39f851507522ebc04f86e1073a2aac6fa874114d6365400383d90fa63bea09bc07d045628dc833859e80fb04dc03e8043045604cc15683f71fc62f7c12181d98e4e065a09bc07d00861454289871b045604dc0ec87e2826f01f402183a902660fdc09b839d0a4e16b40ac81f9054e28344208a2312a2289a153cccd14b2094461941f982b216b40fc894d12ae251c4ad8819013a09ae0d8873a84872e6c5c18bb8832f0ea400f8b11102a017c4524137874a01f61158137032e419c121807d0b3d065e00e8fbd1de61d2209bcfbd032e0a9c09b826c832f2f7c26182ad032e40441fb83a30816254a0cbcbdf1f7a130c25382ad07ee0aa44ad85e504d62444276850f0dd619b415e8939032e3ed40dd885a84d74064779826b102e252c7dd893885532f7c26183f7057a180c15488810fc50aa6156801d02b2) (q (ReplayFast.packedGroup 6 0x25cc0aa87eb0e96088a057c3a902ae0c9405f803105c20594335861b2005020e085875a80970ea40ab8325017e00c417081650cd61b24041830b073a0e942da80db0f2a012c0ad87ff015e20e2041c3a902ae0c9405f803105c20594335869f0c36010c28387d51e8e023c041839d074a1e5402581b307460fdc05c881d106a1cbc76683530b6502e608780bc806307f4018824901722f4c60b40b98062055c19280b901222c6205cc043209a2c4a018c157028e058c5ef83a902ae0c9405f81650cca19243318dbf02c6010c659822904aa094c2398031103a14441ce8834806308a41d48157064a02fc0b286631b7e19ac30d8043196607f428381af031a026c05c803104b906360c6839d021d06360ab89750bde060e19280bf0f9505961948327035e20fa0b1c1570752204c4a2890d0bde3ac20a3c325028e1efa018c0310565056e0d7810f0f9602f42f78d53111619a485b40db9026251408780da82af3b044cd4147808a18ba08fcf2b1ed2047c82185050125047e79581d31ed103ee00e83b881df0d84158897881cb0e742528146810302040458069075201b40248ec1036a0e740488763020e039407d408b809202040488a410e51020604083f7009217f402e80910752203c49083a3122e0cd4183839d124e179c48d40818752047a032cfad1935016e4fa808b14410126124805b0092019410f86f517bd019612483a90076016c02481570bfa005402e8d5f01020fdc7a38203003e087c69580ee80b701240ab824907520054026803b0d6e3b0405f80651abe1d44040880d073a098c02d4065807609241d48c7f17be29bc827837906de1ef43a0877b072a1292024c3a9008601c428d81570492005401d85a70dea1adc049853f066a01242e7806500ad055e124815b0086055a0adc24900760ea4480904f02b605943bd838b02c6059a0b2c24900760ea400a80810322070a0b1c24901ca070c267821e82b709240abc6f51201051e021821e817f2ec41568737017e2584072c0431dca38ba05fc147074a1e540728737055a026c05f8157035e2dc40ad805d1a9a354c3638669065a0b840b8888b1106221c1fd87a682b7051c1d28795017e026c15680e51762041c0ab8b71109221920abc79513ea27b44f883fb0f0d02fe0a383a50f2a2ec4072873700860ab405f89f513da27c41fd81b1087a3d1c3608d2b1b7e077472a839d13d502fe0a3809b074a1e545d8873700860ab448c8f471a56077405f82e104fe017433782590c2e08a43cf40bf835e026c4ef866b0c3602fc02e827e828f0ea44124113808638ba072c73717620ab47d481ed0aba1f641d4811301ca27d44b689f1073a20cc7d481dd13d6028c72a83f70ca21b248314113874240ea072c2ad1762141c3ea873701ca010c08983f7028e24f427b86850d2d051e58c90b31361044e5d882ad073a028a072cfa903da044c2ae8d7901fa06d44248139101a063c0728111871616f2064c01d1049022e0458e711115000604d80c90002194c1478706821f026c04e896e820b0e747d74103906220ac20d882881cf06d43a287ae804f101c01340dd8aa6053417140ab803a2884445883f13ea28940558944818b043c32882608163154404440a9890e01f400e801503f609bc27f8499010e02a42df80b1047502a6023807d0986086c1378087090e07ec24c84ff1d320e642df4089893a1bfc5b9405997e62fb2023c40b00b2079424b83c70112010c319801d0756121c27f8399079a08ac00a80a90f5644ec8a08111032a02540ab83f701ba031420a80ad00860eac4838093049208ac0fe80d504b231c47c686ed0e060b442c8834901ce178410d8047064101661e38089008618cc1e6801d002a121c27f9141045607f41fb8537094e03141d58907073206540c6819b02220164054875d01ba024c124810304360c84854806b0ad21f5a081c01d0112010c00a83c7090e13fc31983ab120e0e640ca819b079a02a43ae818d01ba024c12480ad00b210542d781fd07ee14dc2538135055a051c2b780d518e2164437d86e501ce0554016888881cf333452c84c90c510376021806d011e001c2e44059830644ec02c80e6818b0f1c1e68cd3197633545fe8cd701a211f401b83510cf618940758163015232b2044c24b090e130c2ec807d81520152028c61907b500b627685eb0a1d009601280c5008600b4044824500fa05b2016c39d008a144c1d485f7008616b43e980510b4a38541c7826d005a05b4003830504be0c5c09880dc805b146c038803b02b61a92012c3a90086144c02285f70a0e126c0f280250ace2ebc04f87bb199a29642d685a50dc20e3c4788a6b170600b40ce8c74804b031424d81e5004a010c28983a9002a17dc283839d011e020c2d68d8b1c2a095c2b08713020604ac0b24103854a2b5413b8c1a818b010c0628567020503160828045075206640d5809f073a03120d5c1050356077c2d08054835716b4021851304ae09b401281050cae2d6c0cc839d22222eea0ccc22b008a144c1d480150bee010c28d80710d6e073401d812d003e012422b807d05fe0b4c0ad84870fa5041602285130752010c0cc816d0a3601c435b810503561cc424b89d5086a056c17589ee83570ea402280430a363c2435b80490d7e01c42fb81e5004a1f4c70a815b1dfa11444f74199827a) (ReplayFast.packedGroup 6 0x2dc43182a1080a26840a28eb91cb204241a985c307e22e3c1d683c90d31035e4ce899b01ae02dc0598503004a266c1cd81970731035e1b08025134a048c4af84ed016e218c0d48f110736268a05bc1bb016d00961d280251352048c4d180b710c6035c0c28916804b266c01281b903c506164d181230122218c0c289a5002a0e744d48f0f1339061604888630a0e06144cd85bf032e16ba0c2c9a30a0e048c4af8e51084206044d440b79336268c05b819b00ba061205bc0dd01fa06d41fb80b713f1066e4d181d90336048c174843c830b03740ef4181830226844cd89a302460d841ff89a5095615a483186c70a6e066c0d182ad1aa61b0c31385ad05c2268c09180bb14e601740ef88628303266c4d1812306c20ffc4d284ab0ad214dc0cd8f110b72074c70a8063030a41a44cf8e4506a606020cbc863032e26941a981ec832f218c4d289a9032e218c4d189a91b0a1b1c372871106c1065e4af89a51346048c75e8917032e187c8b5898a83db268c091819b06c20ffc78884ab0b7215a44d185f10246066c21e86c30c4e14dc03181851c8a267c70a85ad05c229cc83489a083b317b41b0406f807601ba06cc0d90f9106ce3a88190831b03f40c6417b81fa381a080c0fd0201057e17985e281f7238418a40e781fa06ca06ec0dd0006130c07e807301ba086c6f38e9901ce2eea06ec0dd00e6000c0dd8c730b7e3da41ca815e81bb01cc07e80fb103e159c1014073808a01cc048800680e706ec00181330b7e0ab404883dd072a01cc2cf80dd14f5043e156800707b903ee00182ad03760d8446688c31196068c16181b1021d03d661b85ae801b0f741018f888007000c00a805501220032001c0910006007c07a401d8ea237c2001c0fd036a0534022817d05fa1d4400680430dea000c6f8400d803e003417080dd0eb9003607d801f061a06d40a6808d073a141c00e80510ea214141568f4707ba00341b28027005500763a88c4b011a06d4282801f061a0534156817b057e012c1ce83dd003a44940ec8453047a365a07dc0fd0f5638140f681330076203407d804a83db32cc5db8a770095031618d829105260312031c063045d06265cb818917f107ae57b856503dd016e02d824f1821016e02d88f483d3093c3d28ba482a7093c5f0815283cb0c0c42341e3804a24f20efc7511091076e27587de823f2484728890880e705cc039404b8a0e012c0288656803b007408f4103803a040a0ecc01d17c9075e0f585bc80f7007403d4197803a065a08ec01d0239075600e828283a7007410e41cd803a08420c0c01d0301064600e819081430074050400583d600120e3c01d0fd9071600e87f4801307ac00441b383d62ef2042c1eb010906ae0f58718833b00741ae40ad83d602b20cdc01d112d066600e8bae832b0074474409f803a027a0c7c01d112106360f5876a830700743d8417f83d6119a0bdc01d08ad059e0f5880a82cb00748274163803a3c220adc01d1dd1055e0f587e882ab07ac3be414783d614fa09fc01d104104f600e8830824700744114113803a209a088c01d105500ae0f5802a821f007440240e5803a203a06dc01d103502e600e882c815f00743fe40a5803a210a049c01d1051022e2a9813f0b5501f628f8969201901c601b80eb0c4219dc32e870119d101be00e838b0125019e22e8369073101860728c730061014601889b2802b01446c5904d002a0094030804b0cad018600a80511c2a16b46c5857d0b060184012838f167a012c27e4061804a0ea403885670dea2854124801f0cae015c5a94051802a011403080510092022c00f807d038e0094172817b17290146030806f014a0c7c58980510b063e3449e804704b2019a052c5f70b420294243820e814b16841d480a500c201bc00a85f702da05fc565800f00323d1c152407d85fe0b9a030c54700fa0182037c5f700de38ba045c3a90116146c784406f808e01f409e4015808624f40188043073a07f42c88507008a177c62080150492137c36d863f00de12947f0819280df3cac6398a57025203540eb401589ea00c402183a9002a027c5d787bb00de0444639405b803a201c42688ef01ae229a025c01f1336012c1d289b08097016c1d1870d0096007400a80af008a2b0c1fb85f7086a0d242c0828d1ad60e7409140af8bea016c1d1804b0b2210dc00e86190aba38540bd80af0e5d016e19280be8097012c083805b055a0204424405b820e012c00e85f5036610dc19783a30cd60fdc3648df100ba016c3978743073a02e202dc04b020e0e8c1fb8df100621afc77f404b803a17d40258e9b086e0c94018873700b61c341d183fb0e3a0fdc77088828097012c42040b9941628241d38a06815f012c28387d5158624f2025c1af064a00c439b8a27065e19ac364804b074a288c798851d20d20eec2e58412809700c419287370bfa288c38685fd00620c9439b857b0096088c02e839d0e862832025c5fd144600c41928737144e14741d14031875200c441f804b013a0e7450540318062044c2f08157064a02fc1d48825035e0cbc3338659009602540c2809d1ac61e6c0ee8f21073a2792025c1570062044c2f0818280630e94025803102ae0c9405f83a9015e20ec1d183f70e5e03f40da8109223e14140b38c4a815f012c1d48157064a02fc01882e102ca19ac30d80af12ea))) (q (q (ReplayFast.packedGroup 6 0x5d423d80f114dd00761248007003200ec08d812d0a0a0b2c001800500b2031c01580cd02ba02a40388a6e8033092400380031bce00740cc803100320bd44f7804101060c4a018c00307ae001c001813b003a379c124800501523da40cc8f9f071e027c74c80e7033e168c00a80d30726029c1e883eb0691001e5ef80790006092400381b302c600ec0da81bb02fa1eac0a4814d002a17342ed4007800e00c4001813b01523da40bb8005188211a41288c190666308a018c0070033000c1eb4007800605dc5ef80050492001c02281910b5a011c620846904a2306461182810665001e12480191e8a44ec003806504d10066205824917be0054203803102b20064013822b000e3f8c08685ae803300140738bdf049209a400c803f013e064407d8f2a807f03740b8403188160014073801504922f7c03c8003008e0f1c1348589007e00c40bd8171036a1d443d586bf0862176a018c249032200c201fc13300e600c605a8c10800703f4001824902f22f7a001c24902020b3c07e8125007e060c0ad807508a2116c0e180a1000a000c0ba80310aca039c3008087015501fe131807e81cf26dc26c80de80f701ec64640bf983e093463c407b982609f42ce4069974e304a00cc9b700f612c405f400f801e00640348166805b039c01640d983ba0362082c5f11bb6451a07ccb750029039e25381dd043d03860da80fd0271000e001823881bf000c4d940d98006062a055c0030155032e00188cc817f000c08a40b98006248a035c00300d502d60018266814b000c0e6408b8006071a040c003038901f6001864280f7000c2714077800631aa032c00313e5018600189dc80af000c437405580062612029c003132901460018966809b000c4de404b800602e2024c0031389010e00189d2807b000c4ed40398006273201ac6291eaa132465d4033871a0052018c0a121aa0dec537402f8bf61f4a013c003098500960018c6e803f000c12489f30986433a00ac0030b7d003623e8d7d0e0100160068bc3000a04a466f8cc5001a2f0c0028015024e329200ac01518c607fc6134015800a00345e1803d009a00541bc8d91043233a200acc27000a00345e1804d007a3b7c0fe8d90801b00540068ca4802b001400f8015198a2e74613401f81fa00fc124819d02962f7a00accc506f60df466f8ce9184e000c019804719da12041a8867b0c7e120c65284c3000e07f41248752800b000c662800519d2309c20084c2800b001425389fb184e293c00281bd198a300c71d867b0c7e2f0c01786e6801b3314613820b0b390016006800519bd0036001800d03fa005426188f2802b000c0068cc5180630f40fe84b3184e33a41018379009a184c22f8c92801b309c2ce8cc4800b001433d863f180633146138485001a04cc65285c50b4e318a006cc27180633a43c58133194900166628c031ae633b4023865d19d1000e0138005003e0e942b384b30076017400183f7026600e44228361004a01ea001c027000a000c00f83a50d7e159c02e80150062003401c80bf09e631ca006c2ad0152080c1ee8abf001900c60028463004e00142b3803b096621141ce82d50006058c00f83a50d7e017400a8039017e31cc1e080310232015c1878eff0b6a3132018c24905c2056412c81eb12ee28f451580a504523b5a001c003000b001401a812b000a0e740188035000e092405483d50ae2012c2838af903122f146668a5901f214c201ac005006202a4289804300920e9401a404987ae2f7401f82cf11e1010e002803101521454289802700860e741eb80d90096195c0e88bba808700c402a80048063001400f82ad002a009c018804307ee04ac15f828b00a20e941ce804b0092014c18785b5182205441274053804e2fdc5db8cb308b22a3c0e7887d06fa129403e888d02a633ba024c7a505da0d840ca8b370b6a12c41d1805f0fb62fa2018c031008700147b4804a806300540708005055a101c025839d06c60f72002c00506aa007c00a81df0465001600f8027017e00140d384070062077c04f802702da3b4c3708f2a8063009c00281a708e21c2c2058407003e02fc27c8ff9186e35040188a591e5614541158015004e02345bd83130b6a022c11a81e88063039c1654005803e02fc0b6839d094a3cac0b6839d094a007c05f8bbb07ee009c289816d093608ac28a8005073a129404885fd003e02fc00a80310086095c46587a5108e223c4684043804e096417080ca8063007c012caef0049009e0218507004e00c413f822122b604ac0244031816a009e029802703ae010c1c5807700ea1e240304027819a014c0218f4703fa31040188027020a295c7b382dc80a7010c1ce80311e5612940c9400380060202028c75100062122024cbd900a100e601c8c97176a00ec2e680530ace0124032405383022ed401d85cd0072048c048813707ee1a942b386b70b7e1bd40a680530b5e3d14841820301bd048e5da803b0b9a00e40914181976a00ec2e68039176a06ec091c6b7013e09242b38c9700cb080c64c89c680732ed464b8c150072130c283804900ca329206bc1851346048c05b8863035200944d280d709d602744cd8181135210847fb8b0b06ee2f8a0c2c185010e26a20c2c0b710c6061420f89a10542065a0c2c185032f0d8406b8025134a266c371899e830b035c01289a50246) (ReplayFast.packedGroup 6 0x14e420885b112321f7c38884e90459002e00380d71e8a001c06b8003057a0ae408e40098006002400580450685002e004800301ca00340008c3104e21c7c031809501e50026001800110aa28e420e891f0006002400380d70bf60d843e9853701ca003400080170ad10026001800701ae17ec3e9854707ee1c7c0048c0c800f00a400180e5064a00040038e890e1a008417089090016154c3b186192049002e1568170800f00a40018325000200dc003891f083a21540058170800f001c01b85ad0a6e18641b08029064a000400180e5036241a4618891d0e3e038c85987630ff2409413d403786c2000c00082e1168e42ca003c00300020d0c51c827118621c7c003402980060c94014403386c22bbc158884701f2217a018c09110c900ae78880c88043003412d8003023e039200ec23104b1006e25484e919e1005e0019017001b000c05c8001001a035c00d8305002e00f200dc00d01ae44ec00083610196012c00180b9001a035c00d8051013609ac06f401b8122015c75f90bd00a61d1c01e401785ee0c0c029874700ad00361b080010bea0c9402581b1001a1b1c3668d530cda369c19780cb00d603e48018050801b0d843d383ff01bd000600d8001001a005c1b087d701f200741fb811112ca026c02184ed020e035c0d7800d055a26c4255864b0c3a0c8c0ee805d05c23d344248619014900760888043001a0ab400080170fae03e44b2809b09da041c1b080d7035e03844d887110956187436f832300ba36fc1708b21166e378c76540178002035c0068aef1195000602181110002232c00b8033137600341568361003a2594276809b05121ba436f861b1b7e081200ece5f04ae3d12000c043001a0ab487989d70bca06fc00e886d002e00cc4dd81111e8a0d8417b89930af2050c015898300022594779802103ce055c06180f48057261c2e1804302220adc7a6896503ba026c32589b0803b20240064017822206a4048886c801b003400b801d0236232c09989b10056035c13c82b9040631cc6998ed2802f003400b801d1362010c46584af178200ac13c80d6805726c4021801d119612bc08880170be606bc3e7872b01b2259200ec0170086044400e84d101ad007615e800c802f26c400680430222017402f88cb05760af44c18361002e035c2a884ab035e0f7c1f1846101120fdc0e489bb09da14dc74c857312ca006c3f88ef3042e1222006c043022200345da802b12ca13b400e80d7035e1e0c2308663094e36fc38381dd04120894465401d801a00740df802b00862594276870b1c161b544e183611362406c10a402b806200ac0018921003a00340df8021026a023c0a34031801a2ed408888cb00be26c2015c1110086035c006801d02760fdc4d883df06c1008600189871a8a248200ec00d176a04444d8805f11960d8400b801d193e18044eb83cd1c9d00761fb8db90391005e1b0811101fa21b40d480e90086035c2f987830cd619a431586e50fbe1c44272896501fe03dc00b892111aa38fc5b8400d86c2010c4d8800d07ee12ac02e84071386085437e86fb0cc21b941c08e730e220d4c4dd85af12c900364d8804306c212ac2f5805d192e1e5c0888c9f03920424070886d035200745fa80c3006e06fc06b850b08c21a1c2dc84e909ce022419e800c803b26c4090801d063a055a00ecc9f009e003c0138a028037000c490401983760752009c4eb013a0c640a08418800313b404d831b018a0002003c2e12165000e00c80210492101c00e801501ea3f8c115846508ba01e4845802b0006001c01883f705c20f542da83c50026006c0cc818f06d2019c02280b706c204bc860809500c23ab4081403181ea08fa015c01d003200540108079000e000c12483c70b1200ac0cc87c7003209240018007004200742038015008e01e41e38589005606440188131055a027c1c783f70b3e02cc1ca8fe31eda1744087863705f62a842d1822105761dda018c1991f3e064404f838f1c161c2c113833f00b6034c2d180a6805705cc0da8751011a069405680b3058a3db2010c0190816092400c8021008e31fc5378003000a016406a8007080e0f1c00a80bf071a1c04068867100e2181c0ae809f00de43541be8f9d01ce1d042d185a1014d00860018249000a0164537817516d635cc33d8019080e008432680ed01a2057405f806f0e4601ea010c003000a01645378175003a009c00a81fd071a35cc338867b0cfa18fc39e8c0f18a2307200ec40b0033000c1248005003200ec00380c7003a0084015807900b2070c3de80d514de11f41a8867b0c4a05840188591007e05d40858068807f159429e40318492001400c803b000e031c00e8021005601e4537847d000603543de83510ce219f401881fd0b3a039c6078c1d06f20db46288c7f0e820e346fa403184921bd2010c021031a066200ec0070032092401d8165018e046c096850500560b2c022801d071e06ec0ae8789000a00c460c847f17ba000c5fc8c19000e09243bc80a90c6e01dc03f87f704062c7a018c00704920064096811b003a0e3c01d80c70a0a00ac06682cb037601140ae81650f120014001847d01aa0d44338867b0c8218940758bdd015218dc03b8fe300fe313c12d87cd04062fc46908bfa803b006401d8249000e031c08d812d0a0a00ac06682cb02ba00140018059003a)) (q (ReplayFast.packedGroup 6 0x3e19280030002021c00783e3107a0ac4304400f8956000c0d7897f10ce0ac405882f31cd2142c2c98daf0cd5002600081bb000e003400184ab0e9e002c0d782bb001201f400786e310ce0bcc1918e7f12c613940088084801f000c4dc886905e620f2006c00b0006001c00283250002021c46889b713820f8c371875500122722003c0050196037c00081c1000e041c15d85050109002e1cd800080130aec0e084091ad62bac051889f001e05fc03681ab0e11001e0008087007a06ec02b82f306c2000c0d7832500aa01ac195866b0c56001c0048049054200e420f814502d5002600181af0002021c01e82f3065619ac30d86670cb21aac1fe82951d8a0774026866f1de60142003c001010e00f40dd8057000606bc179832b0cd618ac33386590d560174003825b001201241fe8ec3052a3b140f090a2801300042058087007a06ec02b82f303823d2415080e902d200e2003c001010e00f40dd8057000606bc179832b0cd61a7c0288009142e0dd400340098d3e00041bb80079d9a0e6c026400595de000c0fe81af06c2009c0328b730cce1914002805f0342084a002c1fd064a0194000839b0115000e0008087027a012c1b08003000a06ec0e080af083e024c2058e5b20aa0a842e080d7032a044c0648e6b0032153c1fe84ab02aa0ab45f540058002415400080d70032148406b8aef06c2012c25680030002021c09e80050b26142a001c00120aa012c0008087027a035c00180e509b20bc400c8286800b035c0258001010e04f42f281170a41000e00180d703aa00040438195015e0d840258005055a2bbc29080850192396c6a284ab0646036a002c0010096021c09e8be70cce057c37b80930542044c10a80c8800706ec000c005064a000c000800700120e8c2dd8aef01f21482004c00300020d841ff80c8800f000c0008017015e00341b081ad01b613b401540058006001c06b8005217a04f2002c3610002000c00b80af000e00346c287470d8e04fc3728ebf05ee036c144913b0a41000e1b0800b0012000c00280d7000e0034000801312c226bc082803080270ffc25590b30ad20b843c6400b8012001406b800d00020d8475085b51f4a0eec0e487a721661b1417082e511321bdc2d685370a650026001800501ae00040d8800d00123a6c4b584ed0015002600b8003000a035c000800d0be2217443981cb13be0bb472885b50045001600390bd001a00242768005000206c4005c3611e2226da004c0070006001485e896a800b0004006800b002e00142108e50800b003400584ed000a00040d885f1108e265c00486510dd21c1c067850e8017000c0068005116e0d842568961004e017c1018567178100161b08007000206c4006809122760af417b800509da3c4400486510dd200b4383400980021b246c28864800b000c000800d10ba2574210800a8007001c0048091000600042108005055a06c4006836103462192001c361001a000c0038015060a000400282ad0362068c4db40058006001c00a8305001202440068001000a21cc20e89d1003a261c2e18ed120d227044e4869d136d00161b08009000e000c00680010842005400981e5000a164c04884ad0ad206fc1fb81871b62170c0604013800e002400180910002108415b885f1d7e21842bc8023036200342f889870b861704768906910ce004c434401580063d1415680070006096411480911d7e00040d8800d06c242f40d189be8007001c00d80150b22003400281fd000206c400189a7003e19ac364861b200202f405d80990d260d841ff8347006a306200fc01b002a011400680d70f0603e40778ea5006500560028009002a007c2cc80170046000c2da830f15f5007e00b8872802b005400080d71d3605740038eb5097e26dc7bf90b2803b000c01380248013002400dc01f000d002607c80070012006c4c490bd001200040068dc90d9a19b400d8989008a217c00380d71d123a94170801d12f1006e004801b002e217a00dc007000200346e480090d86189c0d88e9b01ae3afc8908978802f024400340098002002406b875f0e1900260038009003642f4000800d1b921b1c37288d102de005c4e0401b800e00240488001001a3724363801b004205bc4334021908e1b9400b401b8012001c75f8001001a372436386e5001622fc0b7898f002f135c1b0400b9b921b0c31381b1224100260fe8774800f001c06b800301ca003400083610016247c48c84ab07fe15a429b802f0006005c42a8361000a0004072800d123212ac1ff856908f60024005891f0ec21d9449385390b2a16d400d83111a1d005e00b800306c2003400080e50012372436386e51232076c48d80b30016247c00380d7037e053c3a881a4802f000c072800d0012047a005c00100060394006800b10aa005c0828908802f001c06b83610016005c2fd80030002039400680091b921b1c37289871142135c48d85af06a61a2448c401780062154493800500060004072800d0eca1d840048dc90d86189c37786c10d66103c53982e10be20eb42bb83411cba001c06b81bf0d8a1bdc2ca801b0a9a0ebc48e91550b860cdc15680170ad5006e26a801b0be218c43068f0f036e025c1c3400b86c2000400180e5001a00246e486c70dca1b0c37786c10d66196c00380d7008a249c2bb834100160b8417c8deb122a) (ReplayFast.packedGroup 1 0x800320aa035a001c361064a0004043800b000606ec58c8080800700340058007000a0c9400180010376003c00485010fc9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24964 : (runProg 6 (evenMask 217) (s24964,get4 s24964 0) p24964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u110 := (R u104 (R u102 (R u70 Z1965 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4768,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5749,Z973,Z973⟩,⟨(R Z2263 u42 42),(R (R Z7092 u24 24) u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z5147,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1282 u90 90),(R (R Z6115 u24 24) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2549 49),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3645⟩,⟨⟨(R u15 Z531 15),Z5309,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1536,Z1536⟩,⟨(R u127 Z2850 127),(R Z7692 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3866⟩,⟨⟨(R u15 Z728 15),(R (R Z5515 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1843 u40 40),(R Z6628 u101 101),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u127 Z3153 127),(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4814 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5784 u100 100) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2364,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2364,Z2364⟩,Z3417⟩,⟨⟨(R u15 Z318 15),(R (R Z5194 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1382,(R Z6164 u118 118),Z1382,Z1382⟩,⟨(R u113 Z2634 113),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3697⟩,⟨⟨(R u76 Z602 76),(R (R Z5336 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2926 49),(R (R Z7761 u98 98) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z5537 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2064 104),(R (R Z6754 u82 82) u98 98),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3210,(R (R (R Z4414 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4867 u100 100),Z88,Z88⟩,⟨Z1071,Z5874,Z1071,Z1071⟩,⟨(R u104 Z2498 104),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3498⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z5224 u26 26) u90 90),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1447,(R Z6215 u82 82),Z1447,Z1447⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3758⟩,⟨⟨Z618,(R Z5378 u100 100),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6487 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2990 u26 26) u42 42),Z4170⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5565 u26 26) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u106 Z2116 106),(R (R Z6803 u24 24) u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3248 127),Z4522⟩⟩,⟨⟨⟨Z164,(R (R Z5103 u26 26) u90 90),Z164,Z164⟩,⟨(R Z1154 u24 24),(R Z5992 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3613⟩,⟨⟨(R u65 Z449 65),Z5264,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z6272,Z1500,Z1500⟩,⟨(R Z2778 u38 38),(R (R Z7560 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3827⟩,⟨⟨Z684,(R (R (R Z5421 u26 26) u90 90) u100 100),Z684,Z684⟩,⟨Z1811,Z6579,Z1811,Z1811⟩,Z3085,(R (R Z4257 u26 26) u90 90)⟩,⟨⟨Z940,Z5602,Z940,Z940⟩,⟨Z2210,(R Z6854 u118 118),Z2210,Z2210⟩,Z3264,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R Z5764 u100 100),Z980,Z980⟩,⟨(R u76 Z2275 76),(R Z7176 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3320⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z5154 u100 100),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1287,Z6123,Z1287,Z1287⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z7432 u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3656⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5313 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1546,(R (R Z6379 u24 24) u88 88),Z1546,Z1546⟩,⟨(R Z2880 u40 40),(R Z7696 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3880⟩,⟨⟨(R u79 Z742 79),(R (R Z5520 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R Z6667 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3164 127),(R (R (R Z4382 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4821 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5828,Z1023,Z1023⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3455⟩,⟨⟨(R u79 Z334 79),Z5200,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1392,Z1392⟩,⟨Z2652,(R (R (R Z7512 u24 24) u88 88) u98 98),Z2652,Z2652⟩,Z3706⟩,⟨⟨(R u76 Z606 76),Z5341,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1628 u24 24),Z6448,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2946 113),(R (R Z7768 u98 98) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4034⟩,⟨⟨(R u15 Z760 15),(R (R Z5541 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6765 u24 24) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R Z3226 u110 110),Z4422⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5060,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z5963 u82 82),Z1076,Z1076⟩,⟨(R u49 Z2511 49),(R Z7278 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3528⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R (R Z5230 u26 26) u90 90),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1480,(R (R Z6227 u82 82) u118 118),Z1480,Z1480⟩,⟨(R u49 Z2706 49),(R (R Z7534 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u79 Z645 79),Z5393,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6539 u98 98) u101 101),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R (R Z3013 u90 90) u124 124),Z4188⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5576 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2166 106),Z6826,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3252 127),Z4550⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5109 u26 26) u90 90),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1174,Z6007,Z1174,Z1174⟩,⟨(R u113 Z2536 113),(R Z7343 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3617⟩,⟨⟨Z459,(R Z5269 u100 100),Z459,Z459⟩,⟨Z1508,Z6283,Z1508,Z1508⟩,⟨(R u63 Z2811 63),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3831⟩,⟨⟨Z694,(R (R (R Z5429 u26 26) u90 90) u124 124),Z694,Z694⟩,⟨(R Z1815 u100 100),(R Z6587 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3092,Z4262⟩,⟨⟨Z950,(R Z5648 u124 124),Z950,Z950⟩,⟨Z2224,(R Z6878 u110 110),Z2224,Z2224⟩,(R u63 Z3268 63),(R Z4686 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4788,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R Z5775 u100 100),Z990,Z990⟩,⟨Z2319,(R Z7190 u82 82),Z2319,Z2319⟩,Z3355⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z5184,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1350,Z6135,Z1350,Z1350⟩,⟨(R u49 Z2608 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3665⟩,⟨⟨(R u79 Z556 79),(R Z5325 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1551 u90 90),(R (R Z6384 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7724,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3886⟩,⟨⟨(R u79 Z746 79),(R (R Z5526 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),(R (R Z6695 u110 110) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3177,(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4825 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5862 u124 124),Z1051,Z1051⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7235 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3464⟩,⟨⟨(R u79 Z344 79),Z5205,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R (R Z6195 u82 82) u98 98),Z1401,Z1401⟩,⟨Z2667,(R (R (R Z7518 u24 24) u88 88) u110 110),Z2667,Z2667⟩,Z3729⟩,⟨⟨(R u76 Z610 76),Z5365,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1645,(R Z6463 u101 101),Z1645,Z1645⟩,⟨(R u113 Z2955 113),Z7795,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2104 u42 42),(R (R Z6779 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3232 63),Z4490⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5069,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1094,Z5970,Z1094,Z1094⟩,⟨(R u49 Z2524 49),(R Z7291 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨(R u1 Z415 1),(R (R Z5234 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R (R Z6240 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u113 Z2744 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨(R u79 Z656 79),(R Z5406 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6551 u98 98),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u63 Z3025 63),(R Z4214 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),(R Z6835 u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,(R u127 Z3256 127),(R Z4574 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1180 u88 88),Z6019,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2541,(R (R Z7399 u24 24) u88 88),Z2541,Z2541⟩,Z3632⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5274 u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1515,Z6292,Z1515,Z1515⟩,⟨(R u63 Z2826 63),(R Z7591 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3848⟩,⟨⟨Z703,(R Z5467 u100 100),Z703,Z703⟩,⟨Z1822,(R Z6596 u118 118),Z1822,Z1822⟩,Z3096,Z4282⟩,⟨⟨Z960,(R Z5713 u100 100),Z960,Z960⟩,⟨Z2238,(R (R Z7054 u24 24) u88 88),Z2238,Z2238⟩,(R u63 Z3272 63),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4798,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5780 u100 100),Z1006,Z1006⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3395⟩,⟨⟨(R u15 Z305 15),Z5189,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1371,Z6151,Z1371,Z1371⟩,⟨(R u113 Z2623 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3682⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2912,(R Z7736 u98 98),Z2912,Z2912⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),(R (R Z5531 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2029 u101 101),(R Z6748 u82 82),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3197,(R (R Z4406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4863 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R Z5868 u124 124),Z1058,Z1058⟩,⟨Z2477,(R (R Z7246 u82 82) u118 118),Z2477,Z2477⟩,Z3491⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z5211,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u76 Z1426 76),(R (R Z6203 u82 82) u101 101),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2686,(R (R (R Z7522 u24 24) u88 88) u98 98),Z2686,Z2686⟩,Z3742⟩,⟨⟨(R u76 Z614 76),(R Z5371 u124 124),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1656 u88 88),Z6475,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2966,Z4146⟩,⟨⟨(R u79 Z787 79),(R (R Z5560 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2109,(R (R (R Z6796 u24 24) u88 88) u98 98),Z2109,Z2109⟩,(R u63 Z3241 63),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5084,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5980,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u113 Z2528 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3575⟩,⟨⟨(R u65 Z440 65),Z5244,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R Z6256 u98 98),Z1495,Z1495⟩,⟨Z2768,(R (R (R Z7555 u24 24) u88 88) u118 118),Z2768,Z2768⟩,Z3813⟩,⟨⟨(R u79 Z660 79),(R Z5415 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,(R (R Z6563 u98 98) u118 118),Z1787,Z1787⟩,(R u127 Z3061 127),Z4244⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5584 u26 26) u90 90) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2189,(R Z6843 u98 98),Z2189,Z2189⟩,(R u127 Z3260 127),(R (R Z4582 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5138 u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1260 u26 26),(R Z6103 u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2545 49),(R (R Z7405 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3639⟩,⟨⟨(R u106 Z492 106),Z5299,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1529,(R (R Z6354 u24 24) u88 88),Z1529,Z1529⟩,⟨(R u127 Z2841 127),(R Z7649 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩,⟨⟨(R u70 Z711 70),(R (R Z5509 u26 26) u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1832,(R Z6611 u101 101),Z1832,Z1832⟩,(R u63 Z3128 63),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z967,(R Z5741 u124 124),Z967,Z967⟩,⟨Z2247,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2247,Z2247⟩,(R u127 Z3293 127),Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4770 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,(R Z5750 u124 124),Z974,Z974⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z7093 u24 24) u88 88) u118 118),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z5151 u100 100),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R Z1283 u90 90),(R (R Z6116 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3647⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5310 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1540,(R (R Z6366 u24 24) u88 88),Z1540,Z1540⟩,⟨(R u127 Z2852 127),(R (R Z7693 u98 98) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3868⟩,⟨⟨(R u15 Z732 15),(R (R Z5517 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),Z6656,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3154 127),(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4815 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1020 u82 82),(R Z5785 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3418⟩,⟨⟨(R u15 Z320 15),Z5195,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z6168,Z1388,Z1388⟩,⟨(R u113 Z2635 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3699⟩,⟨⟨(R u76 Z603 76),(R (R Z5337 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6416,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2932 49),(R (R Z7763 u98 98) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4018⟩,⟨⟨(R u79 Z755 79),(R (R Z5538 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2066 104),(R Z6755 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3216,(R (R (R Z4416 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4903 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1072,Z5959,Z1072,Z1072⟩,⟨(R Z2503 u110 110),(R (R Z7256 u82 82) u98 98),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3505⟩,⟨⟨(R u70 Z380 70),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1471,(R Z6216 u82 82),Z1471,Z1471⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R (R Z7528 u24 24) u88 88) u98 98),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3759⟩,⟨⟨(R u15 Z621 15),(R Z5379 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6527 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2991 u26 26) u42 42),Z4172⟩,⟨⟨(R u79 Z792 79),(R (R Z5573 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2119 106),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u127 Z3249 127),Z4524⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5104 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5994,Z1167,Z1167⟩,⟨(R u113 Z2533 113),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3614⟩,⟨⟨(R u65 Z450 65),Z5265,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,Z6275,Z1502,Z1502⟩,⟨(R Z2779 u38 38),(R (R (R Z7561 u24 24) u88 88) u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3828⟩,⟨⟨Z690,(R (R Z5423 u26 26) u90 90),Z690,Z690⟩,⟨(R Z1812 u100 100),Z6582,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3086,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z941,Z5604,Z941,Z941⟩,⟨Z2214,Z6855,Z2214,Z2214⟩,(R u63 Z3265 63),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,(R (R Z5766 u100 100) u124 124),Z984,Z984⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z7177 u82 82),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3324⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R (R Z5155 u100 100) u124 124),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1341,Z6124,Z1341,Z1341⟩,⟨Z2594,(R (R Z7489 u24 24) u88 88),Z2594,Z2594⟩,Z3658⟩,⟨⟨(R u79 Z550 79),Z5316,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1547 u90 90),(R (R Z6380 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7700,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3881⟩,⟨⟨(R u79 Z743 79),(R (R Z5521 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z6679,Z1897,Z1897⟩,(R u127 Z3165 127),(R (R (R Z4384 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4822 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5837 u124 124),Z1025,Z1025⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7222 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨(R u79 Z340 79),Z5202,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1393,Z1393⟩,⟨Z2664,(R (R Z7513 u24 24) u88 88),Z2664,Z2664⟩,Z3719⟩,⟨⟨(R u76 Z607 76),(R Z5342 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1629,(R Z6455 u98 98),Z1629,Z1629⟩,⟨(R u113 Z2947 113),Z7788,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4046⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6767,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R (R Z3227 u110 110) u118 118),Z4470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5062,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,(R Z5964 u82 82),Z1081,Z1081⟩,⟨(R u49 Z2514 49),(R Z7284 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R (R Z5231 u26 26) u90 90),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1481,(R (R Z6228 u82 82) u118 118),Z1481,Z1481⟩,⟨(R u49 Z2707 49),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u79 Z646 79),(R Z5395 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6540 u98 98) u101 101),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3018,Z4190⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5577 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2172 106),(R Z6829 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3253 127),(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5110 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1176 u88 88),Z6008,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2537 113),Z7350,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3618⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5271 u100 100),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1509,Z6284,Z1509,Z1509⟩,⟨(R u63 Z2814 63),(R (R Z7565 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3832⟩,⟨⟨(R Z695 u6 6),(R (R Z5430 u26 26) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1817,Z6590,Z1817,Z1817⟩,Z3093,Z4270⟩,⟨⟨Z951,(R Z5709 u100 100),Z951,Z951⟩,⟨Z2229,Z6882,Z2229,Z2229⟩,(R u63 Z3269 63),(R Z4688 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4789 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z995 u24 24),(R (R Z5777 u100 100) u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3357⟩,⟨⟨(R u70 Z294 70),(R Z5185 u124 124),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1351,Z6136,Z1351,Z1351⟩,⟨(R u49 Z2610 49),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3668⟩,⟨⟨(R u79 Z557 79),(R (R Z5327 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1552 u90 90),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u104 Z2891 104),(R Z7727 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),(R (R Z5528 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2009 104),(R Z6703 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3194,(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4849 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1052,Z5863,Z1052,Z1052⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7236 u82 82) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨(R u79 Z346 79),(R Z5206 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1403,(R (R Z6196 u82 82) u98 98),Z1403,Z1403⟩,⟨Z2670,(R (R Z7519 u24 24) u88 88),Z2670,Z2670⟩,Z3733⟩,⟨⟨(R u76 Z611 76),Z5367,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1653 u88 88),(R Z6464 u101 101),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2956 113),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5548 u26 26) u90 90) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2105 u42 42),(R (R Z6793 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3233 63),Z4494⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5071 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5974 u24 24) u88 88),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u113 Z2525 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3543⟩,⟨⟨(R u1 Z426 1),(R Z5237 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,Z6244,Z1492,Z1492⟩,⟨(R (R Z2750 u101 101) u118 118),(R (R (R Z7540 u24 24) u88 88) u101 101),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3774⟩,⟨⟨(R u79 Z657 79),Z5412,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z6552 u98 98),Z1765,Z1765⟩,(R u63 Z3037 63),(R Z4216 u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5581 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6836,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,(R u127 Z3257 127),(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5114 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z6022 u118 118),Z1181,Z1181⟩,⟨(R u49 Z2542 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3633⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z5275 u100 100) u124 124),(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1516,(R (R Z6294 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u127 Z2834 127),(R Z7633 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩,⟨⟨(R u70 Z705 70),(R Z5469 u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1826,Z6598,Z1826,Z1826⟩,Z3097,Z4290⟩,⟨⟨Z964,(R Z5714 u100 100),Z964,Z964⟩,⟨Z2240,(R (R Z7068 u24 24) u88 88),Z2240,Z2240⟩,(R u63 Z3273 63),Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4799 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R (R Z5781 u100 100) u124 124),Z1016,Z1016⟩,⟨Z2351,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2351,Z2351⟩,Z3397⟩,⟨⟨(R u15 Z308 15),Z5191,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R Z6155 u110 110),Z1375,Z1375⟩,⟨(R u113 Z2624 113),(R (R (R Z7504 u24 24) u88 88) u101 101),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3683⟩,⟨⟨(R u76 Z599 76),(R (R Z5332 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6399 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2914 49),(R (R Z7739 u98 98) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3198,(R (R Z4408 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4864 u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1063,Z5870,Z1063,Z1063⟩,⟨(R Z2478 u40 40),(R (R Z7248 u82 82) u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3493⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z5218,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u76 Z1428 76),(R (R Z6204 u82 82) u101 101),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R (R Z7523 u24 24) u88 88) u98 98) u101 101),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3745⟩,⟨⟨(R u76 Z615 76),Z5372,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1657 u88 88),Z6476,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2976,(R Z4150 u100 100)⟩,⟨⟨(R u79 Z788 79),(R (R Z5562 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2110 106),(R (R Z6797 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3244 63),Z4510⟩⟩,⟨⟨⟨Z139,(R Z5086 u124 124),Z139,Z139⟩,⟨Z1129,Z5983,Z1129,Z1129⟩,⟨(R u113 Z2529 113),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589⟩,⟨⟨(R u65 Z441 65),Z5247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z6260,Z1496,Z1496⟩,⟨(R Z2774 u38 38),(R (R (R Z7557 u24 24) u88 88) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3817⟩,⟨⟨Z669,(R Z5417 u124 124),Z669,Z669⟩,⟨Z1788,(R (R Z6564 u98 98) u118 118),Z1788,Z1788⟩,(R u127 Z3062 127),(R Z4248 u124 124)⟩,⟨⟨(R Z889 u26 26),(R (R Z5585 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2191,(R (R Z6846 u98 98) u118 118),Z2191,Z2191⟩,(R u127 Z3261 127),(R (R Z4584 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5143,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R Z6104 u82 82),Z1273,Z1273⟩,⟨(R u49 Z2546 49),(R (R Z7406 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3641⟩,⟨⟨(R u76 Z496 76),(R Z5301 u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1530,(R (R Z6356 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u127 Z2846 127),Z7657,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3862⟩,⟨⟨(R u70 Z714 70),(R (R Z5510 u26 26) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1833,(R Z6612 u101 101),Z1833,Z1833⟩,(R u63 Z3140 63),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨Z969,Z5746,Z969,Z969⟩,⟨Z2248,(R (R Z7086 u24 24) u88 88),Z2248,Z2248⟩,(R u127 Z3294 127),Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R Z5752 u124 124),Z978,Z978⟩,⟨(R u106 Z2269 106),(R (R Z7094 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3317⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z5152 u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1285 u90 90),Z6119,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2551 49),Z7423,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3649⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5311,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1541,(R (R Z6367 u24 24) u88 88),Z1541,Z1541⟩,⟨Z2855,(R Z7694 u98 98),Z2855,Z2855⟩,Z3874⟩,⟨⟨(R u15 Z735 15),(R (R Z5518 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R Z6660 u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3162 127),(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),(R (R Z5786 u100 100) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2401,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2401,Z2401⟩,Z3420⟩,⟨⟨(R u79 Z328 79),Z5197,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,(R Z6172 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2636 113),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3701⟩,⟨⟨(R u76 Z604 76),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1606,Z6428,Z1606,Z1606⟩,⟨(R u113 Z2940 113),(R (R Z7766 u98 98) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4026⟩,⟨⟨(R u79 Z757 79),(R (R Z5539 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6759 u82 82),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R (R Z3224 u110 110) u118 118),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5057,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1074,Z5960,Z1074,Z1074⟩,⟨(R u49 Z2509 49),(R Z7260 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3510⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R (R Z5227 u26 26) u90 90),(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨Z1478,(R (R Z6219 u82 82) u110 110),Z1478,Z1478⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3760⟩,⟨⟨(R u15 Z622 15),(R (R Z5380 u100 100) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6535 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u106 Z2997 106),Z4174⟩,⟨⟨(R u79 Z794 79),(R (R Z5574 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2135,(R (R Z6805 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3250 127),Z4534⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1168,Z5996,Z1168,Z1168⟩,⟨(R u113 Z2534 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3615⟩,⟨⟨(R u65 Z452 65),(R Z5266 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z6276,Z1503,Z1503⟩,⟨Z2806,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),Z2806,Z2806⟩,Z3829⟩,⟨⟨(R Z692 u6 6),(R (R Z5427 u26 26) u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1813 u100 100),Z6583,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3087,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z948,(R Z5609 u100 100),Z948,Z948⟩,⟨Z2217,Z6875,Z2217,Z2217⟩,(R u63 Z3266 63),Z4678⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z5767 u100 100),Z985,Z985⟩,⟨Z2300,(R Z7185 u82 82),Z2300,Z2300⟩,Z3326⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z5156 u100 100),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1343,(R Z6131 u98 98),Z1343,Z1343⟩,⟨(R u49 Z2597 49),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3661⟩,⟨⟨(R u79 Z551 79),(R Z5317 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1548 u90 90),(R (R Z6382 u24 24) u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7702,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3884⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R Z6683 u118 118),Z1977,Z1977⟩,(R u127 Z3166 127),(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4823 u26 26) u90 90),Z35,Z35⟩,⟨Z1046,(R Z5855 u124 124),Z1046,Z1046⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7227 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨(R u79 Z341 79),Z5203,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R Z6184 u82 82),Z1394,Z1394⟩,⟨Z2665,(R (R (R Z7514 u24 24) u88 88) u101 101),Z2665,Z2665⟩,Z3725⟩,⟨⟨(R u76 Z608 76),Z5348,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1630 u24 24),(R Z6456 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2952 113),(R Z7789 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4122⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,(R (R Z3228 u110 110) u118 118),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5063 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1083,Z5967,Z1083,Z1083⟩,⟨(R u49 Z2515 49),(R (R Z7285 u82 82) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3538⟩,⟨⟨Z406,(R (R Z5232 u26 26) u90 90),Z406,Z406⟩,⟨Z1482,(R Z6232 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2719 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩,⟨⟨(R u79 Z647 79),Z5396,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1735 u38 38),(R Z6547 u98 98),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z3019 63),Z4192⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5578 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2178 106),Z6830,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3254 127),(R Z4566 u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5111 u26 26) u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1177 u88 88),Z6011,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2538 113),(R Z7351 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3619⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z5272 u100 100),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1510,(R Z6287 u118 118),Z1510,Z1510⟩,⟨(R u63 Z2815 63),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3842⟩,⟨⟨(R Z697 u6 6),(R Z5454 u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1820,Z6591,Z1820,Z1820⟩,Z3094,(R Z4274 u100 100)⟩,⟨⟨Z952,(R Z5711 u100 100),Z952,Z952⟩,⟨Z2236,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2236,Z2236⟩,(R u63 Z3270 63),Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R Z5778 u100 100),Z1004,Z1004⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3359⟩,⟨⟨Z300,Z5187,Z300,Z300⟩,⟨Z1366,(R Z6139 u101 101),Z1366,Z1366⟩,⟨(R u113 Z2621 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3670⟩,⟨⟨(R u76 Z593 76),(R (R Z5328 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 Z2902 104),(R Z7730 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3978⟩,⟨⟨(R u79 Z748 79),(R (R Z5529 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2010 104),(R Z6712 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3195,(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4860 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,(R Z5864 u124 124),Z1053,Z1053⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7244 u82 82) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3488⟩,⟨⟨Z349,Z5207,Z349,Z349⟩,⟨Z1412,(R Z6199 u82 82),Z1412,Z1412⟩,⟨Z2671,(R (R (R Z7520 u24 24) u88 88) u118 118),Z2671,Z2671⟩,Z3735⟩,⟨⟨(R u76 Z612 76),Z5369,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1654 u88 88),Z6471,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2958 113),Z4138⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2107 u42 42),(R (R Z6794 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3234 63),Z4496⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5074 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z5975 u24 24) u88 88),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553⟩,⟨⟨(R u65 Z434 65),Z5241,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z6248,Z1493,Z1493⟩,⟨Z2755,(R (R (R (R Z7542 u24 24) u88 88) u101 101) u110 110),Z2755,Z2755⟩,Z3794⟩,⟨⟨(R u79 Z658 79),(R Z5413 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,(R (R Z6555 u98 98) u110 110),Z1770,Z1770⟩,(R u127 Z3056 127),Z4236⟩,⟨⟨(R Z886 u26 26),(R (R (R Z5582 u26 26) u90 90) u124 124),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z6837 u118 118),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,(R u127 Z3258 127),(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5116,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1256 u26 26),(R Z6023 u118 118),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2543 49),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3635⟩,⟨⟨(R u76 Z486 76),(R Z5276 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1520,(R Z6343 u118 118),Z1520,Z1520⟩,⟨(R u127 Z2837 127),(R Z7641 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3858⟩,⟨⟨(R u70 Z708 70),(R (R Z5471 u100 100) u124 124),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1827,Z6600,Z1827,Z1827⟩,Z3124,Z4298⟩,⟨⟨Z965,(R (R Z5715 u100 100) u124 124),Z965,Z965⟩,⟨Z2241,(R (R Z7083 u24 24) u88 88),Z2241,Z2241⟩,(R u63 Z3274 63),(R Z4714 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4803 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5782 u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2352,(R (R (R (R Z7207 u24 24) u82 82) u88 88) u101 101),Z2352,Z2352⟩,Z3399⟩,⟨⟨(R u15 Z309 15),(R Z5192 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z6159,Z1376,Z1376⟩,⟨(R u113 Z2632 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3684⟩,⟨⟨(R u76 Z600 76),(R (R Z5334 u26 26) u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6400 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2920 49),(R Z7740 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4002⟩,⟨⟨(R u79 Z752 79),(R (R Z5534 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6752 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,Z3200,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4865 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R Z5871 u124 124),Z1064,Z1064⟩,⟨(R Z2479 u40 40),(R (R Z7252 u82 82) u98 98),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3495⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z5222 u26 26) u90 90),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R u76 Z1437 76),(R Z6211 u82 82),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2695 u124 124),(R (R (R Z7525 u24 24) u88 88) u98 98),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3746⟩,⟨⟨(R u76 Z616 76),(R Z5376 u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6480 u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2988 u26 26) u42 42),Z4158⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5563 u26 26) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u106 Z2112 106),(R (R Z6801 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3245 63),Z4512⟩⟩,⟨⟨⟨Z141,(R (R Z5088 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1150 u24 24),Z5986,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨(R u65 Z446 65),(R Z5258 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R Z6263 u101 101),Z1497,Z1497⟩,⟨(R Z2776 u38 38),(R (R Z7558 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3823⟩,⟨⟨Z671,(R (R Z5419 u26 26) u90 90),Z671,Z671⟩,⟨Z1789,(R Z6568 u98 98),Z1789,Z1789⟩,(R u127 Z3063 127),Z4250⟩,⟨⟨Z917,(R (R (R Z5586 u26 26) u90 90) u124 124),Z917,Z917⟩,⟨Z2197,(R Z6847 u98 98),Z2197,Z2197⟩,(R u127 Z3262 127),(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5144,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,Z6107,Z1274,Z1274⟩,⟨(R u49 Z2547 49),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3642⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z5307,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1534,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1534,Z1534⟩,⟨(R u127 Z2847 127),Z7679,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3863⟩,⟨⟨(R Z720 u110 110),(R (R (R Z5511 u26 26) u90 90) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1834,(R (R Z6615 u101 101) u110 110),Z1834,Z1834⟩,(R u127 Z3151 127),Z4324⟩,⟨⟨Z970,Z5747,Z970,Z970⟩,⟨Z2250,(R (R (R Z7087 u24 24) u88 88) u101 101),Z2250,Z2250⟩,(R u127 Z3298 127),(R (R Z4754 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4774 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R Z5762 u100 100),Z979,Z979⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3318⟩,⟨⟨(R u70 Z287 70),(R Z5153 u100 100),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1286 u90 90),Z6120,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2569 113),Z7425,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3654⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5312 u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1542,(R (R Z6368 u24 24) u88 88),Z1542,Z1542⟩,⟨Z2859,(R (R Z7695 u98 98) u118 118),Z2859,Z2859⟩,Z3875⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),Z6663,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3163 127),(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4820 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5788 u100 100) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z331 79),(R Z5198 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1390,Z1390⟩,⟨Z2647,(R (R Z7511 u24 24) u88 88),Z2647,Z2647⟩,Z3703⟩,⟨⟨(R u76 Z605 76),(R (R Z5339 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1627 u24 24),Z6432,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2943 113),(R Z7767 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4030⟩,⟨⟨Z758,(R (R (R Z5540 u26 26) u90 90) u124 124),Z758,Z758⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6761 u82 82),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R Z3225 u118 118),(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5059 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R Z5962 u82 82),Z1075,Z1075⟩,⟨(R u49 Z2510 49),(R (R Z7267 u82 82) u101 101),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3525⟩,⟨⟨(R u70 Z390 70),(R (R Z5229 u26 26) u90 90),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1479,(R Z6223 u82 82),Z1479,Z1479⟩,⟨Z2700,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2700,Z2700⟩,Z3761⟩,⟨⟨(R u15 Z634 15),(R Z5381 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6536 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u106 Z3008 106),Z4176⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2165 106),Z6824,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3251 127),Z4538⟩⟩,⟨⟨⟨Z173,(R (R Z5107 u26 26) u90 90),Z173,Z173⟩,⟨Z1171,(R Z5999 u101 101),Z1171,Z1171⟩,⟨(R u113 Z2535 113),Z7340,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3616⟩,⟨⟨Z455,Z5267,Z455,Z455⟩,⟨Z1504,(R Z6280 u110 110),Z1504,Z1504⟩,⟨(R u63 Z2808 63),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3830⟩,⟨⟨(R Z693 u6 6),(R (R Z5428 u26 26) u90 90),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1814 u100 100),Z6584,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3091,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z949,(R (R Z5615 u100 100) u124 124),Z949,Z949⟩,⟨Z2218,(R Z6876 u118 118),Z2218,Z2218⟩,(R u63 Z3267 63),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4785 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5774 u100 100),Z986,Z986⟩,⟨Z2318,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2318,Z2318⟩,Z3352⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R Z5181 u124 124),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1349,(R Z6132 u98 98),Z1349,Z1349⟩,⟨(R u49 Z2598 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3663⟩,⟨⟨(R u79 Z555 79),Z5323,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1549 u90 90),(R (R Z6383 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7708 u101 101) u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3885⟩,⟨⟨(R u79 Z745 79),(R (R Z5524 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1999 u40 40),(R Z6684 u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3175,(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1048,Z5859,Z1048,Z1048⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7233 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3463⟩,⟨⟨(R u79 Z343 79),Z5204,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R Z6187 u82 82),Z1399,Z1399⟩,⟨Z2666,(R (R Z7517 u24 24) u88 88),Z2666,Z2666⟩,Z3726⟩,⟨⟨(R u76 Z609 76),(R Z5363 u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1631 u24 24),Z6460,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2953 113),(R Z7791 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4126⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,Z6776,Z2095,Z2095⟩,(R (R Z3229 u110 110) u118 118),Z4482⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5068,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1085,Z5968,Z1085,Z1085⟩,⟨(R u49 Z2518 49),(R (R Z7290 u82 82) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3540⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1483,(R (R Z6238 u24 24) u88 88),Z1483,Z1483⟩,⟨(R u113 Z2739 113),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨(R u79 Z648 79),Z5404,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1736 u42 42),(R Z6548 u98 98),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u63 Z3024 63),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),Z6834,(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,(R u127 Z3255 127),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5112 u26 26) u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1179 u88 88),Z6012,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2540 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3620⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z5273 u100 100),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1514,(R Z6288 u118 118),Z1514,Z1514⟩,⟨(R u63 Z2823 63),(R Z7578 u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3847⟩,⟨⟨(R u70 Z702 70),(R Z5465 u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1821,(R Z6595 u118 118),Z1821,Z1821⟩,Z3095,(R Z4276 u100 100)⟩,⟨⟨Z953,(R Z5712 u100 100),Z953,Z953⟩,⟨Z2237,(R Z7040 u82 82),Z2237,Z2237⟩,(R u63 Z3271 63),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4797 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R Z5779 u100 100),Z1005,Z1005⟩,⟨(R Z2344 u110 110),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3392⟩,⟨⟨(R u15 Z302 15),(R Z5188 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1369,Z6147,Z1369,Z1369⟩,⟨(R u113 Z2622 113),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3680⟩,⟨⟨(R u76 Z594 76),(R (R Z5329 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7731,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3986⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2013 104),(R (R Z6734 u24 24) u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3196,(R (R Z4405 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4862 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,Z5867,Z1057,Z1057⟩,⟨Z2454,(R Z7245 u82 82),Z2454,Z2454⟩,Z3489⟩,⟨⟨Z353,(R (R Z5208 u26 26) u90 90),Z353,Z353⟩,⟨Z1425,(R Z6200 u82 82),Z1425,Z1425⟩,⟨Z2680,(R (R Z7521 u24 24) u88 88),Z2680,Z2680⟩,Z3739⟩,⟨⟨(R u76 Z613 76),Z5370,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1655,Z6472,Z1655,Z1655⟩,Z2965,Z4142⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2108 u42 42),(R (R Z6795 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3238 63),Z4498⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5078 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),(R (R Z5976 u24 24) u88 88),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u113 Z2527 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3572⟩,⟨⟨(R u65 Z437 65),Z5243,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R Z6255 u98 98),Z1494,Z1494⟩,⟨Z2764,(R (R (R (R Z7544 u24 24) u88 88) u101 101) u118 118),Z2764,Z2764⟩,Z3799⟩,⟨⟨(R u79 Z659 79),Z5414,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,(R Z6559 u98 98),Z1786,Z1786⟩,(R u127 Z3057 127),Z4238⟩,⟨⟨Z887,(R (R Z5583 u26 26) u90 90),Z887,Z887⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),Z6838,(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,(R u127 Z3259 127),(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5125 u124 124),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1259 u26 26),(R Z6024 u118 118),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2544 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3637⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z5288,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1528,(R (R Z6352 u24 24) u88 88),Z1528,Z1528⟩,⟨(R u127 Z2840 127),(R Z7643 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩,⟨⟨Z709,(R Z5508 u124 124),Z709,Z709⟩,⟨Z1828,(R Z6607 u101 101),Z1828,Z1828⟩,(R u63 Z3127 63),Z4310⟩,⟨⟨Z966,(R Z5716 u100 100),Z966,Z966⟩,⟨Z2242,(R (R Z7084 u24 24) u88 88),Z2242,Z2242⟩,(R u127 Z3292 127),(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4813 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5783 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2358,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2358,Z2358⟩,Z3412⟩,⟨⟨(R u15 Z315 15),Z5193,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,(R Z6163 u118 118),Z1381,Z1381⟩,⟨(R u113 Z2633 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3686⟩,⟨⟨(R u76 Z601 76),(R (R Z5335 u26 26) u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6404,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2921 49),(R Z7760 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4006⟩,⟨⟨(R u79 Z753 79),(R (R Z5536 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6753 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,Z3201,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4866 u100 100) u124 124),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1070,(R Z5872 u124 124),Z1070,Z1070⟩,⟨(R u104 Z2497 104),(R (R Z7254 u82 82) u98 98),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3496⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5223 u26 26) u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6212 u82 82),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2696 u100 100),(R (R (R Z7526 u24 24) u88 88) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3756⟩,⟨⟨(R u76 Z617 76),(R Z5377 u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6483,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2989 u26 26) u42 42),Z4166⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 Z2113 106),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3247 63),(R Z4516 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R Z5102 u26 26) u90 90),Z160,Z160⟩,⟨(R Z1153 u24 24),(R Z5991 u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2531 113),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3596⟩,⟨⟨(R u65 Z447 65),Z5262,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z6271,Z1499,Z1499⟩,⟨(R Z2777 u38 38),(R (R (R Z7559 u24 24) u88 88) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3826⟩,⟨⟨Z678,(R (R Z5420 u26 26) u90 90),Z678,Z678⟩,⟨Z1791,(R Z6571 u101 101),Z1791,Z1791⟩,(R Z3068 u124 124),Z4252⟩,⟨⟨Z922,(R Z5598 u100 100),Z922,Z922⟩,⟨Z2204,Z6851,Z2204,Z2204⟩,(R u127 Z3263 127),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),(R Z5146 u124 124),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1280,Z6108,Z1280,Z1280⟩,⟨(R u49 Z2548 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3644⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z5308 u124 124),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1535,(R (R (R Z6363 u24 24) u88 88) u98 98),Z1535,Z1535⟩,⟨(R u127 Z2849 127),(R Z7688 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩,⟨⟨(R u15 Z726 15),(R (R Z5513 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1838,(R (R Z6623 u101 101) u118 118),Z1838,Z1838⟩,(R u127 Z3152 127),(R (R Z4372 u26 26) u90 90)⟩,⟨⟨Z972,(R Z5748 u124 124),Z972,Z972⟩,⟨Z2259,(R (R Z7090 u24 24) u88 88),Z2259,Z2259⟩,(R u127 Z3299 127),(R Z4758 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24964 ok24964)

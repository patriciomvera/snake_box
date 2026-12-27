import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s30102 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 878297595318222876) (lf 891820490975920188) (lf 155655)) (node (lf 31338833158153) (lf 131948912214032) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 100060658925622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 111063828521034) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 107214598045750) (lf 13624270987) (lf 13624270987)) (node (lf 4362461201) (lf 85770229055516) (lf 4362461201) (lf 4362461201)) (node (lf 12618104422856248672278) (lf 117653516222528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 115457138689183988937637950) (lf 9002857859474782650376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 1008919577168183374) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 981877083783888936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1080981565829988428) (lf 1843423) (lf 1843423)) (node (lf 3326251) (lf 6936777493816350752788) (lf 3326251) (lf 3326251))) (node (node (lf 221199) (lf 1116987273641295888) (lf 221199) (lf 221199)) (node (lf 516143) (lf 927836089560449068) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 1044957718492545036) (lf 7181262891) (lf 7181262891)) (node (lf 3514795) (lf 1098987168514752548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 878297596123529256) (lf 990900782826750022) (lf 7158066364012550996100)) (node (lf 1400875) (lf 6346436651858344083484) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1008906378532257846) (lf 1712209) (lf 1712209)) (node (lf 66528306077753) (lf 1099000917913403462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 774704907278172292) (lf 927848738104918074) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959873587) (lf 6420241649148895789096) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1117024657037197376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 9002677717688710758412) (lf 2105473) (lf 2105473))) (node (node (lf 1515657) (lf 117660831416406) (lf 1515657) (lf 1515657)) (node (lf 16711622839) (lf 92367298920488) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 909834886801080340) (lf 3375425) (lf 3375425))) (node (node (lf 1564815) (lf 100061195714576) (lf 1564815) (lf 1564815)) (node (lf 13222035588) (lf 8264979110216524578862) (lf 13222035588) (lf 13222035588)) (node (lf 1957999) (lf 105014500835364) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 909834888009039910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 1098999268511744092) (lf 2617319431)) (node (lf 3020251173) (lf 7895981168451274506268) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192777) (lf 1116994970222919738) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114361) (lf 6936606350433440595976) (lf 16712114361) (lf 16712114361))) (node (node (lf 1140957193) (lf 123156241842240) (lf 1140957193) (lf 1140957193)) (node (lf 7852236851) (lf 8043564134837543878696) (lf 7852236851) (lf 7852236851)) (node (lf 53332555817045) (lf 123151745450056) (lf 53332555817045) (lf 53332555817045)) (node (lf 3219847) (lf 882806691430072332) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 783712100156669968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 9150368781461153497132) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 1008923972597448790) (lf 7852564517) (lf 7852564517)) (node (lf 3260747) (lf 936839987327189028) (lf 3260747) (lf 3260747))) (node (node (lf 1466531) (lf 117653516058640) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 1080959575597318190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323209296) (lf 1004403883113906214) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 107212852920336) (lf 7674674294856513683506) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 40134926016521) (lf 927848737299611694) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 837755296893321244) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 119852807815232) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1130536563082215610) (lf 882796795556839432) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14161240211) (lf 131954482479176) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8855274917277769089064) (lf 1499191) (lf 1499191)) (node (lf 68725718556749) (lf 136347764326472) (lf 68725718556749) (lf 68725718556749)) (node (lf 3473693) (lf 8117477196528920117260) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682637) (lf 92364614205456) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 94563637723180) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642313) (lf 860268902083624972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 107764488011812) (lf 3424597) (lf 3424597))) (node (node (lf 8486322021408760414342) (lf 5637767184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1116988373153251374) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275)) (node (lf 113260637044752) (lf 891820490707484728) (lf 113260637044752) (lf 113260637044752))))) (node (node (node (node (lf 1204357) (lf 107212853280796) (lf 990899682778251324) (lf 1204357)) (node (lf 7046897705) (lf 1008923970718318608) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967751) (lf 1008906378532094006) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130803) (lf 122609506746448) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 107214598209590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020234769) (lf 1116978477548535836) (lf 3020234769) (lf 3020234769)) (node (lf 14430134423) (lf 136347495596096) (lf 14430134423) (lf 14430134423)) (node (lf 2105567) (lf 990899679288590344) (lf 2105567) (lf 2105567))) (node (node (lf 1237141) (lf 113262784905294) (lf 1237141) (lf 1237141)) (node (lf 4362543159) (lf 92367298822184) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 119855089664076) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 8560090972305744085012) (lf 3244337) (lf 3244337))) (node (node (lf 1319067) (lf 95661806960656) (lf 1319067) (lf 1319067)) (node (lf 4362575929) (lf 8265123224305089069100) (lf 4362575929) (lf 4362575929)) (node (lf 1925291) (lf 860290892853379092) (lf 1925291) (lf 1925291)) (node (lf 3211625) (lf 1098992666072973348) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483101701) (lf 92369916002344) (lf 945866985576218698) (lf 2483101701)) (node (lf 96218878664843) (lf 756690504137375772) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523155985) (lf 102259413745722) (lf 44535523155985) (lf 44535523155985)) (node (lf 13872496543863466164280) (lf 990906280049344592) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 774704907278172292) (lf 1116999922454822970) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213598867) (lf 774711499716657192) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 5637767240) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 107761535057932) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 1117012567442522202) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487963) (lf 9150593959243499175976) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925351) (lf 9150593980134220103758) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 1044942875622440980) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 1116992771199516688) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 95662612414510) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194347) (lf 105015708942372) (lf 16175194347) (lf 16175194347)) (node (lf 3391869) (lf 1098986072358944806) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134560903) (lf 1116999921515298860) (lf 9003002008747719229510) (lf 10134560903)) (node (lf 4094009381) (lf 9150359765465805717532) (lf 4094009381) (lf 4094009381)) (node (lf 101553901350691461298487312) (lf 102262903504954) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712016057) (lf 882786899952041992) (lf 16712016057) (lf 16712016057))) (node (node (lf 82209907356971112272592904) (lf 136352529055808) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094107685) (lf 783718702461075496) (lf 4094107685) (lf 4094107685)) (node (lf 51133398294605) (lf 981902372551442504) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211529) (lf 7674692288364302270476) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 85767007469584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 9150404810258172526636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 1008926171620704346) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 107763548373028) (lf 3391821) (lf 3391821))) (node (node (lf 88859811084653856798556166) (lf 136347495432208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 95663149383726) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248952553) (lf 1098983323579875366) (lf 17248952553) (lf 17248952553)) (node (lf 95668450738192) (lf 9002857882564526833714) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 9740205152083120300036) (lf 963877534318641198) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 855780147877691534) (lf 837755300919853084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 8322089024) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852675792889672658288700) (lf 882798994580127752) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5704491029) (lf 113262784528460) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 92364077531176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 1008919572671742028) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440927) (lf 801722100888141844) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730837) (lf 1116985074618007568) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 94566322077740) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820840) (lf 76972189581324) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473751) (lf 1098979471933243428) (lf 3473751) (lf 3473751))) (node (node (lf 31338833174565) (lf 131948912148496) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132727140427) (lf 9150548926545760272430) (lf 51132727140427) (lf 51132727140427)) (node (lf 16309182643) (lf 1004411580903374904) (lf 16309182643) (lf 16309182643)) (node (lf 117660831105040) (lf 990899682509815864) (lf 117660831105040) (lf 117660831105040))))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 8117477222917199183932) (lf 1204359)) (node (lf 128105521160359) (lf 1008926169741606928) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 100060658991158) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 120959433171036) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 1080971125167358006) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583670289) (lf 1008892084881096732) (lf 7583670289) (lf 7583670289)) (node (lf 16711950551) (lf 1117010363385823296) (lf 16711950551) (lf 16711950551)) (node (lf 2056415) (lf 8117504215927661133832) (lf 2056415) (lf 2056415))) (node (node (lf 10805747849) (lf 123158389325908) (lf 10805747849) (lf 10805747849)) (node (lf 66524816023607) (lf 1080956277062467624) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 1117024657037197388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424567) (lf 7674674278363839266836) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 963865983540641808) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 819750794793762862) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 122608701046804) (lf 16846250155) (lf 16846250155)) (node (lf 3482023) (lf 1099005860212703268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 927848736896958504) (lf 945870284111102032) (lf 9463472261)) (node (lf 102816082649227) (lf 756690507627036700) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 981886979388473402) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130805) (lf 1044957723190165586) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301739535) (lf 13086851136) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 8855211866882985787432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 131948912148552) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 882796795825274892) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 1117015863829921888) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 6715398563727063498796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 119855089664084) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 7748569341049868779540) (lf 3342663) (lf 3342663))) (node (node (lf 1319069) (lf 102260219002896) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 1008901980485582894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 14966882340) (lf 16040943823) (lf 16040943823)) (node (lf 3539325) (lf 9002839863767970807850) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355835527) (lf 878304193596047406) (lf 9003002010946742485066) (lf 13355835527)) (node (lf 12684992683) (lf 7600842270470639566876) (lf 12684992683) (lf 12684992683)) (node (lf 15034097870) (lf 8265105217603160948794) (lf 15034097870) (lf 15034097870)) (node (lf 8389615707) (lf 801715503818375176) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 13086851144) (lf 5570453523) (lf 5570453523)) (node (lf 7852204069) (lf 819747496795750440) (lf 7852204069) (lf 7852204069)) (node (lf 51133398229021) (lf 117656066375752) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178765) (lf 909834886264209420) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 85770228695056) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 94563100786732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257831) (lf 105015977697340) (lf 15638257831) (lf 15638257831)) (node (lf 3440975) (lf 828760191729549348) (lf 3440975) (lf 3440975))) (node (node (lf 127005338443943) (lf 5637734416) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 95665833738286) (lf 1663051) (lf 1663051)) (node (lf 1153054011731804368) (lf 1004423674591936554) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 102265520603152) (lf 9002902918560800620594) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 2885787659) (lf 1008913530592428078) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 1008892084880932892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 119852807848000) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056891) (lf 882806691161636872) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 119859854393420) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1008898681950699560) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160135155868) (lf 117653516222540) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227941) (lf 891794094777729044) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939732) (lf 837764092583575568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 981879282807177260) (lf 103916399599773) (lf 103916399599773)) (node (lf 132506789404841) (lf 846753702135431180) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473755) (lf 1098981670956531748) (lf 3473755) (lf 3473755))) (node (node (lf 2751782921) (lf 963883575726948368) (lf 2751782921) (lf 2751782921)) (node (lf 1495245659191222346) (lf 9150593962542034059310) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 8389599349) (lf 107764958855228) (lf 8389599349) (lf 8389599349)) (node (lf 123158389325840) (lf 9002902921859335503928) (lf 123158389325840) (lf 123158389325840))))) (node (node (node (node (lf 1335435) (lf 1116999920441557020) (lf 9003002003250161090620) (lf 1335435)) (node (lf 127555698237606) (lf 123153624596496) (lf 127555698237606) (lf 127555698237606)) (node (lf 8191291231262545068174) (lf 1008906378532192310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 127558315704424) (lf 16577650871) (lf 16577650871))) (node (node (lf 80999653353768227677749252) (lf 107214866481210) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583834129) (lf 8265123215508996046876) (lf 7583834129) (lf 7583834129)) (node (lf 16644833494) (lf 119855089664064) (lf 16644833494) (lf 16644833494)) (node (lf 2023615) (lf 666609713080860684) (lf 2023615) (lf 2023615))) (node (node (lf 1515669) (lf 981902379597906006) (lf 1515669) (lf 1515669)) (node (lf 8120639529) (lf 927833890537193512) (lf 8120639529) (lf 8120639529)) (node (lf 15101304993) (lf 981897974504915022) (lf 15101304993) (lf 15101304993)) (node (lf 3440955) (lf 7674692292762348781588) (lf 3440955) (lf 3440955))) (node (node (lf 1826971) (lf 95665833492496) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 8855256906177794457646) (lf 1630403) (lf 1630403)) (node (lf 16108044460) (lf 990873288258060308) (lf 16108044460) (lf 16108044460)) (node (lf 3424633) (lf 7674674288259443916838) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 1008913530189774888) (lf 990907379896516690) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 774704902110019612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388905489) (lf 102262903406650) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303956283625) (lf 5460866824533992112136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745222791) (lf 117658683621440) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 783718698434543656) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 1008919572671742024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 7674611223571009454092) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 131954482577520) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 783720898263105580) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 136347764326484) (lf 1990819) (lf 1990819)) (node (lf 3490121) (lf 9003056024455457079316) (lf 3490121) (lf 3490121))) (node (node (lf 319523) (lf 4832362512) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 95662612480046) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040714415) (lf 134153237332004) (lf 16040714415) (lf 16040714415)) (node (lf 3441023) (lf 936856486041747498) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7305658333200028598407) (lf 107214061240366) (lf 9003002014245277368400) (lf 7305658333200028598407)) (node (lf 1433647) (lf 783712105391308828) (lf 1433647) (lf 1433647)) (node (lf 16107962577) (lf 5100863552) (lf 16107962577) (lf 16107962577)) (node (lf 16846315707) (lf 990866690986508296) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 117660831105096) (lf 14161191059) (lf 14161191059)) (node (lf 7852236821) (lf 837761894499958824) (lf 7852236821) (lf 7852236821)) (node (lf 53332555767837) (lf 1117015860944044104) (lf 53332555767837) (lf 53332555767837)) (node (lf 3457297) (lf 1044942875085570060) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730843) (lf 837761893560287248) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 1080958476085624876) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 107764958429192) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 936846584397053988) (lf 3244369) (lf 3244369))) (node (node (lf 127005875364007) (lf 131948912115728) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 927837189072076846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577896691) (lf 107764085678130) (lf 16577896691) (lf 16577896691)) (node (lf 10939334672) (lf 882808893406150712) (lf 10939334672) (lf 10939334672)))) (node (node (node (lf 10403029131) (lf 1116999921649516590) (lf 10403029131) (lf 10403029131)) (node (lf 7583686701) (lf 85767007830044) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158293) (lf 8322121792) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007735) (lf 9002839845076273135624) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 13087244364) (lf 1499287) (lf 1499287)) (node (lf 100617327796375) (lf 92364077596712) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 136347495596108) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 1044916484390027284) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 94563637493776) (lf 270363) (lf 270363)) (node (lf 12684984476) (lf 94566322110508) (lf 12684984476) (lf 12684984476)) (node (lf 131957033582760) (lf 1004411577950584844) (lf 131957033582760) (lf 131957033582760)) (node (lf 3408225) (lf 115461874925604) (lf 3408225) (lf 3408225))) (node (node (lf 57727112241161) (lf 113258019799056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1116988373421981742) (lf 1695823) (lf 1695823)) (node (lf 16645005554) (lf 1004423675799896124) (lf 16645005554) (lf 16645005554)) (node (lf 136352529055760) (lf 9002947957855609290808) (lf 136352529055760) (lf 136352529055760)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878301993364799516) (lf 909834889485434940) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 136347495596048) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858300615) (lf 927841584031465526) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147479) (lf 122609104093258) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 107214598111286) (lf 11476885643) (lf 11476885643)) (node (lf 7583834159) (lf 85767544733724) (lf 7583834159) (lf 7583834159)) (node (lf 12618104422856248573974) (lf 119852807913536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105595) (lf 891820487486259208) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 1008898681950765096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1117010363385823308) (lf 1827035) (lf 1827035)) (node (lf 3359023) (lf 882803393432010772) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 94566321848336) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 1008900880974118956) (lf 1564859) (lf 1564859)) (node (lf 1958123) (lf 105013292859412) (lf 1958123) (lf 1958123)) (node (lf 3539297) (lf 1044946171204288548) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 878301994170105896) (lf 1044943978355294278) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 6420223628153316507676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 1116992771199762486) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872528070710259515496) (lf 1004417079669555274) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771370446980) (lf 107214866645050) (lf 85771370446980) (lf 85771370446980)) (node (lf 102816619585683) (lf 6715389554328785485864) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 131949717749824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 765688905285795852) (lf 8658067577) (lf 8658067577))) (node (node (lf 828750302433935496) (lf 1008926174237950042) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622825) (lf 8265123222106065813544) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 963883578277150798) (lf 876645) (lf 876645)) (node (lf 3408193) (lf 936856484565352468) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 963870381587218448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13222035588) (lf 9150422825756193669166) (lf 13222035588) (lf 13222035588)) (node (lf 7584211023) (lf 122606686879780) (lf 7584211023) (lf 7584211023)) (node (lf 3187075) (lf 936856485773312038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 94568939257900) (lf 1099005865581510760) (lf 4764803079)) (node (lf 4094009387) (lf 8043555121041219354652) (lf 4094009387) (lf 4094009387)) (node (lf 53331750363153) (lf 102262903472186) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018089) (lf 882782501905465352) (lf 17249018089) (lf 17249018089))) (node (node (lf 44531361882121) (lf 123158389325888) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422855189) (lf 8264925063722461151272) (lf 3422855189) (lf 3422855189)) (node (lf 53332555817037) (lf 131948912214088) (lf 53332555817037) (lf 53332555817037)) (node (lf 3285391) (lf 7674674273965792755724) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 837755296490422288) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 819749694476828716) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 9150666042126304673878) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 1044926379994693668) (lf 3293515) (lf 3293515))) (node (node (lf 88255274378863047984037892) (lf 119852807749648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1116988373153153070) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194345) (lf 1004406082137194534) (lf 16175194345) (lf 16175194345)) (node (lf 92369915805712) (lf 9002839868166017318962) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 9740061023700435124228) (lf 95668451049518) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 837755297698627612) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 123151745351744) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329235005) (lf 7674593206973476683784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 136350381572168) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 9150422822457658785832) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995575837) (lf 113255335444556) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490077) (lf 8117504218126684389388) (lf 3490077) (lf 3490077))) (node (node (lf 121508719763613) (lf 981877083783626768) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575917) (lf 1008900880974020652) (lf 4362575917) (lf 4362575917)) (node (lf 66528037642281) (lf 666609717040283660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359063) (lf 936849882931986468) (lf 3359063) (lf 3359063))) (node (node (lf 8486322024707295297670) (lf 117653516156944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 95665833803822) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 107764958822456) (lf 16577880243) (lf 16577880243)) (node (lf 113262784528400) (lf 909834889216999480) (lf 113262784528400) (lf 113262784528400))))) (node (node (node (node (lf 1335429) (lf 107212853313564) (lf 1044942878306795580) (lf 1335429)) (node (lf 7046766601) (lf 1080981565829988368) (lf 7046766601) (lf 7046766601)) (node (lf 114912858267791) (lf 1080963973643763766) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130791) (lf 115461875032146) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 7583670313) (lf 85770229088284) (lf 7583670313) (lf 7583670313)) (node (lf 16577650887) (lf 8322187328) (lf 16577650887) (lf 16577650887)) (node (lf 2105535) (lf 1044942874817134600) (lf 2105535) (lf 2105535))) (node (node (lf 12416376969) (lf 117660831105108) (lf 12416376969) (lf 12416376969)) (node (lf 3825655849) (lf 92364614500392) (lf 3825655849) (lf 3825655849)) (node (lf 12987084341976450695248) (lf 1080987063388209228) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424565) (lf 9002812830075578630164) (lf 3424565) (lf 3424565))) (node (node (lf 1319063) (lf 95662343831568) (lf 1319063) (lf 1319063)) (node (lf 4362543137) (lf 1008900882853265452) (lf 4362543137) (lf 4362543137)) (node (lf 16040943819) (lf 846758100181942292) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 990907372917112868) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 107213658521640) (lf 990902981850005578) (lf 1409392645)) (node (lf 129204361732267) (lf 756690504405811228) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412361) (lf 102259682181178) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872528070710259417144) (lf 1004423677142073424) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 94568470126724) (lf 107214866972730) (lf 94568470126724) (lf 94568470126724)) (node (lf 837769598262853778) (lf 774711499985092648) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 117653516157000) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 891789696731217932) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 119859854671962) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 1008898683830009896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 1008923970718318676) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 1098986071150985236) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 102258876825616) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 927837185984954414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 105015977410596) (lf 16175194343) (lf 16175194343)) (node (lf 3416479) (lf 6789203553321033809962) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 819750800632234030) (lf 8117504252211544850506) (lf 11208302727)) (node (lf 3020201997) (lf 774704906136551452) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298454544) (lf 7896134307331279798330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445854497302812360888) (lf 9002677715489687502856) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1812111379) (lf 10939760704) (lf 1812111379) (lf 1812111379)) (node (lf 4094107669) (lf 819747495453573160) (lf 4094107669) (lf 4094107669)) (node (lf 68725718605909) (lf 1008923970718318664) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227913) (lf 8117414146134136815628) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 85767544340496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 837764092986343468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040927463) (lf 1117024657305698416) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 891806189405683748) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120682653817520134) (lf 8322023440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477224663142154248) (lf 1008901980485681198) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175145169) (lf 1099000915765919782) (lf 16175145169) (lf 16175145169)) (node (lf 107214061027344) (lf 936856486578618418) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 11342520455) (lf 981880387217866798) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 85766739329052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970954113218) (lf 113254932774976) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 14020102025499227422780) (lf 6789203534629336137736) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537312403) (lf 13086916684) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 927833887450071080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034196186) (lf 1080977167783411788) (lf 15034196186) (lf 15034196186)) (node (lf 3490079) (lf 828743699055018004) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730829) (lf 92367298560016) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094009373) (lf 927836086473424940) (lf 4094009373) (lf 4094009373)) (node (lf 108807456308923179341512744) (lf 1004393985764278284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490135) (lf 107764756480036) (lf 3490135) (lf 3490135))) (node (node (lf 22542605918217) (lf 136347495530512) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 963865986091106350) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056519836713138) (lf 1004418177973239864) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 119857706909712) (lf 1044942878038360120) (lf 119857706909712) (lf 119857706909712))))) (node (node (node (node (lf 1335431) (lf 981891931620196380) (lf 8117504244514963456060) (lf 1335431)) (node (lf 128104447402121) (lf 119855089664016) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 1008906378532159542) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 122610312052828) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 1116992774085738550) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362412049) (lf 1116978477548601372) (lf 4362412049) (lf 4362412049)) (node (lf 1843415) (lf 117656066375744) (lf 1843415) (lf 1843415)) (node (lf 2056383) (lf 8560226073697495678984) (lf 2056383) (lf 2056383))) (node (node (lf 1319061) (lf 131954482479188) (lf 1319061) (lf 1319061)) (node (lf 66524279136297) (lf 1116985074618302504) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450596896) (lf 131949717749836) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522871) (lf 8117396136133673811988) (lf 3522871) (lf 3522871))) (node (node (lf 1269911) (lf 1008901980485435408) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 819750795330633774) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1004411578487455764) (lf 15772246187) (lf 15772246187)) (node (lf 3252619) (lf 6789203551122010554406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 107213658685480) (lf 990906280384888912) (lf 10000343173)) (node (lf 129205167055019) (lf 6420241642551826022428) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 1008908577555349562) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130793) (lf 1044956066809110620) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301985295) (lf 113260637044800) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9150359772062875484200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 136347495530568) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 6936741460621285212172) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 1117015865977405536) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124557991190806554) (lf 6862972516317008347180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925315) (lf 1080987063388209236) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 8117504222524730900500) (lf 3375433) (lf 3375433))) (node (node (lf 15100813469) (lf 1008908577555300368) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 1080959575597252654) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 122608834625572) (lf 16040943791) (lf 16040943791)) (node (lf 3359103) (lf 882808892466626602) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208417415) (lf 95668450885678) (lf 8117513262709334491216) (lf 11208417415)) (node (lf 11611234445) (lf 8264925057125391384604) (lf 11611234445) (lf 11611234445)) (node (lf 16107839694) (lf 9150548933142830039098) (lf 16107839694) (lf 16107839694)) (node (lf 8389615675) (lf 828737101985251336) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 113260637044808) (lf 10134659219) (lf 10134659219)) (node (lf 7852204053) (lf 8264961092519480180776) (lf 7852204053) (lf 7852204053)) (node (lf 68725718605853) (lf 1008926169741606984) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195149) (lf 936856484028481548) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 774711497837576208) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 94563637657644) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 13154902111) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 846774590507466788) (lf 3457359) (lf 3457359))) (node (node (lf 100616656707719) (lf 117653516124176) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081294923) (lf 927837186387722286) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990771) (lf 860290894866645042) (lf 1990771) (lf 1990771)) (node (lf 107214866432016) (lf 8117504239017405317170) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 5033271307) (lf 1080959579020197934) (lf 5033271307) (lf 5033271307)) (node (lf 3154485289) (lf 1080949679992602652) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 123151745384512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 7674674271766769500168) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 123156241842252) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 1080956277062369320) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832844956) (lf 119852807913548) (lf 14832844956) (lf 14832844956)) (node (lf 3309861) (lf 936830091722522644) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939724) (lf 94562295316496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685099180) (lf 1008900880974053420) (lf 12685099180) (lf 12685099180)) (node (lf 136904835915945) (lf 107764958461964) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490139) (lf 108864805060644) (lf 3490139) (lf 3490139))) (node (node (lf 7046766631) (lf 1008919572671741968) (lf 7046766631) (lf 7046766631)) (node (lf 12249052440094493458444) (lf 1008901982364893230) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8121131093) (lf 107764756766780) (lf 8121131093) (lf 8121131093)) (node (lf 131952334995472) (lf 8560199078488010473528) (lf 131952334995472) (lf 131952334995472))))) (node (node (node (node (lf 1597579) (lf 107212853706780) (lf 909835989533933638) (lf 1597579)) (node (lf 127554691580040) (lf 1117024657037197328) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 1080963973643862070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150697582724241866934) (lf 134153573490804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000834017446539126980612) (lf 107214866546746) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161132335144) (lf 981870488995971100) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1794139) (lf 1080987063388209216) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 882786900220477452) (lf 1958111) (lf 1958111))) (node (node (lf 12416458889) (lf 1008923975214694486) (lf 12416458889) (lf 12416458889)) (node (lf 66524816023593) (lf 1008898681950863400) (lf 66524816023593) (lf 66524816023593)) (node (lf 17248821457) (lf 1008919572671791182) (lf 17248821457) (lf 17248821457)) (node (lf 3506491) (lf 8117414150532183326740) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 100059853537296) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 16108044460) (lf 1004423673115541524) (lf 16108044460) (lf 16108044460)) (node (lf 3449251) (lf 8560118003799113007142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 1080971124227833896) (lf 1044950575425060946) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 774704902646890524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192781) (lf 102259682246714) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018101) (lf 630578717038575624) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892706439) (lf 117660831105088) (lf 13892706439) (lf 13892706439)) (node (lf 7852204083) (lf 783718698971414568) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 1080977167783411784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 8560054939110678544396) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 136352529088632) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 783720898799976492) (lf 103916399583387) (lf 103916399583387)) (node (lf 1089999768120737954) (lf 8265123247394833252438) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3162443) (lf 828753594659684388) (lf 3162443) (lf 3162443))) (node (node (lf 352291) (lf 5100797968) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 95663149350958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8855513644349823500462) (lf 860285396503117862) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506559) (lf 1044942877098836010) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 95668450983982) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 819740898383806492) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 113254932742208) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 1044909887320260616) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 119859854393416) (lf 12013723795) (lf 12013723795)) (node (lf 7852040213) (lf 837761894768394280) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057741) (lf 123153624596552) (lf 68725987057741) (lf 68725987057741)) (node (lf 3490065) (lf 1098986070614114316) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 92363272028176) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 1116987273641459756) (lf 4094124077) (lf 4094124077)) (node (lf 15503777959) (lf 107761267105800) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 1044932977064558628) (lf 3162451) (lf 3162451))) (node (node (lf 6715398561535624495238) (lf 136347495497744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 963865983540953134) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 122608701292594) (lf 16846332147) (lf 16846332147)) (node (lf 13086818320) (lf 7674692312553558081592) (lf 13086818320) (lf 13086818320)))) (node (node (node (lf 11476770955) (lf 95668451377198) (lf 11476770955) (lf 11476770955)) (node (lf 4362461225) (lf 85767544700956) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045589) (lf 1008919572671742016) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007727) (lf 882808890184925192) (lf 1007727) (lf 1007727))) (node (node (lf 1761431) (lf 113262784577614) (lf 1761431) (lf 1761431)) (node (lf 135801968418983) (lf 927833887450136616) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 8322187340) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 1098959680723779604) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 963864884028997648) (lf 270359) (lf 270359)) (node (lf 532543) (lf 927836086876094508) (lf 532543) (lf 532543)) (node (lf 136355080093864) (lf 1004413776973873164) (lf 136355080093864) (lf 136355080093864)) (node (lf 3440993) (lf 120959433146404) (lf 3440993) (lf 3440993))) (node (node (lf 3825541157) (lf 117653516222480) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 837769590544482358) (lf 44535523139655) (lf 44535523139655)) (node (lf 16645005554) (lf 108864806051910) (lf 16645005554) (lf 16645005554)) (node (lf 10939760656) (lf 8560280143281303289912) (lf 10939760656) (lf 10939760656)))))) (node (node (node (node (node (lf 1106053) (lf 89620667170844) (lf 936856487249707068) (lf 1106053)) (node (lf 57727112224777) (lf 8322187280) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967755) (lf 100061195796534) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147447) (lf 114362364190800) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 107214598144054) (lf 13624369291) (lf 13624369291)) (node (lf 7583686673) (lf 981870486714155036) (lf 7583686673) (lf 7583686673)) (node (lf 14430134471) (lf 123151745450048) (lf 14430134471) (lf 14430134471)) (node (lf 2105591) (lf 936856483760046088) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1080956277062434856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 117656066375756) (lf 1827031) (lf 1827031)) (node (lf 3178801) (lf 7305712375291212873748) (lf 3178801) (lf 3178801))) (node (node (lf 778263) (lf 819750793317302288) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 1080958476085788716) (lf 1564855) (lf 1564855)) (node (lf 2056427) (lf 860278798225293332) (lf 2056427) (lf 2056427)) (node (lf 3342691) (lf 990906273405468708) (lf 3342691) (lf 3342691)))) (node (node (node (lf 872488965) (lf 878304193193394216) (lf 1098987173883838534) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 6715371533333206204444) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 8265105215404137693238) (lf 53331750412365) (lf 53331750412365)) (node (lf 113643749955258445950943288) (lf 1004423676739420234) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 94567463469188) (lf 1008913531397734458) (lf 94567463469188) (lf 94567463469188)) (node (lf 133603213631667) (lf 6862963506918730334248) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 136347764326464) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 828739301008506892) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 1269787) (lf 1269787)) (node (lf 136351858475176) (lf 981877086065737768) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 9150566958536455831630) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 945863683820109844) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 1008906378532012048) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 837765196524503086) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 105014769303588) (lf 7584210991) (lf 7584210991)) (node (lf 3219847) (lf 945863685028069414) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 107213926957100) (lf 8117504250012521594950) (lf 4765048839)) (node (lf 3020251149) (lf 8264916049926136627228) (lf 3020251149) (lf 3020251149)) (node (lf 62127843385361) (lf 1008908577555447866) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303956185273) (lf 666607514057605128) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957261) (lf 131954482479168) (lf 5435957261) (lf 5435957261)) (node (lf 7852154917) (lf 8855220874082240544808) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057755) (lf 136347495596104) (lf 68725987057755) (lf 68725987057755)) (node (lf 3318163) (lf 9002839847275296391180) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 85766202163216) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 819749695013699628) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274567) (lf 1080981566635507798) (lf 7047274567) (lf 7047274567)) (node (lf 3342667) (lf 828755793682972708) (lf 3342667) (lf 3342667))) (node (node (lf 1368103) (lf 123151745286160) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 95665833705518) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194321) (lf 107763280371750) (lf 16175194321) (lf 16175194321)) (node (lf 107213658325008) (lf 7674692309255023198258) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 79791760605864921497911300) (lf 107214061338670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971407) (lf 837755298235498524) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 131948912115776) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227619420) (lf 8560036922513145774088) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 13087244360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 837761897989619752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 963883575726948428) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522845) (lf 9002947933666353479692) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 1008898681950502928) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 1080958476085690412) (lf 4362575901) (lf 4362575901)) (node (lf 62129453998121) (lf 1004384090159480844) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408215) (lf 990893079265738788) (lf 3408215) (lf 3408215))) (node (node (lf 1384489) (lf 119852807847952) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 8265105211006091182126) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 107764488331320) (lf 16846315731) (lf 16846315731)) (node (lf 13086916624) (lf 936856486981271608) (lf 13086916624) (lf 13086916624))))) (node (node (node (node (lf 1597573) (lf 927848736091652124) (lf 1098986073835339836) (lf 1597573)) (node (lf 57728185999369) (lf 1117010363385823248) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 1116992771199598646) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130775) (lf 122609640964178) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143932939) (lf 981891933365026870) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362444817) (lf 7896134290838605381660) (lf 4362444817) (lf 4362444817)) (node (lf 14430036119) (lf 1008923970718318656) (lf 14430036119) (lf 14430036119)) (node (lf 2056439) (lf 1098986070345678856) (lf 2056439) (lf 2056439))) (node (node (lf 1237129) (lf 119859854393428) (lf 1237129) (lf 1237129)) (node (lf 8120639543) (lf 981877083783921704) (lf 8120639543) (lf 8120639543)) (node (lf 12986944728738600452128) (lf 1117015860944044108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 6936804515414115024916) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 95662612267024) (lf 1319055) (lf 1319055)) (node (lf 8657575993) (lf 9150666019036560490540) (lf 8657575993) (lf 8657575993)) (node (lf 16040943787) (lf 107764958527508) (lf 16040943787) (lf 16040943787)) (node (lf 3441009) (lf 1098993765584617508) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 107213658587176) (lf 1044946177378549834) (lf 2483134469)) (node (lf 102815948431499) (lf 756690504942682140) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 927843783054721082) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872528070710125199416) (lf 1098992666072973375) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1171471) (lf 10939334720) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 774711500521963560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139035) (lf 119852807848008) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034785) (lf 936825693676011532) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 1080987066810892384) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 9150666016837537234984) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 1080981565829988436) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 9002902902068126203924) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 102259413696528) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 95663149285422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194319) (lf 13154902052) (lf 16175194319) (lf 16175194319)) (node (lf 3441021) (lf 6936777505910978658346) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355786375) (lf 878301994572759086) (lf 9002947967751213940810) (lf 13355786375)) (node (lf 4094009357) (lf 783712101364776988) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353743) (lf 1116994970223018042) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056315) (lf 747672307484622856) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 13087244352) (lf 3422724115) (lf 3422724115)) (node (lf 7852236857) (lf 819747495990444072) (lf 7852236857) (lf 7852236857)) (node (lf 51133398294557) (lf 1080981565829988424) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293449) (lf 9002857861673805905932) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 1080949679992307728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 837764097012875308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577798375) (lf 105015306608690) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 936842186350477348) (lf 3359055) (lf 3359055))) (node (node (lf 100617059377319) (lf 5100863504) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532530700077023240) (lf 1080959575597350958) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17248952529) (lf 107764958707754) (lf 17248952529) (lf 17248952529)) (node (lf 100066497314832) (lf 1098986073164251186) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 11342520453) (lf 981891932828155950) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 85767007764508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 981902380672499858) (lf 5637767232) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020088513050675216444) (lf 8560090965708674318344) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10537312389) (lf 117658683621452) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 92364614402088) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123160135155868) (lf 1117005965339246668) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178789) (lf 846758097832935444) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 783720896249823248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107757) (lf 94563637755948) (lf 8389107757) (lf 8389107757)) (node (lf 108807751456828358694338600) (lf 860280996711710732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359067) (lf 936852081955274788) (lf 3359067) (lf 3359067))) (node (node (lf 57727112241189) (lf 8322121744) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 8265123225404600696878) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 1004423675531460664) (lf 2007157) (lf 2007157)) (node (lf 119859854393360) (lf 1098986073566904376) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 9002947960054632546364) (lf 1597575)) (node (lf 128105521160329) (lf 1080987063388209168) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532684431) (lf 1080963973643829302) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 127556503724136) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217707533) (lf 107214598537270) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834153) (lf 85770229153820) (lf 7583834153) (lf 7583834153)) (node (lf 2040023) (lf 1008926169741606976) (lf 2040023) (lf 2040023)) (node (lf 2023663) (lf 9002947931467330224136) (lf 2023663) (lf 2023663))) (node (node (lf 12416360585) (lf 136352529055828) (lf 12416360585) (lf 12416360585)) (node (lf 4362543145) (lf 92367298854952) (lf 4362543145) (lf 4362543145)) (node (lf 15101305041) (lf 136347764326476) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 9002839851673342902292) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 1080959575597105168) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 16175161517) (lf 1004413777510744084) (lf 16175161517) (lf 16175161517)) (node (lf 3375481) (lf 6936777503711955402790) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 963877533915988008) (lf 1044949475913433168) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 6715389547731715719196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 1080966172667019322) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 1044957723861254236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222795) (lf 113262784528448) (lf 11745222795) (lf 11745222795)) (node (lf 4094107699) (lf 774711503206318120) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675210) (lf 8322121800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 882798994848563212) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 123158389555296) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 783720897457799212) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 123153624596564) (lf 1925283) (lf 1925283)) (node (lf 3424585) (lf 8560226080294565445652) (lf 3424585) (lf 3424585))) (node (node (lf 1843361) (lf 1080966172666970128) (lf 1843361) (lf 1843361)) (node (lf 118211393151111) (lf 1116988373153087534) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 120952655151140) (lf 16040911055) (lf 16040911055)) (node (lf 3383707) (lf 9002857878166480322602) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 107214061174830) (lf 9002956978249003581520) (lf 13355901063)) (node (lf 12684992653) (lf 8855220867485170778140) (lf 12684992653) (lf 12684992653)) (node (lf 131956429430990) (lf 981886981670387770) (lf 131956429430990) (lf 131956429430990)) (node (lf 8255135803) (lf 107761266622472) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 113262784528456) (lf 10403094675) (lf 10403094675)) (node (lf 4093943829) (lf 9150404808059149271080) (lf 4093943829) (lf 4093943829)) (node (lf 53332555767885) (lf 1080983764853276744) (lf 53332555767885) (lf 53332555767885)) (node (lf 3244301) (lf 945863683283238924) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 783718697226534928) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575931) (lf 963864884029161516) (lf 4362575931) (lf 4362575931)) (node (lf 16040911015) (lf 127556167467103) (lf 16040911015) (lf 16040911015)) (node (lf 3490127) (lf 107764085309476) (lf 3490127) (lf 3490127))) (node (node (lf 127005875314855) (lf 119852807815184) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 8265069182209072152622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679251) (lf 846774592856358962) (lf 7852679251) (lf 7852679251)) (node (lf 10939269136) (lf 9002947954557074407474) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 5033517067) (lf 1080971124630487086) (lf 5033517067) (lf 5033517067)) (node (lf 4362461229) (lf 1116978477548437532) (lf 4362461229) (lf 4362461229)) (node (lf 64327672045651) (lf 131948912148544) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056879) (lf 8117396129536604045320) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 123158389325900) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 1116985074618204200) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034196124) (lf 123151745450060) (lf 15034196124) (lf 15034196124)) (node (lf 3326245) (lf 945837291111481364) (lf 3326245) (lf 3326245))) (node (node (lf 8117414155484147122316) (lf 94562832187408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685099164) (lf 1080958476085723180) (lf 12685099164) (lf 12685099164)) (node (lf 136905372803241) (lf 107761535541260) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 111063828348964) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 1080977167783411728) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052440094493458444) (lf 9150666020136072118318) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389566549) (lf 1004411581171810364) (lf 8389566549) (lf 8389566549)) (node (lf 131954482479120) (lf 8117504242315940200504) (lf 131954482479120) (lf 131954482479120))))) (node (node (node (node (lf 1335443) (lf 774711505823563816) (lf 936857587298205766) (lf 1335443)) (node (lf 1044936279962468488) (lf 131949717749776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125265038) (lf 1116992771199696950) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 134153572876383) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049483) (lf 102265520750650) (lf 95118293049483) (lf 95118293049483)) (node (lf 11216124835160998084624) (lf 1008892086760243228) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 51133398278219) (lf 1117015860944044096) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 7674512144379207122956) (lf 1958079) (lf 1958079))) (node (node (lf 1319049) (lf 1008923977362178134) (lf 1319049) (lf 1319049)) (node (lf 12416639145) (lf 1080956277062533160) (lf 12416639145) (lf 12416639145)) (node (lf 15101206689) (lf 1080977167783460942) (lf 15101206689) (lf 15101206689)) (node (lf 3522875) (lf 9002857866071852417044) (lf 3522875) (lf 3522875))) (node (node (lf 1564823) (lf 100060390408208) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 819750798014988334) (lf 1728707) (lf 1728707)) (node (lf 1917100) (lf 1044916484390510612) (lf 1917100) (lf 1917100)) (node (lf 3473785) (lf 9002839861568947552294) (lf 3473785) (lf 3473785)))) (node (node (node (lf 882786900221427845) (lf 1116985077504344104) (lf 1098993770953605202) (lf 882786900221427845)) (node (lf 8633913991695749628042) (lf 774704902915325980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395921) (lf 1008908577555415098) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114409) (lf 6272523563778688778248) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892968591) (lf 119857706909760) (lf 13892968591) (lf 13892968591)) (node (lf 4094058533) (lf 783718699239850024) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956382669815962) (lf 117653516222536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 6789203536828359393292) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 756690501989793808) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 8264925065921484406828) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 8855446079352376918102) (lf 7852597349) (lf 7852597349)) (node (lf 3195211) (lf 846767993437601828) (lf 3195211) (lf 3195211))) (node (node (lf 1368227) (lf 113254932676624) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 963865983540854830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 1004400584578973734) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 6936804531906789441586) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40133315338247) (lf 107214061273134) (lf 40133315338247) (lf 40133315338247)) (node (lf 7449468967) (lf 819740899189112860) (lf 7449468967) (lf 7449468967)) (node (lf 50033618231379) (lf 5637734464) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250171) (lf 1098953083654012936) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 123156241842248) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966112292) (lf 837761895305265192) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53332555702301) (lf 1117024657037197384) (lf 53332555702301) (lf 53332555702301)) (node (lf 3375389) (lf 7674737324360576057356) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 92363808899088) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 94566322012204) (lf 4094124061) (lf 4094124061)) (node (lf 9076870068535266164902) (lf 122608700948488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227987) (lf 1098976173398310948) (lf 3227987) (lf 3227987))) (node (node (lf 8486322024707362447522) (lf 8322088976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 1008901980485746734) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 1004411580500721714) (lf 16443662547) (lf 16443662547)) (node (lf 10939367440) (lf 8117414170323392626744) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 13624254603) (lf 107214061666350) (lf 13624254603) (lf 13624254603)) (node (lf 3154452497) (lf 1008892084880998428) (lf 3154452497) (lf 3154452497)) (node (lf 1531287651155091538) (lf 1117005965339246656) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1007711) (lf 7674692286165279014920) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 963883583041880142) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 92364614467624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 981902372551442508) (lf 778327) (lf 778327)) (node (lf 3195179) (lf 882796796362145812) (lf 3195179) (lf 3195179))) (node (node (lf 778273) (lf 1008900880973791248) (lf 778273) (lf 778273)) (node (lf 516155) (lf 7896134299634698403884) (lf 516155) (lf 516155)) (node (lf 136355549880488) (lf 1004417075508805644) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473761) (lf 127556503011364) (lf 3473761) (lf 3473761))) (node (node (lf 2751766537) (lf 119852807913488) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 837769591349788726) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007282) (lf 108864805265478) (lf 2007282) (lf 2007282)) (node (lf 13087244304) (lf 9003002001051137835064) (lf 13087244304) (lf 13087244304)))))) (node (node (node (node (node (lf 1138821) (lf 107212853215260) (lf 945863686504464444) (lf 1138821)) (node (lf 3825541129) (lf 981902372551442448) (lf 3825541129) (lf 3825541129)) (node (lf 114912858300559) (lf 981884780365217846) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986667575) (lf 114362363404368) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 927848737836482614) (lf 13624500363) (lf 13624500363)) (node (lf 4362444841) (lf 1008892084881031196) (lf 4362444841) (lf 4362444841)) (node (lf 16577650899) (lf 131948912214080) (lf 16577650899) (lf 16577650899)) (node (lf 2105583) (lf 945863683014803464) (lf 2105583) (lf 2105583))) (node (node (lf 10134659209) (lf 1117005970372755534) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 1116985074618269736) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 1008926169741606988) (lf 1827023) (lf 1827023)) (node (lf 3211569) (lf 7674647256766074994708) (lf 3211569) (lf 3211569))) (node (node (lf 86441664369572614215221262) (lf 837765192095219728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 94566322176044) (lf 1564847) (lf 1564847)) (node (lf 1925323) (lf 860285395295158292) (lf 1925323) (lf 1925323)) (node (lf 3178857) (lf 1044949469739221028) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409359877) (lf 92363272028195) (lf 936859786321461322) (lf 1409359877)) (node (lf 102816082665643) (lf 756690503600504860) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434573) (lf 9150593966940080570422) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872528070710259515448) (lf 1044957722653294666) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 94568470126730) (lf 1080971125435793466) (lf 94568470126730) (lf 94568470126730)) (node (lf 133602945163411) (lf 774711499179786280) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 113254932774984) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067553) (lf 846753699786424332) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378251) (lf 1080983770423492698) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 8855446054063609479208) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 981897976786665550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 990899680093896724) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 1080963973643681808) (lf 4362346525) (lf 4362346525)) (node (lf 47834058006599) (lf 95662343979054) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 105015306240036) (lf 7449731119) (lf 7449731119)) (node (lf 3375485) (lf 990899681301856294) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597689991) (lf 1116987276527599660) (lf 9002947965552190685254) (lf 9597689991)) (node (lf 24741897609229) (lf 8855211860285916020764) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 1116994970222952506) (lf 62128917192721) (lf 62128917192721)) (node (lf 17249018041) (lf 6567707497755597504520) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957257) (lf 136350381572160) (lf 5435957257) (lf 5435957257)) (node (lf 7852154901) (lf 9150368779262130241576) (lf 7852154901) (lf 7852154901)) (node (lf 53332555816989) (lf 8322187336) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326211) (lf 882808890453360652) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 85766739034128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 819749695282135084) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274535) (lf 8855446081551400173658) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 846770192460890148) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553314) (lf 131948912050192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 927837185985052718) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192074449) (lf 1004423674323501094) (lf 132507192074449) (lf 132507192074449)) (node (lf 94568939094032) (lf 8117414167024857743410) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 9740205152082650513412) (lf 963865988708352046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 8264979100320919928860) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 136347495497792) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227619388) (lf 9002758780282980319240) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1220629) (lf 113260637044812) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 92363809095720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718491165) (lf 981897974504865868) (lf 68725718491165) (lf 68725718491165)) (node (lf 3359007) (lf 9003056020057410568204) (lf 3359007) (lf 3359007))) (node (node (lf 121506572181645) (lf 1080956277062172688) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 1116987273641525292) (lf 8389140541) (lf 8389140541)) (node (lf 66527500509225) (lf 105012755988492) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424599) (lf 1044936275599491108) (lf 3424599) (lf 3424599))) (node (node (lf 2751782949) (lf 123151745384464) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 122608701341752) (lf 16846315699) (lf 16846315699)) (node (lf 117658683621392) (lf 945863686236028984) (lf 117658683621392) (lf 117658683621392))))) (node (node (node (node (lf 1138823) (lf 107212853379100) (lf 7674755365147364638780) (lf 1138823)) (node (lf 101716168335497) (lf 117656066375696) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 100063880151094) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 120959433146431) (lf 16712130743) (lf 16712130743))) (node (node (lf 42332338626565) (lf 1008913531129298998) (lf 42332338626565) (lf 42332338626565)) (node (lf 7583834157) (lf 981870486714220572) (lf 7583834157) (lf 7583834157)) (node (lf 9076798001593970114710) (lf 1080981565829988416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 7674737322161552801800) (lf 2056431) (lf 2056431))) (node (node (lf 1515671) (lf 123156241842260) (lf 1515671) (lf 1515671)) (node (lf 35737953558569) (lf 1008898681950797864) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 123153624596556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408183) (lf 882806691966943252) (lf 3408183) (lf 3408183))) (node (node (lf 1564833) (lf 95663149137936) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 819750793988456494) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 107762072412180) (lf 16846250187) (lf 16846250187)) (node (lf 3457393) (lf 1098999263142838308) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 107213658619944) (lf 1098989372907094090) (lf 2483200005)) (node (lf 129205167038635) (lf 9150341751067296202780) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523123217) (lf 102260219052090) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905775554793) (lf 1004423677276291154) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 13086818368) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 8264916056523206393896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 123151745384520) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034753) (lf 1044912086343516172) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 1080987068958376032) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 1116985074887098408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 1008926169741606996) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 9002920916466635718676) (lf 3211591) (lf 3211591))) (node (node (lf 6510092321) (lf 102259682131984) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 963865983540789294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194287) (lf 13154115620) (lf 16175194287) (lf 16175194287)) (node (lf 3506557) (lf 8560118005998136262698) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208351879) (lf 837765199141748782) (lf 8117513259410799607882) (lf 11208351879)) (node (lf 103915460059277) (lf 783712102170083356) (lf 103915460059277) (lf 103915460059277)) (node (lf 131956429430990) (lf 102262903570490) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389615723) (lf 765686706262540296) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570207763) (lf 10939367496) (lf 5570207763) (lf 5570207763)) (node (lf 3825508373) (lf 819747496258879528) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605901) (lf 1117010363385823304) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 891820487754694668) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1116978477548142608) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 94562832351276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257863) (lf 105015709261880) (lf 15638257863) (lf 15638257863)) (node (lf 3408207) (lf 1044928579017981988) (lf 3408207) (lf 3408207))) (node (node (lf 96218610196615) (lf 113254932742160) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237857751474184) (lf 1116988373153185838) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 141303419314385) (lf 107763548807210) (lf 141303419314385) (lf 141303419314385)) (node (lf 107214597963792) (lf 7453376416366379712562) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 92368171745412) (lf 1008901984982138926) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664227982) (lf 85767544635420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 117653516156992) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020102025498824769596) (lf 9002812823478508863496) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85771907383428) (lf 117660831105100) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 981877083783823400) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160135155868) (lf 113258019799116) (lf 123160135155868) (lf 123160135155868)) (node (lf 3195173) (lf 107762071928852) (lf 3195173) (lf 3195173))) (node (node (lf 8117288054694580748428) (lf 819749693805658128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 963864884029259820) (lf 8389107741) (lf 8389107741)) (node (lf 136905372803303) (lf 860285394758287372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 990895278289027108) (lf 3391835) (lf 3391835))) (node (node (lf 3825541159) (lf 113255335444496) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 8855446057362144362542) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727597867093) (lf 1098983324787834936) (lf 68727597867093) (lf 68727597867093)) (node (lf 123156241842192) (lf 7674737348549831868472) (lf 123156241842192) (lf 123156241842192))))) (node (node (node (node (lf 1204363) (lf 1116982328255512604) (lf 9002956967253887303740) (lf 1204363)) (node (lf 101166412513416) (lf 1117015860944044048) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297862) (lf 1116992771199664182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 127556503011423) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 102265520652346) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583637521) (lf 8265105201110486532124) (lf 7583637521) (lf 7583637521)) (node (lf 2040033) (lf 1117012562409111616) (lf 2040033) (lf 2040033)) (node (lf 2023647) (lf 9003056017858387312648) (lf 2023647) (lf 2023647))) (node (node (lf 1220745) (lf 13087244372) (lf 1220745) (lf 1220745)) (node (lf 8120705081) (lf 9150512894450206359592) (lf 8120705081) (lf 8120705081)) (node (lf 17248821469) (lf 963883575726997582) (lf 17248821469) (lf 17248821469)) (node (lf 3391803) (lf 882808890990231572) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 1116988373152940048) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 1966314) (lf 1004418175557320724) (lf 1966314) (lf 1966314)) (node (lf 3408249) (lf 882806693174902822) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 981891932425502760) (lf 1098992671441977424) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 6862963500321660567580) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843418185) (lf 1116994970222854202) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130745) (lf 1098999263142838335) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706443) (lf 13086916672) (lf 13892706443) (lf 13892706443)) (node (lf 3825623077) (lf 6862972514117985091624) (lf 3825623077) (lf 3825623077)) (node (lf 8191345281055680184474) (lf 963883575726948424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 7305676342096147333132) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 1117024662070427760) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 783720897994670124) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 131949717749844) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 9002947938064399990804) (lf 3457353) (lf 3457353))) (node (node (lf 303139) (lf 102262903357456) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 95665833639982) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911023) (lf 122610311200804) (lf 16040911023) (lf 16040911023)) (node (lf 3408255) (lf 891820489767960618) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13356032135) (lf 95668450951214) (lf 8560280156475442823248) (lf 13356032135)) (node (lf 103365704237196) (lf 9150368772665060474908) (lf 103365704237196) (lf 103365704237196)) (node (lf 131956429430990) (lf 1008908579434659898) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315739) (lf 936823494652755976) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 13086916680) (lf 12013707411) (lf 12013707411)) (node (lf 7852236837) (lf 837761893963087912) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057749) (lf 1080987063388209224) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293453) (lf 990899679557025804) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 819747494782369808) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 1008900880973955116) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 846751503112175624) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 891810587452260388) (lf 3211601) (lf 3211601))) (node (node (lf 100617059360903) (lf 123151745351696) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 9150512897748741242926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 107764958773298) (lf 7852679219) (lf 7852679219)) (node (lf 13086752784) (lf 9003056040948131495986) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 9597722763) (lf 1116988376039227438) (lf 9597722763) (lf 9597722763)) (node (lf 3154485265) (lf 85770228989980) (lf 3154485265) (lf 3154485265)) (node (lf 51132995624981) (lf 136347495530560) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056863) (lf 8560117987306438590472) (lf 1056863) (lf 1056863))) (node (node (lf 1237127) (lf 136352529055820) (lf 1237127) (lf 1237127)) (node (lf 135802102669479) (lf 92367298756648) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 131948912214092) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 990873288056274964) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615890572) (lf 94563100622864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916332482716) (lf 1116987273641558060) (lf 103916332482716) (lf 103916332482716)) (node (lf 136355549880550) (lf 122608700981260) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375457) (lf 114362363281444) (lf 3375457) (lf 3375457))) (node (node (lf 57728185999399) (lf 1117005965339246608) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495245659191222284) (lf 1080959576402952238) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16645005554) (lf 1004418178241675324) (lf 16645005554) (lf 16645005554)) (node (lf 136350381572112) (lf 8560226100085774745656) (lf 136350381572112) (lf 136350381572112))))) (node (node (node (node (lf 1597587) (lf 783718705078321192) (lf 945864786552963142) (lf 1597587)) (node (lf 127555698237576) (lf 136347764326416) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 100063880249398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440295481) (lf 1004423676470984774) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 95118293049477) (lf 107214866579514) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 1080949680798302236) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 123153624596544) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445859000902036996286) (lf 8117234002149041668108) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1515681) (lf 1080981571400237142) (lf 1515681) (lf 1515681)) (node (lf 136901614297257) (lf 1116985074618368040) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445746397716005126304) (lf 8043744299713359953998) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 891820488291565588) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 100060658843664) (lf 1826967) (lf 1826967)) (node (lf 1614018) (lf 837765192497971246) (lf 1614018) (lf 1614018)) (node (lf 1966252) (lf 1044957719029415956) (lf 1966252) (lf 1966252)) (node (lf 3506553) (lf 9002857875967457067046) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 107213659013160) (lf 1044956072983199836) (lf 1105927)) (node (lf 1417261) (lf 774704903452196892) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 1080966172667084858) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641238713) (lf 6789032397843495747592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 927837190347636870) (lf 119859854393408) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094058517) (lf 783718699776720936) (lf 4094058517) (lf 4094058517)) (node (lf 1810525) (lf 119852807913544) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 7674647252368028483596) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 774704900767711248) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393243) (lf 8855220876281263800364) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258149) (lf 9150593984532266614870) (lf 7047258149) (lf 7047258149)) (node (lf 3244363) (lf 107763279904804) (lf 3244363) (lf 3244363))) (node (node (lf 1400995) (lf 5637668880) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 1008901980485648430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161873) (lf 860288695038050342) (lf 7584161873) (lf 7584161873)) (node (lf 89620666875920) (lf 882806693980209202) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 40133315338245) (lf 927837191689322542) (lf 40133315338245) (lf 40133315338245)) (node (lf 91277957943849737030778894) (lf 9150404801462079504412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222141603906) (lf 117653516124224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846119099) (lf 6789149491433807593480) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 123158389325896) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751540088852) (lf 8264979106917989695528) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 68725987057693) (lf 131949717749832) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391773) (lf 7674755338759085572108) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638221) (lf 92364077334544) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107771) (lf 94563100852268) (lf 8389107771) (lf 8389107771)) (node (lf 1908841) (lf 1004423672310235144) (lf 1908841) (lf 1908841)) (node (lf 3277139) (lf 846777889042399268) (lf 3277139) (lf 3277139))) (node (node (lf 8486285992611741450374) (lf 113254932774928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 1080959575597416494) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 1004418177570586674) (lf 16443662515) (lf 16443662515)) (node (lf 13086851088) (lf 9002857885863061717048) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 11476787339) (lf 100066497396790) (lf 11476787339) (lf 11476787339)) (node (lf 7583686697) (lf 1080949679992668188) (lf 7583686697) (lf 7583686697)) (node (lf 12618104422856248672326) (lf 113258019799104) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974959) (lf 8117414143935113560072) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 981897981551394894) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 963862685005971496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1008923970718318668) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 6789203541226405904404) (lf 3309867) (lf 3309867))) (node (node (lf 221207) (lf 1080958476085461008) (lf 221207) (lf 221207)) (node (lf 516151) (lf 9150512896649229615148) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 1004423672578670604) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 134153572876324) (lf 3490145) (lf 3490145))) (node (node (lf 7046766629) (lf 123151745450000) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 100060390490166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2031861) (lf 111063829307466) (lf 2031861) (lf 2031861)) (node (lf 783715955829489692) (lf 9003056044246666379320) (lf 783715955829489692) (lf 783715955829489692)))))))
set_option maxRecDepth 524288 in
private def p30102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcce1be833286570df4195432f86fa0cba198c37d0661128627d84a088ff13f423f448189fa1202241c4fd0905100627f840087ab0e4c1ea43d787260f5a893c4f90a1d142e27c850a8a1b13e42864fa5835e3e921d1c397074543ae0de90eaa1e306fc87850b18ab642c285dc1ad2175430e2c090c2a15b0e6c85650b38bd242ca852c39b214942360e0908ca1430df485050a9873642a21d7c391075d422e1c3908a81ab0e0c06a426b870e09aa138c38704e1107e283841e846b06fc11a4239837e08e211bc1bf046d12d628184b4873f0e5c1cf43e787360f9a1f0c39b07c10f7e1cd83dea0f7070483d44198a0e106220bc507082d1076283841c85ff0e1417f4303870a0c0a182c385060911ae1ce846a86a30e0c1a8434b87060d2a1a4c383069107860de81e083bb06f40ee41e3837a078a11dc1bf04750aae0e082aa855f07041574473873a11ca236c39d08d9076e0de81da877f0e641df448f8a0a123a17ec38505f90c061c283008567070415942ad83820ab2158c1c1056108f60df823c87830e641e043bd87320ef21dcc39907710eee1cc83ba87c70e6c1f143e587360f92238c39d08e112f628184bc8973140c25c44b78a0612da25dc503097541ce1cd90728a3f140428f511187324442885c321221543a61ce90e8a1a306fc868509b8382426a848c3852121449601c83a0a24700ec1d051218b5e174288fc04f03bd44760a881a2a23714ac2fc476b8f021daa388c79b0e21446602781a29f5304cc0b64efd9dfa3ea288bc04f221e077a88ac5590aa2192a889c69f04ce068a888c0570ab60f02887c0b9016a0082886c52d002a077a885c3850c1e03e41804fa589f21ad4287428b85120a2c4e3446f873a11ba77ecfa508f23bf2884c479207140ee23c903aa20f1ab427e910308ba1db43b787b50f561ddc3b2850f02f61202882c1a90f06051c372c72b0dc9440e096865508ba1282880cf791dde11dc7bd451389f2144a1d1c035074543fe2828501093143f62a8857aa1f716ac2d4853aa1f30e1407c82fca1ef188c87ac77b0f331e6c3cc446f8bd211ba879c131013a05b2237c0e308dd43c61cd85930a750d361c1834ca1df06240c981228e031c7c380419f8322067c09150eda1ce43ae02581e0a1d3140c282846aa1cf15642aa869ea1cb089c1a550e38362048a870c2851769437e5498c4d06ae322286ec39d01b211ba86dc39d08dd1b363ba86cca1b303e418150d78732153c1de43fba04a40bc1fd9036a1ab06f42a881dc869f0e0c1a750d3826605ca868c593010e08ea867c6a30be219a2137c38704dd433613590cb8b6e16cc29d4a79939a29e40488b5ea1930fbc1f5902aa18f2f0c633828113b538fe06280c71c7d43161c185db0bbe0d42861c1bb00ea0892860c5290a56198283fc55b20fd42fe0748146a17b1aa41c750bb89f21ac422385108ebf02743af804f0041191631a86450d3d42e603a8222a16f08a411583e4a16b09fc14a89889e7f07f40f88f3ea167038c23942e986fe0ba2858c2ef20fd42be01080fd054e0c02856c07d07c11c0e3da8702a1571de45b8c7ab0dbd02ae2638b70814f029c00380aa83bf06f40ef50a980fa0f8a83fc1bd20fd429e09584a28837141c05e841aa14b01f41f250a38e4e1dfe3c0877ea1431954096832ea13f0e0c32e85a90d3d427628183830cbe1a7a84dc5e901c60aba0bbc5d90a76182c2fd417582ea06240bb43af8a9201141d746c98dde1e943645099840a070a84bc1ff0482070a84ac16909e5424e19d81a2a12318640828300a11f17242e1869ea11b179c32f82b08c5f18bc31c869ea11716bc13750798e1a1ed43ca505d8aee1e2631986430d3d1d2e1cd8593010e0f8a06ac65d0695034e06a80d303451bde3a586f6883716e420d426d870e09b23c3c5070b72107a3afc14f02b602740d180d3037a028c010814f02b641723aec1c120f11cee283841a8e5b1e8c39d46bf8d7e1cb23a5c7a30f0d1d0e3c8874a8df71e8c37d473f81f6068a361c6c30ebd1b0636087888e5f1b0439746ff8e7e1e4c3ae46c58d8a1bfa37cc7a50df109a61c382688d8b1b143a150898df21e9437e50878f461bda1d0c397074142163be86d98f221b62841c0ff0206008207ec10101fa0082840c0f701ea008283fc05703c141f638a87b50f4d41ee06b82ae95ab41ec18b8309062a2b5283dd07b181a0c2c57a507b861a0c64565507981ae177c15750778316064c0b950759fd20fb47f15073826204d41f2506f831a06540b94f659ffa0b5c7b241c3836e070a834c1bd0a560a940f14fc39f8641bc8345063a0c641cc15a82c91eb141ce7e282b71ed941be8378f71056e3f227e1cfc3059a0ad41648f5ca0e31a2c3418133069941be15d82d11ea5418643a88c50fae0a1442a4875a0c221d414087f4a0d70e5c8065069a0d23f0e7e182c105ae3d427e1cf69057a3f0a4c3c2830532261a834cf5f1f7a0b147ef5065a0d24194835906d995e111c4e6506b888210b46745069a0d2342c4f48443196141a68338cd799ae10f44ec5067886a10e421189f2a0cb10dc21d84271971418e7e08f63057a3f6a830c28305321f2a82fc04f20bb014c0d14e9985060a644cb4e39806e03ba013c0271c7200940148e989c73009c722802d1c71009e013802b005e38ea82dc1af071d) (ReplayFast.packedGroup 6 0x48f624290dca47712142a783be9b930e0c1c282ad23a2177c6c282db1b9136fe08c8dbea4730e141c3804b03b548de1b38780a46b0df432986e8a4670d7c1b38c28a4630d64079860705420c2417487810e1a1c82233c52b077a119a917c1bf037a09aa233c467091d461e2f39186a45b1814150830d05cd48ae7888ff905b63d8a914c3170be23fe2913c51508a146de010910f236d489604981a50291488e136826f0456074429d46238c06188a910c5890b2d462e059918aa43f131432886a7035245ec1b791cca3b706b405891db0a251d8e05887690ec61d4c3bb84010cea485a8e7c13f0cbe12e2093c6a7239d0236046812702914876329832ea4371a9c26283a8a097130c1e984252095486635a9217835a110c28941cb8c0e03cc0e547198e221c6290ac4e72291484e85b866ea2930d848a45211a422082c0fe8f66a42339dc0ff8e52a41f0414247520d8ca24502905c6030c4d0386097816c81bb038406e81a2a41315941e6520789b613742618a9aa40b136c26e84d51529480e9018a17084a27da901c43d085234a2900c3830266068a8ffc4e90a3d47f6099834ea3f7196432e853aa3f316e405e841ca38303cc8e051f7a3a23f0a8fac7170e4547ce03d91f18b1208e28f7c425087a10d44e751ed861226a285fc12b099a42fa3b9c5b921b202f41378773039e07441df841ea3d702e40eb826ea3bb477409c82aaa38b16e48e251e984a2479e86c8452a3cb066c18251dda136477415651e38b2208ea8f0c4530a3d477e328866aa3bb179c25c51db87fe47663a9877ca3af0dc486951d585fa184c15851d3854242828e8c0d70555473e89391cda16e19a28e5c0b1015e2f5a8a0c6a722814726887826ea38f0e741cd84b6a38b02f413751c38bbe17e28e0c60705d1434620d90d121b145968b28750830f03cc3038186a37f04e40d151bd8dca05228ddc6e30e3545260948653229205228dcc6e50cd1028601b80a08dbf137c36f51b7845209b28dac37d0e2a1b1c19780f1053e0c028d9c195097546c60e6826b04d21a548d651af839a09bc8d6c19b060546ae11390d9817a43628d4c1b322e546261c19188a34f00cc0248020a34b42dc89351a3826a13a40b951a18ece1dea8cfc1490dc61c9a8cec1b102d9466e347914ca333455c3b187770a25465e07d848ea2eb04a48ba5195825e04c4010517586c245d28c9c76f0e9d464632983590cd5463e308869ea31b0f4c8c5c5a707fd462632c834d230f178c34f51858ada460e36086eea30341cc20f517f8cba0d3a8bec77b0e6a0f328aac1a522f60d848aa517b89be1a9c1d45179844e1a0c343834f032a45328bbc68f069d45d63298330a2e71aec28f51718b1208da75cc24b1d7145be0d786b50a251cfe282873ea2db1e4c391516b8e6e1df28b4c2130245459e07680eb004145963b384828b6709a413785b30475458e8428512a2c3066c09144a38caa0f4c251515f81fa0c0a8aec0b30801456e0da851ea2b3197c25e5157874e181c0798482a2ab194c26f86a72171454e07c8300a2a300dc051514f8cb204dc1548350a29b089c136514b827e12ea8a4c66b0dcb1b943d85147825a19541985145815a068a8a1c6a709b6450685c83a88e031c04391513f8aa2077a89ec135097544ee23c9030a273156c1df51378ca2128a89ac7390f5d44ce09f865f097544c6198822104d944be393877f0a2544b685183a8a25701f40545129829242ac1d451178b460e9c20051138ca619aa883c3a70799440e024806ea1db04ac328845d094143962d7826ca1b316e413650cd8ca2128285ec7930f6542e633590b78f261de2380c7930cd5149e3808526a16b1ba43bb4049808e01240d14187830e1e12395c6510e5542be2d7826aa14f1c743c1509781c617a4158505b800a004407747bd8f2619ba3afc0370ebd1eee1c391128f730e1485747b78c06441a3dac38521b11eae1c390cc8f5306f487647a5837a445a287c6ad0a1d0a2e143828a8f4713ec881479b870e43923c8c29721691e061bd90bc8eeb160485c4773873642da395c4fb214d144629f9096844b06ec11242238376088a1ecc39307b10ea627c851085d70e441d441cb86fe0baa0dcc1b90395071e0dc81c6839306e40e442ed86fe0bb2173c37f05cd0b961bf82e4865b0df4196425f8702097a22fc37b20b50e3e1bd838e87570e441d543ad87220eb21d8c39107610e561ca845e88c30e5423044a389f6128a1ffc4ff07fd1ca639587288e3b1cac38e47138e561c4a0c3c781030d1b8e3c086e28eab1e043aa47398f021dca36dc7810db51c7e3c0873880071c7c00146f58e3e1bd2367c71f0d9d1b5e3ba86d68f1f1e443c747538f221d4a39bc7910e6d1d863cd87608e171e6c38547678f361d9a39ac79b0e691e4e3d587a88edf1eac3b747498f561d2238bc7ab0e2d1ba63da86e88d8f1ed4363476d8f6a1db23b1c7b50ec51d363da874c8e2b1ed438a470d8f6a1c323acc7930eb11c263c987088dab1e4c36a47578f4a1d5a383c7a50e0d1af63d186bc8eb71e8c3ad46818f7a1a023d9c7b70d011e163dd86808dd71ee434046e98f661a02293c7850a4d061e37581868dcf1ba40c346c78dce061a001c6c700051af635e80028dbf06a427c85110ef21eac36f8129028e1ea432986690eee1ed438a82c7065d)) (q (ReplayFast.packedGroup 6 0x419c6fc89e7085e33a26fcc4430856277a6fbcdf70886110421a89e89bef37dc50a843713cd37de22284391a1537d60e983029bdb081c9084deb98f610bc6314de985220a645a74ddb9bd237ac1e38dda9bd737a474283c31d1537a67418ddb079240726edcddb2069379e6f382c305b63f526f3cf37058a3c1a6efcddf058a0b0c7964ddf9e0a0b6c7e84ddd9bba3f5c16d8f089bbb0b141618f389bb70f241e290229b9706640cb8dc3a30e0ac269fc4f909fa34fa6decf331f0a0b6c82c4db18b6214ea6cfc08509560f926cac07b0475364628191be9aef04940ca91309acb04ac6b24d6b835a10c490d4d65835205226aec6ad241532fe12980a48e631e64313469186a605b224ec6910abe1cc465f8d65093a0f1c6ae4cbf8e6236c416782c31bce370c6ed47318e62039c6cf47318abe3642348c6910a0a141c6ca46918d22372c2af82db05a21cc46b546918abe35dc3488d65197e04646de8d6a9aef37741618d769bbb0b3c6b58dc38c82470a6dec03705920adc6de8d7702ca370606b80ee9b7b14142838dbc814305940504d778a0a141c6bb4dbd9bea44446e14d779bba44446de4d6b8a0a141c6f491111b8132fe28285071ad532b6298859c8e6304646b2449d9aca12748918db0893b359424e8cad25a604646f682b7059237843988df8995b359434892be893b359434885031b2235dc9278cad093a380a656d0b3023237ac15b82c91bbe37dc398c0d702ca38e224ec49d0a02140c65f8cd309aa32b2367c6cf0e6136468918d658d2236446b252e185de0ab26c8d1251b214afe8918d76a4bb05941bc50e9855e0d4269bc5f31a6d1a4696b8690a13300b429f824b03fe070a713c44f1c11357608b8d5c9c4330d41428b9e9c33151c02081f9039136ce29f90989b4714fc0e14d978b1208ea6cacda3222236ca6c9c5df0bf91a46969869099cf06b48a046918d22366c6ca8d9107da141428185071c32365c24e86971b2633f467383a719591a5e282850724b91a4634886969b9714142838dcb222238826afc3a31abd1a5e34486971c4d371e6e391111c3d1a4697091230d22384a706d2bd1bf11a4670183ed21d21a4428085031c1a127495f8d0709ae3422970cd911b3f0e8c6cf52df8bbe43fe06b82b09c6b140428384509c6343d43154e278232192c87f4e198a06141496f4d9f833e190487f4d818a0a141c96846c98ba2165a0c8c1911b02449470c41919c324b4c96b8e271c6a0fb404585050322066428183a1224600246cf816f08da05143648e30a5bf0e84004846ca5bb14ac15752db8bbe0ac233ac67507514b663cc862a9af314142818d78a3df05ec2894069804a030412591ef00d1497692e83baa167141428190b2a1d3177487450b381b211b26bcc39d216535ae6bc91111ad54b5e281850725ab161c1ef52d38a02140c27552d1809a0eea967c6a70cdd4b3632f813f069d4b2e12a80a6a59306f410c513980ae44e2287c4f909ae17bc28792c7a1ea189a962c31d06054b0e22685d0a58301140e44e518c9215ea723c717065d391672382c5058e3912723ce4705b6394295fc45b097e12d424e83ed19e54af62c482510b394aee2c383e2a57308e495bc52903bd4ad62c983e4a567460c0e152b1823e043c0d152af89d604d427a52ad89d613d4955c13509790eb62a283c700860eb2954c2ef03c115b62a283c70ad94a9e17782aea41f186490752a5801e0f8a951c02d0052390a6e9c6af071e1e843134db987060dca6c3c017014935be6e6825b1b0935866c382b51b1a36e46b782c31ac1362631e85fa9b0f0ad46c68d871ba60b0c6c44d87856a36346c352a19b1a36ae15e8dd69b4f161c2ce4d8785aa0af46c34d838c8217fa3d0c7290f410ad66c68da725420ad46c182bf1b550ad66c682b5023236a2950cd671b730e0c95042b59b4e36e46b38d8307060ad46d5816506e936e615c8da69b1b36346b38383070a474415685df1b724a8612a83729b7336e46c182d91b554a7e84381c8a53b003c052529b87060e148e852998012005c0514d8d853e0e0c1c291d124ca0b6c6c652979ae6091c6e65295892e115a949cd59004a35ca948c277051a2eca947c5450ad54a362ee90daa5170e0c1c39284a513059c051528780e201cc6e692611bfd4a1612b858904794a0e2e585768a4f160429390c2a4d714a42ce4d85873e49ac6c252818e221b9a93fc38724fb2a841408aa6a4f714a42cb52798a62165a93bc299050a2eb293ac30f184549ce2c390a8a4e3165c936c5310bf149ae9348dad1bae49ac15b8e1b24da378a937c5dd21b949b61c283870bfa17fc295832303b949ae6d682c51bad49a61c18385070e499e15682ab0a5600440f1526587060e1470d8dc91bad498e038809aa4c30e0c1c3925f8b26021c11e406780ce070a92ec0050741496e14c8285175149665e4828118d9495e00483a0a4ab26ec4c6828313d11b2624e8a8480cf1b2403351ef8d92070a65cd1ef20ce32e421489d6a4a70e141c392518ab6015c0f1524f8b0e4292926c00f0145492e2a282eaa49301341df43d780ea16041eb52478b0e165a6d0c383070e45c26c2cd851b4106760ce818f024537262ef82ac9b7f145427a4dbb8daa1bc26c2cdc91b760b0c6c282b71b7d49162ee85faa487059c71c52418bba17f291fc117042d) (ReplayFast.packedGroup 6 0xa7c2f546298c5a19cc3144ded9bda48429d7d3c104ea4eba9e0cba704ee26e259bcb37050225d259ecb3d12f94df69be827717614ede26b93b6a7571a9c9d54b55892a2d529dfc13502dd4ef61ac8653277717bc33453b9817e068a9dbc50b26be1de29dac1a912894b1e35685f309aa4b1a9d9c3670f394ec61aa879ca25b136c1b3912d0f014ebe5d3828d13154eb691a87a6a757136c28553a98be617c459053a38d5a17c49d153a78ca648d43d390cea74b135426b8b78a747142c9d0c77b0ef21e643c98627273f19e4867539d80fe08e2670cce10be6331a9cdc4a32327464c88b5399897a064c2475397884602cc8b2c0f322c94d2e351934aa72b194409586e58cd21b940a3500f87a6403a9c9c5f10bea2f829bbc6a326ee18b29c8c425086a316a9c7c653065946968d29112a71b1e643c99360a71713842fa866ea6c317c49b05165874e181c8b2538986ce428a9c3c1ff03ce39929c2d04307864092963d2c70a154d2e2f793412696482a9c1c20b03e207f47a152d99bb64b6410d53418d4617bc9a05381874e411a9bfc4d7137d4df64e2937b84ea264a9bccb5105022ce259ecb5705022cf29bbd34b0cdd480e90189eaa6eb16b42285373a6e62f2c2148bd4a6e710c421e8bc68e631cc43d653718d5a144a51dc09314754dbe217843916d50b9638682e4a6db005c9b5c011017d49f60b48de685cb1c54172896d84b60cb2139d27d26d625b41438273131125b64b9827b12d94dae93e895312aa09d44ad527da4fa0a24149827d166949f693e828d04ee2ae29b4c10506094d9e1b790aaa59f469496753658d5a17c49094ee389ba024c77153639bba377c1e38e44a5f703cc240521389be45ec1b79212a20b110497d4f5ba20a0ea2778c1cd0431397610581fd1cb937766ee8e5d9de23d6c7c84de79bce3e2477982c71eb11b3e36780649c8b391472e53618cce19e4313535f8f264b3a9aec2451d514bee2b092faa5f3170497c862c9eb70b1c16d8f5aa5ef110497b535b8d4e135c8935165a2ca10029acc4c907a640aa9abc4df06d2428a9aac4e31dad4d4e191864aa6a30e9c8104e8b9efa07f4745534fa69e082c0ff8e56a69f3e1c0fe8e92a69b1ad4896845ea6971e4c3cb53498d62144a778cddd1df1377e6ef8ef0a68f0d943ce497f84f24c3c4bf5345878e3dca081c10303c54bde2b092f68b6716cc0d153438682068a97bc6b125ee144a9a0c4e10cdd2e1e5c384db16d93aee06f81a28f7b1ef43914b59827e04dc238497f92fe2cfc1408b589d6f04141814e3d9c7a3adc1e38ebaa53f4a7c376533f853225da99ec1ad0a26421684280c8a5831524960532181be4c82383c7070dde070a99dc1a71cdf0da43c04dbb805a498c6dd81c29c9704ac8de91de9c8b391472582c31cdd05e6074814b829605e40a65339805e070a4bdc49312f54bfe0498aaaa4731e9c33350ab89be45ec855814c95630a2c97f8ab1247225fa36fc6a70dbd4cde99580570b723c1299ac30d13350a461478291137d4cce147829113914a4610481ef1e8509e6948828f052209e44c4533180a6078298fcf811cee07cc72f4f81841607c47cd4f57840e07bc7264ef19f023bc41638f56a6034c7c147829113710a2e980828b051e0a444ad532f878e3aaa996c13f06a14cae02b81dea63339340f98e5a9c33014c98c46f78a8e386437b856a9cbb391472e53278be24c9a994c5f3264f4b1c2894d378be234da992c6050a1d16ce0ca85b304d14c8e02a848d077d4c8619b82b0a63f27641468c64a5234a444e3827513294c06980828b12cd4c7635185f10c4d4c6e75680c11cad4c5e7c482bb1eb12d2698b8b4906122d6a940c1cb01e64a02844c7550f3d072684481c8a6330bd40f052d980ae0ef2054c07902aa02a28b5d16b0a2516ce19d80830b653b9e1c792d90e493a5e77380c11d2d4c5e186831716854c561d384828f3b06bc989478f8f1e1e72851cfa52146117a989c6b5225e117a988c29913014c3e9878285050625ca987cb35053225b2986c16b014d4c2e06e84729c6338c42895309839a4b12983c4050e9518ae302862aa60b04fc25e5303809a435a980c28d05122bca97fd2ff12e60a544a952ff852e0a6455352fda1ea144a97dc6ab0c0a170431592f98f321e3297bc77d0f1f1e3c2e052f58c9215f25a6c5f1062e3f7a5a5cb4b06ce0d545a64b4b96960d7c5ae52f380f60292978c0db055d4bbe01880a4a5db2ad41b38aa6a5d701341de523985262d62911c12f01c91d7e0de875e8a4f0e4c29351b7a45e46da906d0cb24451ee629b87b880d307f4034450f8d46143a8edc4c524191d8e2178762a31b10c48ed46df86be1b7a3d4d2390f51372e06f8dca9acb131c6b2511781664632251c12d094543b62169116899b133487652bf84264afa6fac1011be936ce0148db2a58b03e496251ff836647fa8d1c1b3234545ee0d4917a8eeb06ec3ba445f8d6a117a8f9c25323e54ba61e18f72a5cf0dcc972c37902660d42908d21103f6082472d52e381a603ba95fc63d21f946fe2a5854d0d3d44c630282e8a2230dc411392cca16713a48d4506780f601dc1365023875247642004fd7826a12e27e8c52d0aed3ce602a83ba88cf064c0c5816e81ff004407f84669e5b162c1f34f098b0614ea782c55307793a0e02881a29bf3))) (q (q (ReplayFast.packedGroup 6 0x6bc989944728a70d4ca28c25323f9513618e899b060e1ab4347944d0f3e1e543bf870d269205ec0d79131053e0a844d5813306e20d32a26c31d13360c1ca2649999332272aa27c62d276a0c744cd83070d5a144c3c1944f0e525102a27c77b0f325136315944b8ac2323a61ac35f1869511e9898355130e26d2605c21f0432012c9ff4b998f2619924a7cc0b05322e62316d39727ee2fd42d585ad284a253c04f809d036218b4964920314ad50d6a2590e3043a00443af52038d2a37d48a980bf1d760082316c31d060e4fdc4a78bf50b5216b404e83e3284a1a3c89681ad288a33b45fc90850d4e136c1d4877b0eee1e0c3a68729246e2ed463e8c0d222e325c09a84bd0bfe43ec3168463192144b628489c9143e27ac90181af0d6a44b252bc21f043201ac0f1494fa72e2fd42d6808b286a0c1c4a781ad239633b452b8bf90d4e137c652936780b6087a4a7c5ad0a1227244a78a1f0d6a480c9b382d3242550d65fa85ad011650d40d68ced14ae2fe49b3917b01d21e0c3949237191150d628489c9143e50d40d786b5246e1c9c3bf920307515096a2387f8a2331a7434d94252232078a676c43d086233b2842cc77179f0a045e74a5794ea0a0452b4ca5a10a0ea25fccbf905023292a25c09d22ce438a4a0c28312814c560718470938327244dc8989137a27144e080b308561ab498a51ef93b6265c4fb8a17141a1ad48f7543d9eee4ff61689036a66b4ff45d351ed888a10e463a516585020c245cd4c0ba896302a649cc93266a2722649c31723d92fae65c8df913992f666078bb718fe45946494673973a2f645e2867317d53b9e5398a4d850a2932651cca3050a2eda4d3c60506223b9a4cdc99b287a269aa25c285171d408e3539022a89317c42f98a04a72f170c9e54e31835a1ab42218e309353276c4cb89a913ee28349cb89ea92a30d9c1b28950a88f23249e2c28110f1459605993c4972b18145ca4bc3a3962f0c140916518fa10bc6334bc3a3962e6c5e18bd7278a2fa2a22c8c7050221daa21c859050222baa1fc6af0d56271a5ccc281173150f61418984a8772ecc52a8bf727c22f7aa1cc43d088e28765e6828118e926664cc828314392f06a1c8bc09d330da47734c8f93723a644ec4a0b975e2646505899097df0a0c4dd4be797ce50ea5d7cbaf050a0a046474be797de0a64a1f4baf975e0a645f3543ba87a2852505c9c10506282a5dfcc6305022efa870cc6705022f0a5f8cbf1050232725f7cc9b05022fba74cc28313152fd6a1d8e9919420a045fa4e999d324382a1dd43b143551064e393e5129950fe1428bb0a76b06bc9da543d93260a0c4e2543b9d322722a1cc299050a2e9aa16c6950f720c04a1690faa86f2efc14089d6a49b00149264bc197820a046325435942e287c26f894ea7331a3c34a9398a8671a8c64f51a589be469275dc69d0d36036c75d46b38d660e3a8b5d16b079950c6357838ea85f29c46198361193d3f567ea82bd1f113f167b68fc5058a405297cc5610d564be2a16c01f056150ae2a983c0a847177c15750798c0a18ac83c82e6a8235044a1154298d5a1abc64d4ee78d5e3b9aa13c4f50975509602993fea847328c1b78a72a843154c1dc541f9fbe3c341638fbca83b015c78247b99bea1ee2a0dc8af116a108c4584a6986aa0d941b38a6894cf0d5462b836f14cd506618b8c16a82f1abc3598cdca82b17bc82050ab835242aa9eaca6b18d24f54631541389ce134c6834b4d86ce2d328cfc1a706ca467c9f253f19916303c9f88c788a9703dc087854aa8232a7c1418a58a2cb319c6488c7d22ca303252cc36506ce296254fc36506ce2a7aa06c69d0d1e1a6c343940ca7ff1a74347869b0d0e4ffaa07c58b07c5503610f821b063a4ffa2a5c54b27ad4c563018750a3df06bc9f54751874e10043a8874d0ece1ddc8f79314a8171a7434d93f380f201dc0d145b38d3a1a6c13182650b65424e34e869b27e64e748495409800a001c05f433781be0cdc155540780a20ef2a02c58d0471500e15091c0a803020c0d153ffa1ce078a9b3c1a926cd152e2a5855504394fde9fb93c8a7fb2e3c5d58673175d4fee08e81a2a74710ac9bf93a2a7f30ac418253f78b5216729c8c8c3272222c2982c39d073622fc9828898a7eb06fc0e088bd265a225a4d1c6a30be219bc3d68799263a482c30289a2a253137489453f38b1a08da9f8c605258d4fbe34a8df5212204147828849091d398e73181fd1e814fae21583a727d6144a9f6c54b0af14fae8ec915ca7d3004c1de53e79bce39141e28ddea6f34de44bb53e5834e0d941c74b37966e2d3a9c2d385206d4f8e23185eaa713135c9c453e1834e0da43c087a1278d4f7e2119026a17b194c85e93bca7bb14ac29885baa79f13fc2518655279d4f6e2fc8fc2a7b30c0417f810103bd1b9627286e4a7ab1a8c9ea53d783c608723c7c6ab0be21e3c31253d583524e829e9c1bd03820bfa87ad0f50c514e861b784df0be24e8489353d18f4e19a29e7c76f0f654f367fc85151ff94f2e2a58576a793160c2cd4db18b6a36c29e3c6a30bde189a9e2c42f22c94f0e1b78a38a78303cc98a5347839e0162908c309268d21260e0839d0bd214ea423c847109214ea72ece5d1c8918b630380f30d1e1a543b387110c59128632a812d094119ce21780b122c918b624091c108b6) (ReplayFast.packedGroup 6 0x391e1af8c2a99df1e4c8894c7d8fc610943ef4c35a25a285a607c09322512006403828110011ef627387bc8f431e843144bd9874e2f649054bf98f424c725f9cec3018239ca5f7c09308523b225f4c95117af0dbc4e549f793ee2f5c1408c7c943f2fe450f4bd9a11245725cec43d086233ba5cad097241d06e602281b893e7327c1408bf29367303c1408b9c93370d9c61a478d850a0a645d4878d0126138c74e85151d3d261e4a08944929f261c4d5454b8a9625141b089aa82f3391c387414d929e266a059d3f70d361a549cb814d0b5a05e404f809d036202cc18e80f9259237d405f9201285902ce059817903624fdc04e814d272e17148d48c0b02ae301a339cbd918d10a7633985f1246e1c943cc8b94816705e40d893f7013a027c0a685ad0b5602cc9cb868f0b42285c5d7927717d2171412a825323fa302c603812f026a00844d9806b13e505e69cb829d01f22fbc0da817897df4e5c14e8695063a37d45f792c9029a16b40598baf17d2047410f4be981f20c74a059202853b4e5c14e4ba386ba0d7c53b4b9b850206ac5fc8b9b174648c45f4429d853a302a97cc4e922792e5614086af24162e5431352d986ce0d7c61b52778fde2304140886e977f0a846284baf8fe221c414088c293e7449496c8bbe9367458c4e289f31432279c4d28a1113660dec5d751638d5e50ca5f8c0b1015e2f525cbcc0905022e5a50bcbf1142d451601880a29a6331cc2738c9e975f181426793ce9287139c26884e31a6117064dd84e71289152e1ac836912850536059939727ee1a7434d8687029a10845fa8be7036a147c249854b0b82027c0ab83a10bfe068c5d791450f1a2f0469b9384a28b266464785f127092ebe2a98415077105e6a0581788f1b0a64142843f175117060598be7272e06d40bc940b0a9703e4086854a82f349345f780a2829b4fdc0598be717ea053404f81790b822fd45fb85f10926282c2ff83a10c4631d464384e1225d188e2f886a303560c5c91b87a12415170614c8ca30be22f0435585a10ac217043c687990c46124c5d74179a7ee053404f80b317ce2fd44cc85f102f227a42ff8a0109c20e84897d0370f1714548204179933205345fa85f1191e2fd4a1f93f7013a027c9cb90610b421a542b092f90b820c1c649878d259250d48a98df50e6a1e6402d80210c460f340718991074a483a0a6d39701662f9c0da878b17ea022c926814d17de028ca0580f9129e0c340bc4bef80da50320bccbf501662f9c5fb85f10d46504404584931416180c905943b0f3e0a043718a7318ea321c2738178829b0a64355828519463b9c5d485f1034a0dbc273866f0f5e1b8c0a680e924ed1e2e5fa943f13321e2c4a69411138e27a4273831728821c9439187990f264e7c98e478b97ea2664a1f85a117de323c2f8856125f2170418b878b128a1e4c1b784e70cdd2fbe5f7898c9e6b0b5479b4861a4ee21846434a518f2a4c72430c28117bd1c0e4df8a010506263a316c5830b2d02ce79a85ad0c5a1ab49cb808b27ee02cc0d687050e06294404f809d0362458c964821f1816016c90180c9016202bc4304a51a72e3cd42d680b30e0a1c0c0d6862d0d5a022c289877d0f061b643948a5126cd44661868c0e98631ba491a8bab8ca230c2528c5ad016202bc5d58a51062e4f92861c1ad26e11c1621e8431178e0a04635470381663cd4316939727ee06b435685130f061ca43bb877b0f3216b414e81b1013a0c74183870527e2301c3a681350e06181498e4c07863a16b42d5869d0d36446410d806b02164ee2382c1ad0d1e4c4ca29870494b306b41408a5926250a76926940d0062046c085829c980731e463f911719311c160d68281262648dc1aa8ba48e0730045c78c03222e301a14ed40b014502ce79a85ad0a122fac059425f9e1a3ef41618f5e8167451479a85ad272e4fdc059809f013a06c4964869b0d2a087c605806b01f2454c3dc80bf1d76480415840b3a7ee4e5c284862d1e6a451435693b50a261ddc3a687030b5a16f411f81e50b421a5410c8c0b038a454ca0e912f062e262414e89bd13821c1405983ff241e1bec12f9097064e430a897cf870c5926de0d7912f035e26da8a2cf350b5a14245f58f35272e16b42d583070a1211448928ff702424b627fbc9b9276627727c3d3b50d5a3e1c4e593a1128926de989923706aa26da7c3c95126253cd631686ad272e022c9fb869d0d364184a2392c91e6a3e1c04f809d036250d4840943900b601ac010933d025e45127c3cf3528723cd40d694470c5a1ab49cb808b0a263e1c3be86d91fee0c5c5d980af26cf4d9c0644ff79e6a4e5ca238f87035a18b435685130efa1b643c187290116087c02d80c9015e2ecc9f28a549f0f3cd431681ad0b424bdc5e04f35a72e511c96490610c5a14249fb944d013e0274a1a806b191e459c6fb850908b23cd44e3831707423f9279ac459191e3fdc2b08f35059e3e1aa1ac09f25920274840869d0d3650d2a26d44d0c5a513c18b89c6a89f18b49da85a125ee323aa26c509289a4ed431686ad0a261e0c39494410c5a4e5ca2385091fef323c22c85611fed511e3168307063a511c4a7862b8c0a06b435694390a261dec3cc862b263a513c5fbcca305022fdaa27c299050a15845d35447a88e1424a26cdf7191d511e31693f7289e0c1c347944d138e)) (q (ReplayFast.packedGroup 6 0xa0464440b3853a1a5496281d5063a4f4c8a980f9029a06140da858301661a7434d8bf520c24f2c2dd899109262f0489c8f09074221842ef82a70f7202dc2f981a3270a04c404280ef0a2a41041978ee701d2138c3c68c74865f0a641408317179a41d4762429d829a06149fb85a10c5a16ac2d685c30b8a124c1dc85ff17860e7c14e93350ce617c49c28bff18be316c62c830d085212044cd875482f3048410d414d830a06d434385a10d2a053418e92c522a64f4c0ea81790b5a170c2e284931322147c1d083b9097e470c19790fb054a1704a2493851372273c4ee89d313a226b41bd86af09fe180c85e45c1943e276c50185f527090cbea1287fd0fb61f942f7938482f3053418e869522a64b140ea93d317ea41849e58991191e3c241d085df0e0617cc7f69043062e15844e3414d830a06d434385a1029a16ac2d685c30b8a124c28f83b9192612fc2ff89a9073e51249c289b913ba0d9c4d1414da7ee324c5fa943f20c202cc2d089990be205e44a787f3130e1c4c0a68be927ca51042df85c126ed05e6329835f02f105364cc8c9317ea0534302943f0b421c4ca20944b0f1d06162c186950c5616ac2d685c30b8a1cc40c2831d22a64f4c14f88490dd626441978baf22c627cc5f890fb0bbe0a943dc861f26e60a046f5461f8be248a463d8c330ca60d7c5cd9238865f18ac2e18185063a26443758695258a16b407c85830b56454c424832f27a61cc42e280b30e0a470c3a883170f6650b45db861f0be20e8c81b499180da087a3d9c327054a35ac29d47519d860304739811724551bae31585ad030a03e434a92c50b0616ac18e915310920cbc9e987310b42509450b89f7210a287c67691cb21f606b426d86a7054a4b648a086790ca631043a88c52830b1cc431580b327ee1bac0c287b3061a2e5a3d9c185062e446435185ad035a1c1418693651802296c26d899b07522fec3bc835f19dd06162d685a10f662ebc93b916313e62e5c87d85f10c0a264463d84ff134a061461949a58b5a31ec63984290b8a266c53881a51a620dbc0498bef1c963b941288c95027e43124c8c9f30b5a168414081ab246e2f545e5872109fe1ef491a8a5313362e823d9c5ad0b4206b438287b313664d944c8899b1739264652d932514dd1ece14085ad0e0a1e7452c836706aa266c5d246eb8c561cc42d68a17210a287c67681ad09b61a9c1d487830e521bac8b292368dd718ac2d689f70e624fdc84291cb0b42285c6768a1f0d4e136c0d683a90eee1d341ff83d307a25114a1290fb0d1e325c3d986eb133613d48a547b381f6118c3d947bd86ce1ef49f247318c5617142d685ab0b06168434a8beb13221cc418e92c522a64fbca0e91c313820c5c9148fef13ba283c1d389f88e6326449fb862b192626dc8b18a19138a279c4d285f106ce1814398934113fd26de2d68beb0d5a3e1c7fb899b136e26ac4e589bd06be4e8a4cdc1b10b861a3c1b8813323fa08b46038c0a932318ac2d685ab0b06168461a89c9060e324c9f791ee8c571684315899117ee2fd42f88be7035a1ab45e0921725ee1dec3bc899b0f321e4c9b08667062e194c71049918c5626444cc462ba0c2160c34a862b063a4b148a982a527a6075429d47f38d1e328c1b881bf23f918ae0a68bf50fe62f9c186862a8fe705346498be720c22fd405993f70b42323c88287f3138e328c4c38df724211d5630184ff0d46482c3cf87950ed648d461493c117f512061c080b109fe1a8c34785a10c062f649058bff14d61e7c3ca80f3034a1dac3aa86e90d8e12048c58651024a116c1e884bd18c10a762d0828103560c5c14e4b9b8d1e168438a874d21420ffc6018c948c3f16b434785a109f206b43568b9b176e17c474b8c0d0c3e144c3bb874d246a2e7c6168381231630c4601c3d119212ede35681ad0b5a1a3c2d08bb718fe144c8c6877707a21d346018c91827a12f25cdc281062e2e6c2f88c0d9cf203047624b9b862e2e6a5cec5f1173a2fec602835f0ca626d25cec6ad09f24c940c28c2e93671ab40d685ad13662e7488c86052652322a5cdd3b117491bae3758b9b192203cc6064d6b8d1e168427c86ad225a22ec45a9305119a215430186511ad60e0485a512d850221f4311886897f32fe491b51298f324c7261bc605061a1ab4993496d89b60ea23d9c5a10d2a123c1d28c8909ae408a197c695283a123a0c2c35f03090b963908715065e0b9238ec6ad25fa3572375ca17143e4b6469f8b9b0d4e30dc5da8c91181a0df432982a10c0e1bac3d987110e2e25b417641858ca61a02044c19303360224840417997ea50fc649814d05421a040c2818302f244c2389cbf5133217c4a1f87250f3244a2340c37d0c0a0c3415086810e261c746fad131065f05fc1974ca38d1e1a6c34a81b102660dc48fe816d069a08b407680eb22ce4204896920097ef2fdc14c8ca29323253c5f38bf506be194c8ae9203129e4c4c329835f0d5a13e434785a10d2a1c5491a86030c0a26440a680fb22a637d414f909721420cbc24789c3024a3c1420784bca627194c1af86ad09f2168418e814d0c0a48d4901c7a726fe433a8aec94f0ca60d7c0d790890e0544b602780bb258a4f74157512997ea324c31386050299261e4c3894c981f06b460750898bde26d626b8126929f253c4da4e9f8d520d6425191352225) (ReplayFast.packedGroup 6 0x108420e81a10d3e18cc4fd8a0f087233442f78cce941f283c2f78a0c93f732f421c89fa9aab000470b4c0789fa33c42fa8d04881f240427d84fd09f2301c67f840f19f9301e48084fd09f2301c2078cc9999610e4504440f895612a4480800109ee146428b839f199210442078d552646354c0d14d5589ee153c2ab8d550d3d332627b83b9182e153c6aa4c07920213ec27e8a07999210e45034901800213ec27b84f90842161c4808f8707be0f9400380810742385c6a98c07083a366428c8f9199a63e2e68384391421301e27d84f709f21a1c34785ad180e12446a3ccd31a0e10dc6a34f8792023e062c38f55810a0f926fcc695081e123a6ccc48d0822068a68cc4ff09f63462699cd33086e3302480c493248e366425584a9094a161c0008e1d073e385c70584791b1e24046a9839b09f2125408981170e7e356c20887511bfa36d41e288dc9203354c1cd84ff09ee13e4480908f1b6b1534308853a9b33124c27c8cf51982349e21c89fe9a4b34942f78d26886337e42184001873e00023adc5870a7517566cc82db1b69112e01b928880eb157c2e8406589fe13ec03a858107b100067c08e1d1b5e3d546ad80011b6608fc16b82db1be6363c92e844a800336bc10280291c3a14f427e86ed0de61bbc35f86cd0d821d646fe80011c16121465591391b8a151c020856b087e0192000c6f30d9a1bb43ad84fb09fa17542308001018e01927c0c3c9073e356c7aacf551c393de61698de49eab045c6c782d3024237922dfc411280d112e6ba84ff09f216fc84c80c508951bc601b86f087ab13fc27d83d4872b13ec27e85d507293d0e08b8d8e9e1301f40104e1d873e387277ec07700fa1cea3acc4ff09fa492a1eac07307a91bc60b2912a8897112c3ac86f097d706bc9a6443197d632e46578431194d3be61c2860f0d3d3bde2ca853a9dcf16bc4fc4ed58b121672762c08725693a1e02b8e869d8715bc29d4d878012361a75bd05f03c5396e72d82db058a3c0a734cfb71f760f1c7344a3b812a28ea74bce55268a3df2743c55b077939de249861a9ce72da42f88b669ccb0cf48f14e5b9dde0b1c7aa4e4d8a5215ea710d18705593386094917523764892662cce10bea17c46624deb9bd6245c2f9893a9bd717d42f889149bd31d2c38483e28bc317942f0869e9b77184434f85e5091d35ae23a8f789a6333ec2f88cf899df09549864ceda5761d2c384c0b504d91c1e12587068537092c84c81ff0de21c2414d4ce39952338c1d38cf08e0f1c1c14d4ca38aa2078264bd07d219d324e2ed85d90d3d324610890fc991f18fc2ff4c7f8ca2132c3324c7ba3ea0cb2629c6a709ae17d432991cd0a15310e30586090a75310619087b4986b0c8c10c4c318c1e4c22616c44d0b5a1aec2e84ac5884217424b3c6b112cd0f761ee841e92cf06b42238512803300641f2486182de022c6b0446988d212f2141c283158a259c1408af28e0721843814c1787725084605c5570d3d301e8df8576970b2e142be4bd9a7522f62601c1b3022e05ba5d2d23317492f065e08c8e8507300c14c828312a9300e55c828512b52fee89c826f0b7250825f8c0ed01d60e1c88781a30262459a5f7d22f0042443c025826e97d3410c81d8f2897b32c7c2fa8b2e965b2bd44b4829916592f560f381fb1f352f36005801300dd2f0e035934694cf299c5844bb786be0d9c6174ba598d20d546214ba181f2048a5c2c2170aa215da148c52b0aed0a3e147829105320a345c2428f851e26fa5b2d30112ea37a45b24b8d94360a345c6428f94020a3c4bc429196a60a446434b9f96b64ccc6504b9d8a5e4fa25cdcb9b169e0d9c5b44b9b86c60db46344b978a56501a567c5290b3129c60378047009a1072533caff160e25743118ae694b30efc028873a94a701340374a1f8b1e0f7a50bc5850b31127607c8304832312740c849f98aea27de35b85d093e7153c2bc49cb944e2bdc1b08ad69383299ca1746eb8dd63faa3dbc4c10f6d26f6355942881ff184407f49b78c323ada4d4c55b2655080e10189b7135231da4dbc30f063630724d4c3131801083610689a906260c6c5ff49b38aaa4cda4d4cc17061e319a493c5c327d9244e48f892708ba244a4d2c58b07bd268e5828b0308762be21a0c0830682037c0a0499b809a3c124c3c04b1091253e23c8ed48fe70c44568478d8aaa0772106cae7160e0c44566420396262ba41888ace840306bc0d48a2683ef3e2c77b84791f1d07ae77e81eb0f1907d69c19387263107a60fa81e91cb639340fb8e5283d3080410181e91cc908063f98e7683eb3e0410681f504023d0a424c55503bd1fce0f68e5e8f673fb423c8fe68f1f392474684791d0d1e3677e81f91f2240ec77c47559ef23bbc23c8f7e8ea3465c24c47319cf6402c1e490048e27098ca0247058bd24c52375cfe507863f82339c69d0d3618ae06e846c85cf1814173461f848e36ea2e0d00907d2400a240c22702660dc41a7432f899e3a7a14ec7490ef106168bd90a722e9053609c94268167168434a8185029a0a7418e92c522a64f4c0ea80b30b5a170c2e2849313220e841dc91c3065e12049c2944321f60a942dd8c5b18d2317c62e8c59185213fc35192330c064eb49c545bb85022f143118bbc890317c42f98c8b05022f8a197c69522a6470c50f832f270a4382197c5f52726)))) (q (q (q (ReplayFast.packedGroup 6 0x88e6f886971ade37346c28e150d7a08fc12a8d731b5a4a1c016909903921bb437980450df61b5c6fd8775044637fc2bf8d73250e0e0c0cb8375028602640628e05080611441ef84e918051af66dc8df08d2f09446d04391a4c2022c6d69297005a4a1c6c283871ade079c0e480451bf64c0c1c884031bc6381410a80c512a907266e68d851ade079c0e44391a4c235bc1c283872606153c0268403077e38141c883891be21a5c0628985062212544cb46979ae61bc46b043919b0a0e141c38b8f13120b8c0628d8d1bad06de31e857a819f03e41c2869f060a0d146e540cd950633ec26f8cf4813736dc04d91251c25026e7098d5f1afe00b406781b70a02141c06086971c3e0e4496b8e2500e6384c066809b07d6114471540cd925a1b4435e80cd2246366a34bc6971c2524b628285070082010c6e340cf819e092470640cf84823742066c0cf019a37846bc8e2e8a4b1aa418b87810e4a4e3439145238d4e4b3a038c0710393149429185210392088a292c1c312461bb429286fb044515b629f82051b66460c2b64923a53e070a487c30d054218143298a510e1a1c546fa48f3935202f474348dd89be06a4093476f826a06cc27481708ecb132c3d146ff8ede1d922dbc3870b6e1a7a30fd0fb0ba1174e2a783b88003174c249800113e104f609e8cb68bab00c478445d3800213fc27c8cb919d113de224875b097511868de8668882b19a4068d16d2861000606880010c761182207ca0f083903460008415081e034427c8cf509ee16b469944f78bbe13dc27c8c93070a36146a68c2105c6360c6a744158dfe103c06884f9084223742ea890f1b62187c1ed853b0c2a10542e945d5873a0e6c1cc85d491bb103c27d80d111e51bfe068840f09f213f4695440f89fa034424989fb19e1060e3d68799278d05de18893e081a3034430e846081a3034400085ed0cfa060c0be867709fa13e42078177152e03a437f83530dca35023aec4f5239d1bfe20784fd01a213e40bb8a9701d234fc27d8d3b000213dc37f8d511b1649bc3ae910b11ba035c0888e391412355c0618d708ebb13ec27c84fd1a7630943ae8dd50542314448dc13f0cbe0d3246ec60f221603e42ef90ff027e281c84e841303451bfe1b28c8c82ef00042fe85db09f213f420780d11a7e000427b84fb1a76247448d86ff0bfa177c8858c25255633fc1ed817711ba34f42d68c93213a2efc6a648dd89fa13e421b8cca8dff490400046c9a3724892207c0d1000213dc27e839f081e125c68184371aa6350c2d686c8881f13f424b8cce81a313e427d80d10926334c068849309f613e47c540d18002034424885fe81a3103c06884150c1a068427b80010d93324c2fb44158342066c27b84210d3e10541cc83b309f223742244415891e12bc20b440f8d2a03440cd8415091e00042ee839d092616b427c8df7195e16b427c8db1125a10fc3f740d181a21084000840f07b61bfc31e86c907b616b42cb46ff80020e7c37f85ad24e11bfe00084f70bee354c649440f8842103c39d44618bfe0002068c42101a21cec24985ad09f613e46a340d187360344210846108e2121400e8db10839118624984608ba716d41d9841c88c3034427c84fb1246108407d8df9083a0ecc3ad40d181a200042ee84f701f637e4649839f1aa50346210841b000217742ef85d3073e38046ec8cbd01a20fac6ba40d189f613f47008e0b1aea034423086ff07a932f627d84fd23e644947008e0b1b9e034423086ff00c91d6e1cd875a996f04e40104cab8d6e15d434f8bcd08911d5e0ca841109791c06380838e8033006429d40018eae13ec27c80011f21301e20b84190d2a283e0cd848e91db065425e4001800223b2506c41708321a3c8d94a07827e4562476c75711da387427c84ff09fa348424a85f31a5123ce27c8d2e91db1d5c27d84f91a5e1d5c27f84f91a36000621080010eae23b427c840f082e0e6430f88dd91ba1fbc21c88f291db13f427c8c070eaf125c2498e1d09fa1d5c4fd8a071c3a17bc4764a0789fa333c21c8a0c91db387427e8cd10872283a3abcd031a0a17bc67846d389fe13ec69246638be617d468a461f882e1cec24283b3032a112425e45d5a732105a224c6570cb614ea207c5ad0c5909fe2d6873a80030004249839f1c3a09fc5038d7484ff387420785d509fe13e467484fb1a0e0f6c33184ff09f233a470e859d047e09446d790d91b9e150401680c51796498c30f86d304fe1d5c22446639c2213e46f986631a1d175670e85d507de23b48928a078b0e167412a89019be60b5c6d746f184aa1bc2476cd752246358c16d8d688bab103c70e88ed22461752476c40f1c21000666484fd000232f4210840f000223b421b915b09fa1aec69648ed89fa33c2000c9f1081e0e6c0008e1d09f613dc27e84211202281c65b88ed19fa340c65583db0d7218cc28f818f13c6111468085ad1d86195c34f4cb789fa10840da84970a3e333c35d84371a85281e21085ef036a147c35d8d0519a210dc6a249f189fe13f46728cb709fa13fc21c89f0920338cc23d8e1722463672207c90109f613f4664840f140e33f2664c4fd09f2301e6648cfe881f129420789011c3a13fc27e839f180e345c65b8dfd1c160f1423c8f431ab5301e480840f073e355470e84a90a2e301c6cc85ad092e4f2a6ccc4f709fa) (ReplayFast.packedGroup 6 0x26ae558914d13562c9c4b2829915e126ae5cf89bd135625744ad81af1ab126f65798ae1062e4ec24d5c1ad05323564573496392c60b5c15e496392c63bec1608ee892c70afc16c8f5c92af4714782826e86671a7c2578200824b44040ff8be8823702bc5ea8e8721b2088489c907f020a155c47981bd070e3604026805b074a0e640908495092604748a981a3053e0be406f8083004200d45cf811b024a0a5414b8563137226ac4e28cd319a206a439989450e2a04d419986551385046e4de8a150236271c4ec831b0ace3faa08dc293035a31942218d52815f02bc3c880af1352046c5ea447188064aea1a3cd03175209f44dd411b8236153c4cd8bcd1b020e642bd8cff211e32ac8fd8962823702bc6c281ef03ce04846d440af815e0a0c4cd86b704e633fc026806f0062001c5e68d8107321654238928b250a095c34f8659068e046a238c04d00de00d402280af0506266c35b8d8119fe1a7c326835304e60134037803300622f3423883750362258c09a8ac102de153c562895692c7430469f495785062b2425f8957166645040d781ad12b511c635b869f0b2a0e6432c833f02373b0c5ca85d10236042c6b781a2815f02bc182cac712d20a0457a40af815e09ca100c5e108e102be02d83a5060a258c5998ac91ae62af455d8201015e0e2451140af887a1ab40574a238502288a100c4db04021ab421e83a90f061ca43bc87931b1a19ba55dcae705022aea6c6c43d04021ab48b5862108be02be55c8a27015e024c99e4d7384021ab44ae893d12b6257c1b484df26ae10d4291862122d5355655e895e9667362c4b24ac193360e649248ef70892141255bc5d10a9e15ea4b1c28313361aec599854f0ba211346aa43058506013403780330062001c0d88d71250a0d4c564830502de04d44b181c91aa9258e55b896512c613146b94ab79b162adc2628aef05022b02182c283135212fc6b9830512ae362e561828115e1255e4cd86bb1666153c28a85d0860b266c026806f001236044b289590d76243c4ab838501f2155c6e183049ae72adc4ad831721452ade0d68ab70ca635ca6bfc4431af30c5c3ce4d738be2049a55bcad705022ada564cac912d535c61b88fa89ad335a40b64d6f881650226b4c1332509358e9ab8a289abf28ac9ab8b148aaf155c30c92489ab31ac42b0916a9aaf06a42638f5a9aab124c9684d538ace45aa6a8c4e12065353e26f81a9228133fe2ab860d24912f560908bd5252233fa6a6c4a70cc1351e26d84d51641350e2a78d3f892a49224cdc5ad1335332672d8cc89a7b137c737836926be1c8a69dc5830b0a1a7a55ecae905022af2564cac905022bda40fc8290f860a0440f4d33a7e64ee2511d357144534c62de8d050532257a1e0d1c5136e50ac1e0826f0aae46b2696c295137d285650a829319352726865853b0b1209b24c0c9c912d20a1c4c042f985f24d0a643d1c5281e321a695c295052627a2682c9bb1a0a2ba252ac94d05022952643c74b04d51b7e22386de973f2cb45cf8297052a27225cfca1b052632825c6cb9f171a4ccc9884b1d94022c741498c869a530a5c14c8aec9a4b0dbc61c4d218d1e09aa50eca1d13d1346e35b861e9a2f345c13e827b137d345e5d68293131d32e60a684f0846f162411b4bb384a247c24cac53119711e463c88bb31329341614b8c749a070a4c13d898c976709f413d89c6932b26541498bb299ff2f5479d81f31ecd2aae5558b51052625da5eac1ff17a933f62d780b299e31a1434a85d0846f365c11b807f04dd33a62d6942a92cf02c487691d912cd33962c482531b29334e220917d269133462209208999f03e49984ccb8c324da2664c6bd1efd32f632e8350997308ac3d5471986be0a848e98719238128ee51d8974996f0f9462092b6995f163c25483e498a3100c7434c419d8a43641f04c258952287a610c1e121aa013c1364c0f858a0b5c16d8f00857b0af416182d51f910af678e82bd1e15300e0e6826e977f183c6204b959d8617f43254b8f86de17c4337414982520d840a44b4189a6392a1dac5ad076a107259fcb9521212cd629885fc9667124c9244a6194d22e8c5304b318b96165a550c2a11f7906460c88c928a0b14148c74a978a5615ea528d1870565034e06980ef021244724fdc43d181d27c629585fc921f0d7c4874235846a01fca0049978f663c3a4c4c5290a620ac49ec46638cc634c24c2c705241d25567bb83eb1ee924b634a898706051bf62c383e48df3402c80283c3200115ce2b9853a8de314d42ce46d78d1a123a368cec11fca0fac7f146bd9cb63f341618f2a8c7f14d42cb457f8a66165a290c5290aed0e461c386bb0b5e1a7a171c60f0601088e8ca816c839311348d441c78052018a038cb4716a20c445bb404587060e1c02280711b4237346b78243166a0d5459940719b5a01141c1838700e237342c4823d002e36ac1c18385055501c66d683530442095c04592a0808b36146f886971b9a35bc0228d59008207c435e823f04aa35cc94980711b5901166f886971ade37346c28385070e088c0228dad03ce09045508b35166208546f18311168215d49878b3e808b1a5c6b78dcd1b0a1a740d0823f04aa35cc6d68391250e00b40f38dff03921dd402286fd0df637ec37c86ed2606153c0e1873b0a42150494181c71c36499431f82e31bc5)) (q (ReplayFast.packedGroup 6 0x2094503883691370e6c1ce889b140e236a447c88f241e247245dd20f110922de1e988fa908b208463e482b8d5a142a40ac90f111d1b7636e89349027200c90788108efb0e6c1ce91c7096a0654347826c8dbb131c49543ff87fe134c26f892487ff2054262881281e303c42d7857e81e3208445a87d707360e74458842907fe230c0788899140e22fc1e986dd10561df40498095100e21141b88881844e095a415c821116a03c444c88b1073a0e6c50388bf07a6006c1cb800d07320294051914d0902066c45b868d091e22ec22e90288efb0e6c28a8ede8dbb22c41ce839b140e22fc1e987d70efa1b74458801b001a028c3a388cc8efb022c0498095100e21140d991d681e303c446646dd872e0e6c76840f181e20ffc46187d7104222d4458801b001a0e6c3298747100e028c0d2809309ce0d840a48ee10dba0f4c38a8d77238e22fa3a3c397073633fc45f83d3099e40aa078c3ff11861f5c41088b5116210a41cb839b119a03c40d2880719fe22fc1e986d98a2a409a078c4bf06fa208445a8429016213fc1cc839b073a194c3a38807012604a41b08ce10292088436e86e10e2a1db436386d9094603c406488bf1aee09ac25e868d091e22ec0798881039a20ac03088ae8e8f12fc41088b5085233fc45f83d309461dc43a183f087ff1f5c41088b5116210a41cd839d035a34c425f8747117e281c44c88cd0d4e194c1d487790f260ffc46488b70bde19920a4c09302910ffe1ff8821116a1df41fe85090fae22c4214857f002a00341cc8d3f0aea22bc228882b00de01847474d3f8afe1adc410850908a217423becd31097e1f5c41088b5116210a40d688cd0d4e0ea43bb839d07361d1c45f8a07113202c427f9023246a1df445d83a7115d1df63be849511911df61cc839d0c0a180c440920f11750ffe41088b50fae02c44588429035a34c425f83ff07e11d1e69885090ceb126c27543ff8e8e1d0c3a6877d0cea0ffa698c509104222d422887d7116210a400d800d0736412c45f8ae1100e028c77146e581d217d43724d03917e0dbc6b24cff89d22b82669c361222520862dc8820996f22643288a07117d2c461d3876322ad20861cc839b017a107a3e0c7c1052609ec3e547c18f8a0a0441047b190121ec43e08b1118f632dc51183971d120e5c1cc9021078a172c8194cd1872e410265bc3972082045c655c397073a40e423c8f2698f714dc2fe4be987320e6c2d6841e972b2c4429b85f716670e5c6f5904096232b845888925099223d2588cae109aa130447847c190121ec440a87c109ae206a400c5ad082d1f0640488150f8206b4221850d0eee0e5c1cc839b073a40e4810902b1c1e2c4440685ad083e02f44004b11902a13e41cc839b073a0e9c1fe8811241e125440188190ea21ab4302868d0dd212d424f881291ab1a343a848098f62235440484931021202640486bb00360e5c0068399073606d428f844d1016028c40683a71d9e40841f6901a91ab072446a88e911a22c44593c49311dd2c4657088f1072e0e641ce845d074e407a46acae10392235458888ff15820e5c1cc9021074e124c48c4b11872e0e6c1ce84c9207240ac22e83d311b3124c47e48d587360e7446a88db09920f4c827845d09262362570c135238d2b0627084c91255288e1cb8399142b40fc74489a3878e4082485c39720111ec640787b1026604d4451890d121624444d188b6921722dc3d88135121a04cc451891706b2242a4d1c91711d615fc2678e9f039223ea3c3c0bd0f0d242e1cb84c520112226444920f12151ec648b87b106ce22da3d8c5370bfa1ec448884971bd641aa3d8c5370bfa245c8e3890d098a406435384c50ca219ac7b787b105a21ca422f88b692af04647e144cd8ca2133435185ef0eda4f42479c5e508d5155e892912302dd152e6af8b0e895741fc8e242f9954e0c5c55942b3836248020a0c97505262d3a08dc8f304d902be08d926b015d049651c8293127d02be6c080af25d6471483f8557023643642c48a15017a268c11d8105070e04940908300824b047417c411b82360e8c05782b311e64394128855b133648bc1cc8ef7142a12542bd8957045641fc4d1914d1d0e0e1c026805b074a01bc01985ff02822adc39d86a10d7632dc231811d0e7e41cc25581250a9628141498c8a8a972b042a58a229583321414989fe9447288c80984db1581288e51189e1086a2742511c293088610f462c454ba466437c53089c10a96159c0d48a228283013403780330012094c22685cd02812b2663c829313d92b164f0829318d92b0652984d701992af60d893be94a7279c1498c72937b139454341419b02094456084eb137a05d40a04a23888645aa4abc12112ad270e1ac908892af02bc50a8495009a01bc01980350bfe2f644e143c19ff23e241649014856702bc08d8a15092a01348e28957215e0ef40ca818d00de089c2958009006200cc09083c10bee0acc511825102d9288e857822706ea3f0a50ad139238a4b4208dc11b1a8615f24d1c00714a517ee3298c7a823702bc1c38d81009a046c8e2895725a20ef47828195031a14ac1359103001200cc558822705621254249845720ca17ec6f3411b8236268a4e1cf7f1fda0b3c79549bd820a4fea4d1d139015e26cc479805b074a124c4d149ab9a622c424d1c9a3092a26aa4d1cdf71345) (ReplayFast.packedGroup 6 0x145420b4425922e006c40d85a507320e74266920f124213f423087f90e860df41cd8cff25561a0449a868d12121ab4212850b0eee1ba42d3887d01e24c2441f82930ff9169625f8ae11581133600d881b122e1b2449a8cff11f22b0400d881b0d9224d467f892b0ff20df448b8461112a169448488f907a613341a98743072e0e6c36c89391012239428a93de8db30df435588a88b4b13ec3a18821100621f449c85a50d561e143b5888909262482364c01b1036245c28486c909d62e52364c5090036206c1cc839b073a235495544cd912a006c40d84610ff21d0c1be84cd19fe2b8449a84bf09f21ab447c86811212109428587770f061ba439485a70d9221f2340c01b103633fc1cd839d25561b6424c44cd912a006c40d89170ff224ac26689350d02132447c46819256230c45b887d0d0216962d385a51212200c49c468189f6118434048b7904203c44848311116e1c841c781ab0ff922de3b684a311f1133649588950ff2245c26084cd0eee1c548e946c981e20c4422f44cd8d5a142c50788e488c30e6c1ce864d0caa4aac495401b8ff212b423086c90ca60d8400d88f111d624542668b2680371b240a1846109e612b429b85f70ff2006c00688f7121a24a449980a3073615fc7708803116d24ce04987e492531b241b087f90d4624440d491a491ef0e5ca0a46c98286118427984ad11f224ac32a880712521b22403c9171256124c47b88e488c3118432981430a6e17dc00f8397001a245c0778deb01d23caa3bec49312420e5c1cc88031212239421183a70a2a4072256c4ad09ce138c48b44ad91f21394475446192660e6c1ce877d095a1a3423084b48efb0e6c1ce86830a2e12d2256c933095a471c230c1430a6e17dc3fc801b072e00341cc839b014611842bf88030efa1f943fe87e30bde14541fd477d8afe200c28a8093097e04a43fc8929244a1b8c3d7877d122e1a8c669477d872e4d0448484291da5118625f81290a6e17dc3fc839711f223ac3ef86a306c217bc0d284610a2a031481b44ad926614dc2fb87f9072e062449484ad0a3e1df447c88eb09ca50523bec01b001a050c05185370bee14cc1cb859d166224dc04988070efa094476349378fca1f6c2718a22900f19d41cb809305024d5443244ad8732065c49985030a6e17dc1cb84ad0d3e14542bf908f1bd64e1467e87db100e20b2499c399073a2062494c3570ce91b2609487f9122a24a448889350fe2138c35185ef0d9124a609486ad035227ec8d287fc922b1fe447a88f911d606a4844490797324b1a47bc7f9072e0e746a1903908ba23f440189131fa2158481f48c38d5e19d243cc7f907320e7443c48a98b464f3a444c45d25f521e630186051111211e1cc839d0c061814461481991aa35723fcc6750ff24f143fc8cab126623dc21e891509aa06b428687790f261d241cd839d104203c448386b510320fd41e98929140e22a48c8893a903323dc3fc80931032022c0788299126e16bc65589330d6a21e429985370a5a211c21e891509aa06b428687790f260e6c1ce893b232222a45038371229a13ac837487984ee34c443c4d5d87360e7425e92af096932ae47b857f1006241c48a8cab1aba33fc49485151a85357648a8cab0ff2006c1cb800d1032028c6acc0931aa714549aa4cab8afe200c48387f90852006c1cb800d0736409c1e9892919fe206405180931da5288e1cb90411956045c5114d43872e0e6c9ac46d987320e6c1ce868d0d1e1b6269fc0b3082d34c614680f09a071f6c21e88d0885710ac2208904996f06bc18b871c8e870e641ce86030e85283e5078441127131f61b3831708bd303e7d2867491330e6c1ce86e9246a194444c4b99862e19d2428c851140e21b2507c42108561dc448449238b4e4faa48ec31b26ad223e1cc839d0c06181444748cd89fa13ec48c488787320e74443920f11f923163568399073a189c6ae87438c0a1d0a409c399073a180c302881291872464907888c917f2e643bc48b5898e06a435393949163281c27548af86f60e0407888709133249450388a490b30a6433a48559006165a278ca0709e11cae1e9872a8b0319443548668844b01cc1238581044906660cc869e85ff183c17f43d982660d22001c0030e8a0f62426d4430fb5152601485491245201e149827d01e221623ebc3890ce91ec641a83a71061166e2e5859a837315240dc4753904211423a3c28110f91d0e44a920f12411b861bf838110991b66507841e8ceb23343a388c50db219d42108771272119d636c88c31162136c3a388c50d4e1b843a186750ea61de43c9866b06a61ec4457477187320e6c40047538db24eac46146758db219d445888bf0db2230c26d86a70e86142c3bc87930cd60e741cd8a0706be22623a3c5bd0afd1b66370880719fe22fc45887470afe200c45a83d30db11d1e45886e1100e15fc3a3880311691d0e1cd839d0ca632da370c7d7073a0e6c3b8857f100622d43a98a07113222c427381a5012610a40a486e10e860fda3b8c8b109ce0e6c1ce88c30d4e06a43eb8093087a45241d488990ef2281c5b88d028ea722fc45884e701e221541fc83d30e561dc43a9941b222d200e1cc839b0b5a113420b46dd9036243c40143ff87fe1b7440d46d9872e0e6ca0d86d8857b303c15e48db85ee078246cc4f909fa13fc46c89029193))) (q (q (ReplayFast.packedGroup 6 0x5fc1cb839d12263f9a215c17f07320e6c3ce90a3084210ac25f8a0c8803006c885832107320e749078537003e0e6c2008913140e0ac2200c17f072e0e747f343fd8c0e22221bec49708b105fe33a850b093e0ff41be882111b20e341c5830700361f5c1cd839d052620c424a8497085e02c43d88835107220cc3b18b110a26208c3bb860f0e9a100433f867b090611fc0bf845d236a2322285c01b093e0ff41be8821071a0e2c3e287e3092a125c10482070fd21fc41d3884522d50ff61fe84ad892e006a1fec37d10420e341c5849f00360ff483284ad10b2241424a8c310a1512b6410849f20ca006c3f187f10fea125461893490fd212b43e743fd86fa20841fe801a86fb0e341c5801b0fae0df43e58497175e21941fd839b073a217426a887d0d56476c428437d90ea0e341c5801b0fae127c1408495092e1fa43f887e512461f8c3b887df084213543fe86ab23b60df2285c891125e466448f44ada342455a24fc49f00361f6c24b88592886238441083fc893f006c416831501e244345df830b1105126e35b85750c950ff62d7845113f10fee2218d0284bb1a9c893401b84ba23e400d850b099614ca1bec39b073a1fb450387d28037127c25685370bee0df428587f90bde006c2bf85a107f6126c1fe86a309fe09741cc839d0cd21e9c37486030c0a22ec12e88ee8aff38dc28a8e2c89370e648248515208d006e28587f90bde1a8c24d83fb09fe006c1cd839d114a22bc4478a07124a194433487ad0f4e1e6444c93c70b4e21c418b80f0895b1944299449b87320e7424d920f0a12126224dc7f906fa142c24d84d710561dec3cc84ad0c0a4f1c1888674895b097444244a38c0a0c349e3449b9bd6142c1be801b0ff20e6c1ce88ab140e24ac260882b0ef61e645cc88c487f7142c3fc84a3095a097447a83fb093614ce12e801b07360e7444f8a0711e1126e28584d7095a126c29b85f7072e13ac82044ad8a1614dc2fb825d0ff20e5c1cc84ad0a6623e447485ef10063f449c245338a1614dc2fb825d00361fe41cb839b073a227c47c8a070bde23c4265878a8a170974475437d84ba0df447544a38bde0fee12e88f886fb097400d839b073a0df412e87f90946108429b85f704ba0e5c1cc839b073a0fec81e850b08ba23a460388ee8a17097447844ad84ba2342251c5ef11f10df6503889e84bb006c1cd839d0afe0974210877106fa126c50388a10846226a1bec37d0afe097429b85f708421dc43fc84a3072e0e6c81785ef1212108c47244a386fa15fc12e85370bee10843b887f90a660e5c1f5850b0bde3b6c2ce8255201a127e1b3867484bb0df4256849f04ba0df400d87f907360e742d284eb140e357445288ab0c9a1ab42f784a28b4b0e5c1cd902a893f097424f83970736169428a902a8b4b0e5c1cd90268b430e6c826851520a109761be801b0ff214dc1cd839d04ba127c2d28a070bee168445545a584ba127c2bf880306fa1fe429b85f70a1616862f78397225d142e49583d31211127e256837c84bb0df4256839d04ba0e6440c425d86fa1fe429b839704ba17dc27594151255097612e837d0ff214dc1cb85f709d6505449a425d8b4a0e64410837d0ff214dc00a852d073a1ab428587770bee13ac3a884990c02483c0f186e109f620841cb85a1093e1ba482085ef10fa09747d345a58b4a1a0427586c88c4f181418886268d931fe41be8537072e17dca0a89088d031fe41be83d3108e241a2d2c92507a6240a256c4ad09c2169440d45a1872e0e7481c418383064d02212d03f1db20fb4816437d922e0e6c1ce801b1146281c48684250a6e17dc1be857f100623ec1e987e5085214546f5904c884b006c451839d0736281c275837d8a6e17dc1ce839b0036228c503890d099e2cca00dc681084a0df400d880f0b4233fc48684cf10f21fe435186531bd619943d687991732189a2d0c37d0d021fe421286a31bd61682355d191216e3e922d0c91109b6194c251c6650f5e1dfc607437d89460df421287f90cea133440a44a38ff2006c212868106fa1b7467f85a1094619d22d0c4e10bde1a8c32986030c0a211c0968742894713842f786a3277a1eb43cc93c70622223424986c911150df6340842509c21fe42f785370bee0e5c82086ab09460e641ce920f0d02109427087f90bde1a8c329801b0a6e17dc1be876b19fe204427e86d90dd216841cb83990736145420b83fb10191dae1cc839d241e1262355c4a3084a1fe400d881319fe1aac44744a385c21a0421284e10ff217bc35186530a6e17dc2518603108e04b466884eb0e871dac3a191368ed714cc1e98855110d128e340842509c21fe42f785370bee0e5c8208399073a483c21287f90d0213ac2bf88cd09c21a8c329837d1006128c47f89190db21ba42d3886d01e2188c3f646d98d461e9c9de8674894713842f786a306fa1b2447e84a3279e169c3b688690f4e4ef407846c989c2194c3b546818ff21094351865307320e7436486d919fe23ac47885ef09961a0490788ef0ed71d943a1c76d0f4e199236cc01b10151b263fc842511d623d4355c4cd0ce91a063fc8425121e2212266c653035e270a230c8890dfe1d92212c8f907320e74266920f124213f400d881b08c21fe43a1891706fa0e6c2d2842512561edc3d189350e72201c3be89390d561b643c289090b42) (ReplayFast.packedGroup 6 0x164c11c47e39ee20b1c7a947df817600823edc1ad21111f5e1a881a304c2447a3e9c28d12b91f3e03d8cbe867f0cfc1ba46398d2a1a1c325462f8aa206f431c862f1926164429d47cb8aa2084c2bc45538aa6302a230c46107f91f261b690ce8f8b0c5c5fc400d801a346a3e0c00d13911ef600691c88f7300344ca4573801a15ca27bc00d09ed175600685d48893003422447b7801a36d209ec00d0279088e00682228c3f003430f47b1801a2fba3d5c00d23291e960068c428f4700345f84791801a457a3c5c00d1d851e160068ef681130034044477d801a36c23b8c00d236d1dae006920c8ec700348b3475f801a432a3a9c00d23f51d3600691a68e8f00343d24743801a43ea395c00d0f551c26006875e81fb003407e46ff801a4202378c00d2105008600680208a77003429d46e98dd2090475c46e99e9a091475646e18e9631044d287088dbb1a3c2e84199832e0662355c6a90d5519ee0d4867a8db3133c39546c986a6258a0c8cd85032119d605c8bc28b6716cc33a466f8a7219ba256c13709590ed605d83b488d316bc60143918a020e4209cc13908d1067e03d819e8d8f00047034681801a096400c910e8cff1aa43de467b8d4e469233ac58d212519be30987b88cdb1a9c9094527a5d23dda0ddc1bb0a4d19a61aa8ba2803b007400580ee8c630a0400c43d987b2169611f86f08b431934328865327e916061aa830915410f661ec858100320a043e343d98b0214dc29a83d92592169429c81c127b50f662d083670c62006433483d905420a0418e87cc87b30f6400c82810fa118c618383670cda19a40df8019037a18c41628f4704b63cf2318d33b0e461e4c35487bd0c62199a336c3670646006429c81bd037e17e433688168c6307040df864d0ca60d2c44e45818a6e160431883230cdd18c6318866e8ce307040de831f05fd19be46580190a7206f40df88c70bf219b62f88f9f04b63ed2334c019038206f40df8fad04b63e52318c535259216962ba85968b03232c2c0884311960f641b788048b030d7c44b45378032160429b88288b43006414087fa8b03006412c827b103d15fe35491908a6f09f43ea45338d4e144a296cf591ec60ae4779450d8a7217f2230c6ff0f450f4e3038460803300640de81bf215e18fa00cc0191082214c14687c8828f09041258eb28033214c0df80190ffe069c0a3887b0d520da412b83d3011621ac42d82e9242a213a1e9c1bf04ae022c5a04147803221ec3ff8375028e0ba443540198032216c43d84e110c500661ec884f00320d4c43d87c90ca6214c35481ab0a5a1c8c3c986690bea218a00cc3d9109e143442987c90356006443786b510b610f41d487790f26464443d4019801a216c42985390a6a14bc005853309d20e8443d886b00320d6442b8439200a400c22683d310bd14ce00581c910be215c1d08b9d09264d44433414790a6069c29687230f261c9c37187250e2214dc1b481bd0256134c3288533219e051c43b82c7177e125442591c110cd14de42981bd062e0c2443b8bbf109514ce26985808a5b214c1b381c1037a1e04183830921f2212a1ecc1c1037e0dc41ec450d90e6214c14c87c885d304fc174450b8cde19c433644ad85460d42241c485227111fe318863b0d3d11062e285cd192510ae2d7892c8803182c2ae43ff831a06540b78171013e0dca1fdc03500dd0e7635b86490ba10e6e1b38a8a8733003432c865d1d850e5e2d689f6865306a40d381a513890ba60e081bf0cbe0d42141c1a909ba10f40498ca483d71e44141417f86ce0d9454a40f1963a34a46968960803f341469589aa803739ec1e3900a801b006c078801f092e003422082e8803f007c07881eb065205fc00d83970732045c09086eb0c7a48aa174c4450fe107ae0bf801b072e0e6402d8ddb0c923f92078c00d10b21f6a00fc01b092e00342de84571042418200ac3c71fc1003633a81eb05d20e641cb80f1003600342ba8ddb003e0054296849706461d4c9eb42e981e2007c00d88910fea125424b891f125e2c441ff906083d703c400d839b073a048424a849703d611fc4978a0708560d5445341eb8036125c09080f1001a05fc1cb83990aea1bac3a98baf084205fc3ce836703d503c642688e100360034773842101e205fc47283670f3a0fea0f5c7470ff900360f582e90cea10043ed800d002a01bc19484ad08a10fee24b88de85d30ba41498674865305fc00d83970732376c3248e7085d3007c41187c5105a006c24a84ad106a20e433a8b11080220c20f5c01f0036125424b81eb1076208c41a8833107203cc30384fd06fe20b40bf839b073a1f1458881ad07f620c45f480ad032a20bc26a850d0ef61ddc3bc87670e221b1c3c9888905d220dc50384bd104a193441f83290d4e19aa0f5c015003e14b40f0850b0906006c1cb839d0c82192408c81ea8a17235c03087e4890707c40bf83971f2d100641087c087ff2084482419f849e399200fc401003619d40bf8497003e237c46b938911c9007e2418015001a01bc285801b177e120c88685af092e1adc3078321221603e41c2817f0a6e007c1cb90e3033e1a7c158908d18f60ce427783ff1fda3c4c16c890a8a17006c1908117177e120c886882107320e74907817f072e0e647f08e711ec207f43d8449fa486095a241c01b0642183c63d849a88ff)) (q (ReplayFast.packedGroup 6 0x201c2ce46d38da63462436cec9018a030473e486b8ab2236a13bc1c51b0a1f8417d88070a7509d613a828d04ee2ea22e0c5c1200903f60e28d85034603f43fa486980221ec2433c195031a05c2432c68d0d06192a3e3ca170f8d218e7bb8e5507923df2430c16102ae068a42fd09d09d51f4e41c8ef288ab436422a42898d7610c2143c7d3050e0a244dc485d98ba0a344e8485b83621cfa42ccfdf05b63c3242bc0d710591f4e3e98ae690ab0aa429d482f905e4052124c3d90491123624683ba84eb26ec13a898c90a70c74928424d85de49420a3c84b028d090e1698f70828f051c1218f47048a3a9c8928f6a828f090c1208147224a3eca124c753069d090e12682430492212c75191251e912146086884f8ff60292426c23f0b3d212e11f8ed4908f047408681a2908b1eac0d1484381ae0082414c449105121064ce89db062226e241fc30d181120ee09e84b8896b112425a4839859e0b4c7c4427b932609ec4e244bb8d2612ea41bc9d30502317a41acf6303ce3e62419c1ef03f63d02418c98b137209ec4ae482f85b63c62416c7e1055d20ae3da8bbf0a9a15ea414c58f07cd12c62588198904b112425d482387060e6434f482190420b3c15b8f0690433c441618fc0903f04ec09b8020902b16b49f64049806e041c08887fb102a028c0a78048903706348b04819870a03e40d147e3a5ca0d2a32dc31f2361030e74080c320290af615e87e31dd90f6e1ed865b11da107a40bd1df226a4332118c231027645dc136481580261fec01b87630145014e029804f034517a607185e9254d046e4d9811b1351204e7938f2508ea3caa408c9a924a20c7c848480f8106068a406c65306c223722ecc3e307c2163c25c45cf8bee1f5c2ec85db0b8e173c34f47d7852217da04dc09b0fad015604d80548c5f026c31745538136154a220c09b088111fe04d847e9017026c7104809813634ca403c09b1a750cce04d83328403026c10042b381360aca069c09b01a51e2604d8788900b026c9584235813608d2401c09b14a116de04d85b6819f026c067462b813618aa3ffc09b1b751ff604d8dc28f47026c3d147fb81364fca2f0c09b0bc11fe604d8c928fef026c60b47f581363ada3f8c09b22051fbe04d8ef88fd7026c97147e7813646fa3f0c09b230d1f7604d920081bb026c06e474d81361d323ecc09b2311012604d80488f77026c3dd47d58136439a3d4c09b0f511c2604d87088c8b026c32247d18136423a3e6c09b213d1f1e04d905c8d3f026c34f41a38136068a3e1c3071bd91efe35193ba8d37026c2f0930a8d13026c02a83bc8a0f481c28346718096084c89f463f8a5615e2318c6ef0d824a3a227c6491921026e22792d3013518962a885788b4b0c6c93a45a193fa135c5094537979631cc14089e68a072c542628b0c8a03003c037444f889e140428185371a0e343c2658cf48a6f14dc26b84c11a1114de67d84c519e5141e2638a8b098a2a12263c4c709be3422227d2d70a6e140428385a107d2389c96b85a10a6e1404283844f07da0fa431245378a6e1a6c3448e350ba114de31885070a0616941ef85371af6172c1f78e228c630fb41f485010a0e18c42288e088c631404283912508a235f22d2ce350b4a0fa41f68e090c4b44946be45a58b0e168671a8e2307de35ec29bd1251c0514d6002929c8a1b182c304878488bf187c2b8878485d3181c97d42e586b2428a170c5f10cfd096e26d8bea803b0a041498ac2802714dc31f81bd002615d43f840138a1a0b840098019038206f4172825b1e763e741628f9280270b841ec8353003a231c3fb88e3002624c4221879c803b0f641a982e90faa1f6400987ef1af210d43ee4013803a18fc28681c1002614bc2268493023204841df93e685d3117c174863f05c2007428681c10a6a04640908e448a6b0f641a981bd00b6086c2af85350b4222b229ac55f0c0a38c431288c10d7614d42d246258abe0f641a985a08b4b0f641a988cb0b4306ac4d3453587b20d4c00c85f10d4618943cb8793050223042d0844d036a147c25f90ce88bf07040de831d21f10ba63e68019050221fa170c63f038206f418392c90aea43e417082e9062e21fa170c2e1061a0ba21c0c2db1dfd0ba64498309118d0b960e081bf1f563d141628fb0803b007417282e911ce10e446942e9885210bc4674149834a139c0a442e58fc200743ee84230fb1007600c801d07020b94174828111810ba631881ad07b20d4c44b82e9117a476c46542e587020b9400e87bf0fde1f4417487eb098e04ac1ec83530faa1fec35a8beb243e0b4c6ab4381864e0b941ba83d885cb18fc00e83d9003206f42d282e505021fd44598843118213fc2d38371112e232c32986a7070221fc48788c70aea30d21c0c019070207040de8ccb0ce222e44638603216a430a172c5a507b200640e081bd0fde1f543e3827b06e21f0c3e887fb0ca60b943e68ccb0ce21f9c3fb85f1196d0b961ec835300320c2415082e508bd007629a801c8feb006412c827d103d007629c85fd00391fc610d81bd186a2f3200ec1c1001600741d08cc88db3464c36c45358032096429a81bd0016143431f87f107421fd4598811703ea086c40f47f5838233223f8c3d9038249f48d447ed832e063c430405580aa3a0a3f4c13f0cbe473c237834c8fcb1eac0b74593810e) (q (ReplayFast.packedGroup 6 0xce43fe48d1826a2342486c4a709d5242e1b4879c819f206444b80ce91a3065c0cc813311a124261b383651495241e1e28f72920b473c23788d283bb07140ee87d59b0a1f52481cb4f0f3a2d8a47fc553110923f69d28b8691f72b645668b0115fe118457e48f9a066432476b48f78d6e448225dc197097523d61a78137105a0d2a478c021257604e2472c13d1ea923764aa8ea889bf137c53d48db855e4b9a1f4c3ef07d23b4230ac6150ab9235e2d789868a97152c57448d58f4a208a457c383034521ee24a9420909728bc5128311144d20e67f28e7107923faa3e9c3850a76225c3f093d88c6b2b9c1848acc891b003c0ed436b80aa12340d1423b8a9a186a11cc083047608e409b85af0f610cf61b1836b06da29da145c5850b3909e693581e281431f4c41c82d11e6d00e601c823f014209e41c3824b91b6285c46a42458ae2170c2e580130a7610c42c3873a84831f843c54233912e0c020a3c89722a502860a3823301424af4891828a846708cc01c85c30b92004c0a3823f048a090487290af033602e42a890fd194609dc31a82e2848b08cc01c884b21ca42bc0c6819b042245a2120c589067a0e1c2e488bd0fce15ea119c0a1047e08cc6d0824b048209146b34233873e08cc01c823f04e615c42e185c90026051c46b833b0b1247c48b8939d0a76003c15a88050c26078c10b4713a25e44ec79142758f1e0f148128f1f08f2407a119c28b014300e42e4814704ea02842a685510465028611f8147007209d405087130af508ce43d85b6814308fc0a380390b8609d483380a10b92004c2ba857111ba23940c6819b017a08cc09182130062222485788af0f6108ce2b885750b8617241088889215e08cc15a87b7093123961c390e50f82067c282849891bb33bc2e591a925950a3608b88e484eb00e42e585c9028e33bc8f988f10a3e0a3489293af04ea2372478c15f259521ee0cf90ae8c6b1adc31a882306e51c4e2d7838720ce0284324887b11e21c4c87248f18172206c477c03100dd23b68f2908a91d711ec744487b870e21ec13548e9a1de2e8446f48af846622bc29d48e78d5a43dc90b48e58232085a13ac43504e9238e56f8653165523863a9835080fb01f420f48df8aa21fd246ecf7704823ee246dcacf0aed23569e487888e27067c03d87130f1121ee0cf878890d3196432e8572856b0e0c34f82358f9a21a2054c65906a100e611f8039015209ca082c87b046902a611f8105056a00c40a380a90072235246ccfe50c4240da46ad2ef24d601dc08e81211032295a15ac105047e051c01c83a3056a235446bc33b0b124e7442342b5847e36841258241048a0ad2125cda5049635b246ac10507460a2a2ccc8070b31234e32f932c91a3201c33045278a4e3df2467c4410bf922463fc85f8820b00e411f810504e521f60aa87fb101200140524679a12244e2145c89110f909362f090da820b00e49d7821f043604140098147047e0dcc9358679257a1d4c12687e28513047c08c816e820b086c0e28d85043e00e48f9828b028e08fc1bc837302be05549d7912505123a1c126913924a20d4408286dd0816068a146d37d051a4dea466c5f1193922b6634888f8be2319a445cc3d115a304a33cc147257a19e236ec6830db9221602a83be909b005c05f43fb80a6076a145c03904f10a2601c8e97048247cc73442878faa1fd20bbc60502ed00e60a38039109a0a2c42585af108201bc018803307f643940c68195015e436411f8287111e0a241bc484d80722134145c03905152136143884b215e4364743888b224a19e633c824b048a221442683c71c9d232e44b869e91931a3419c8300918f0e1c135826d009e22e2462c04f03c12106007884091873da47a882c71dd523065738b091ac62c0a45ec5af04b200641c386b70f4a1a7a45dc4f5226522e63ea81e0916f3b3c76c83c71c8521f69ae8f48909b3aac1228f4a865f0cbc4ea40398072051c11f83728cf338f41208885265e38ea144d22702dd00e6426884b215e439402780b5031a065486c85af04b200640a3823f007201b405283790ec605bc91385d105121ba201cc84d109642bc0e681d121ca013c05a819521b216bc12c8019070e051c11f83790ec6206c19188b7067200e42e68451092621f201cc84d109642bc0e690e5016a43642d7823f0ba21aec21886e90cf2029401c888a916f212c42690af04b2006411f81d10ea61f8a434c6590a75210600288688507141430a853a83030604141483f907e327233cc14706a619e41468c6318d2319c5ff81ad186d19e64dc88410f3a275a287c1ad0fb619e428748b389963252457c0ff09310cf619e8372915b243c66c48ab940a280c4d0890f136122a626084d7193116862d084c1098a2812453c4d7228122962948892914711249f148a19db6188476c489f8bc2227606e90da91373fa423d8fec91333ca472483c71e3d225e30b86130a7522562c7869e912714c430d488f911e2246120824b1d69223e2938884911b00c43e7488ba1b23a1c74b82411cd1222611b826a910f162429d48859e9e091475748839016039243fc1910bf121f634f83510fc2186a19dc33b0106365a43dc33b034521e631b86470d3d21de8028e7b078a400243acbff061a319a439c7a50c9521c604b8095128d044e08481130345006e00d900090df) (ReplayFast.packedGroup 6 0x265a649ccbf25d922fe39d877d01760efa12ec6a7117e09724acc96b12b60d644ac43438686324a04bc91b09d5024604b8a2b0122257a60ec6b70026208c3fe4895912a429203ec07700f908de0098589183a08da683c253215e20c2682c0c11ce1151e01c85469a07259449e896b0cf625625c7c087171d2f5e4ad879d12c925464a88bd7128933fe44d8f0e99e7136c4aa40159fd6005473842c7858e3efa670c439086a25922a3c1e90b7a3fac7b0853f0a8e4a8c0e14cd3961e2c54515867b15b5151e37786c10ad6151c7cb4cd18102068a65fc36d06c62bda65bca39012625ca65ad1fd259a287a659cad706be2bda55dc09f013a1e423fdc7fb014520c64188aba9957178423545658b5e1592652c0a9049e0d320f7c1ef040e398255dcabb12b92b1e57a8281158d32862d787bc993343f44154c5398a62b9c18b8b0694b329642e94b0592ba2b9c14c8b049927164433049158726245263dc0db055d302e6058fc08b032a9c551858115492b46568830915d9314e18a831918cd310e65181fc8c13182487840dd81ba068a61ec41d017644fa0fec92b03fa3d5a5f9ce3f17e530ee44b8302812f025c04a893c982f16e460b4c3595f230864ae843d1605307644b82b4982f02f41384c13a2fe14ea608c5511841303e16b8fda98173fe41628f62931344fc008898890b321647af4c0781b60ac21f7c3ef1fc91df63be841697f3391c63c48e386aa0d9c624417f82fe238a532cbf918d20dbc535456398ce158c63248f991f229946458361185d300e1ac8ad897f30d9c1b28a8097972f2c1df44c598d2318c2628c6097e30da44d54bef98660d7c64f4be988ee401a5cec2d71e6920be4178f6c91f329941b48357189d0fa61f48b9d11f1109e213843f13dd2f364dd843318d511866048c95191a118461942bd8d920af21cdc39b18f20dbc536439b86ca0e6a5e5d0c10aa52f0e762841a975f058c0ac81a295e74abc819415f82be05540d14a2585624f743fe40db81b62892560c5ab0ab9264e558908b04e5204e4c9881308f62b02345c6990d16192a2b0c56115e512c629f91850385037625880dc915f508c2ef80df81be036c45782ac974722541f24b0196023ca244ac58b1129163e2c5858f10f12e7676983ed204d0b0616082d71eb12cd659a85968b6f16dc70c87ba91731fbc45c4b5396a6164a5ccd0751d812e5626e8a808ac3159c2b08ca095e7158457948cb870a232a5c7cc87166512ae25591f88e271c4c8188475206d2e1ea078caf0d3d2aae1158aaa96a747e43a544d989b2135c5404b1d852e2c72017c02d005e3a6a5a0c13301052cce762891b24bd2c9e4038596963b0a544e24a6594ca2a541ac8a6e8acb47ac3b845618aca158457a4b01a08611ec81f4affa1820e4a555c1d90a75175e44b87908377175c0dd49c385de1f844e146c580722aaa1ebc7750d8a0f5a48ccf751ef60fb475446178c26185c3c248238d6e208a484c0f927f11f0600987c084470f6411147a383621e8a1f4c42107d10cf619e8908898f137426346278d5e189a3ded22f0f791bde27386f68fab00e493f476b80261daa395c0130e5516c62f3891887b716c41ed4231816a08c233ac0f70ce90cee128833a8273195c09c4393838a1f520c3c4fd030d000e1c980028dcb0dbc3724707805a1c1a0d4c1a91a792bbe3518b8e95c30d7c62946f786c233820fcc1f90ded25e65a98aad052625e2548cfa31f420fac75849c380261e143a1855c8b4b261c4e18a90868f0d1c6aa434f85aa0b5c78a429b87120a6a09bc137069d0c4e2d28c050626322256fcd1715be2bb2050c0a124552b7e4b08281157d20c6418827d05262e9a280c0070a012ae61498c589253177c4944aa195de2ae456b8aa115d52b2e5348aca95a7327c63984e119092b3e1ec876323392b2e9198c6887e308cc0de82fc853b0fc414e83a887d30fa447c4ac395860c5c18a8b1295872ba418c8c76958311dc81e4aa188464e6a120c6b70382170c12047d38b8617242a887d2950b076484548e399160dbc537470191c61c02466c8cd193d105635184148f234f4c3c8487590ea0c24a0c4a5b94b629d460e8c7724222a2253ac317061a300252dcd0d062e31ca1f7cfe907de3b023e2c6050f8921564e18a9d09c22a423f9cb1f0fe62bb21a7c3d910aa0d3a528c8e50345289606f81a294472c3c3ce8ae8942739d41058ffa941f005c09d90e8941b1adc32549fd94ea0c4c52d49cb95ea2b2c56b890f15ed27266598c3b196a243c60849c389c6139c69a49b195a62cac594890f15bd26ae0d38700934b0d9c380c6a90e01222e4458cda90ab08bc42a834c8cd319a469249a18bc212d24cac4d718f1258e26d89628107020c11e4993a082442440949878a1248144c3498b8686095a100ca691395037606e8200930f033426b84d91515258e35390b92755255635388bf075124ee26d84d5191524e65a7831716cd24de2f98fec926b1d0c34f4933878a3f82141c2830d3d1e862f887a118f924c60d78524921324249e18b5c8cf70d8433d452586ce1492497cebb055524ae0fe8e5303e23cea494c5dd01c9249674b889905aa006a490c5af0f1907f60f381fd03f6397a48fc319062a2d6a48cc3390559245e4728846906b02141f04833906620d248ac05303bd244e47e8b829223)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c593429794ca0a5c2e08960909749e418e838708aa06d412b826118f6315a3c7c20b03fe39522c0c81307d232a20b9c78f0182212a041c17321a6020a14bc58105790a56582829713b20a544dc4d05a1b23b143c34cc3939a32c414c8c5898af046415e4455a442115218fc21b063e49423ffd2af159e13d2081c1c51b0a14ac08187fe984702ec0f14a61813a027c010445588aa095422c8b350232308c832821c90a7214c10d44559b0611522f4c419082e02ec424445582321154530821b132a2f0486c90651bce17a43aa884b0f1e24ac034445588aa2f02530c1eb21b2298214bc297052631925cbd0d91d0e1cac5cb8268869705fc334834b1025315667683e8984743645e04a69832a06340b64a61960a115c832934e868b020495d42f185e20bcc1a28199034507b610281ed1ccd0f2674683c9208519a65308a690cd1298e4d481db0f1a013c20f435f95160d7c5314bef8fbe107a5dbc36f06ba31223efc0b70fbd2e76027841c96b337dc8368cb08583087487f82c095bb107405b86fc95a3036c401449d893a0c92556c3b30c292a6e30b82d71d2d2a0627a92af14a304648ce42c185823f120aec15d02a6068a2f2c5e51a9928ae81683eb1db1265662e8cc3053227424c9d1d120f6179c8fe434583460d1460349618cc640324acc2ad057924ae2a0853f2085235646a8f7a923f0aac40582ad01b610349ee48f5834e1492479c8f309ca138c58a48f39462138451548d59ad63dfa264c4e109c6132454d48b389c2138c540482f87da400a382cbb719160d54627469986aa3152345cbef06ce0d5462b434ba59a1c141a583490bca2d6226ac4d5132918e609a84b68b4b22cc64f40cd8b4a03322c0d27909e64b3415642c185823f522a3c68d0d2a1a6414140df81be0aba276c587080e294217cc6fd09da0fa210ec82f173a3e2416c8ef283af075c10e4237923e0be210ec0f90f46438a0adc15b109d07be294852b21fe051a0f4c23703de08740f485ad0b5e21ec2e2863883d308dc0f481ef0d6e004c2ca858110e507a69fb854706e607bc11b86b7177e151c2c0868b101608740f445818bfa01143fc41e983d216022a3c2370a8e08741c181ef0d6e004c2ca8873092a233c2fe86590ff222f42d687f70c73376c4184547870608dc31c8379036204cc10e81ef046e12542a386b7177e07a431a88f31bb6235434788fe91e707bc24b8d3491ab07bc11b89f68c7307bc11b83830d6e2efc65685fd0c72219476a88f48c2f3a3481283c7208508de2a381ef0aea2efc11b801303fa18f42e5849711aa23cc30b90ae91e718d41a38ce128792356479854703de15d45df82370d6e170c00981fd0b2a18d446a85cb092e334c27a892a91e7151c0f78575177e08dc35b85c30ade004c0fe85950c7a2b4446a825511e647dc69448f380264a6471c88f2925733844958d5112d63b4c0608e8491e718f424b8495033a1e2422488f31a6124ae516896116362c848aa8adc8c2f422c114881b01721d8a2a3c1ef0d6e004c30b892b043a16543d284971326151c21085c508a24c7c8e28831068e0054760840320ea341442f895917ad151e4c986171072151a4c9c1ef0026185c49585950d6e21cc10e8d0710720114467492b8c2e08740f78617092a4c7c69d8273238a264a25ec4490979185e0f786b7177e004c2b785cb0b86125c11b85950f4a235430b8de317e61a7c24a844909d60fbc1e94617846e07bc2e584970aea24ac12990af10620d1c6708fe4846f07bc2ba86b7155a18cc43741ef846e07bc10e8617046e08742ff81e917b23fb22c0c0390b012ab61c3827293fb00e4556430d861a0c5c1848c22929f49ac442485d90ba2d82425c84b1d350c36602830d1911212e4a78eda8fe727f4425431386261fca30bc61715a934ee01c8aa8959b289c049895a8c2f004c30b87b483df08dc10e81ef1599264e10e801504e6264c05c83ba83df07bc98f4d3588a247141394acd80722b32699c95f14bf33842218b0e93fb27f418d830f14bd34c62778812937b261c4de8d0e846f172c11b4d2d81f61ffa613cc2705a60aec7804c279e3a0ae47e44b378be21e7457b486d836a2e8241fc05503461a2405b8020818f20fc1848317184d031643680c5018e39022ebc039166d08de0fe8217046e34b456a85d717e6378c4b485c30b9222444b585f11fd934b600987b50c2615343c245d7846e085c0fe80131a5a00dc2e185c90b2a0954698809d01d6175c2ff8bd91f8637bc4164d31a2a201e403b8fd904020e0c0894d2d846e004c0ce8d292532170c2e4859504aa224415e882d1827225c3da4237842e07f40098d2d1a62065440d8d3315862b5487c87b50c261a1434a854d21fe08dc609889706f2161c0b483e89a672fcc01c89529a63085c4c94d2d842e361c6968037194209ca696c2171036264a566caa71566254c55a81ab0a4905de5738b07159a2c24514817715f934ae1c1824d140d34a604f809d101f1bfc871407f80fe203a692c435087225f2609c7d91825241e4838e54820b4e740824d1b81ae1ff253cc8d30b26281a438c87114f128ee1dc83bb0a524a92438c87114750f4e4f689e1135e267c4f183d313c934662e983bf001e02ec37e873a9a2f00e49bc4333890e0cca5dcc9cd18b20a045dc4d09802202fc06d4cbfa1b6) (ReplayFast.packedGroup 6 0x105c20e819b19a135be2f790f526b535b61ba84f3140e1d2c4694d6b8aea17e2473c97716be2ddc4738b7280cf00b40e140298052019a658cb590f0d173e31e85ce973b49445ce81e2994f32c44e68433194d343e004801100dd02fe02380be977b1a8c3578c788c2b121430a4a4f949e25241408a6c95b32f1414089dc906f20dc5de4a2995f22b64514895d0dee2c2236bc787083e06540c6819b0dae0a1a092c039024928860ca8ad286f70dfc1bd8bfe891b341424683e48f731ee4224432f939e26b44dc89dd065e2732092c12514412a3e029886a9227133c4a18a8e88f3343c23c44dd89ba1342244c48911390d0e3f083430d3d1f5e31e87d683e307c473145d98bb2244a2a9c553077d357656a83450da106662028198976f107c0ccc0851aba0662323c6470c6e107c43c8085176d35a64d48dda9183241c6b488c105a20adc7e64d69a87a302a4c2c9852121359e0e28d85174243bc3fa4d658c7a15f26b1c9131abf261c2ec8b729abb12cc1f24c07936e2efc24c4bf9862a0c2c5a14bb789662e8a247c547091d24ce5ac8d04918324cc73845d3a272174c10d48218dd62302296c8210a592e2600a8e9705a2185a138d13904e2305ca10419785662e240b88197180d2e260aa8819055913465c484d116e5158e2b08562914b04c483988a517452b4e0cd80e50fbd238e4718bf883cf3cfc72a81e71cc11e3e3c78e8a92b31adc674493b839a471247ec37312b11356569893b18da1354569482d976e20b22ecc8fd09c22e2a0adc0a7006e056a25bc5d9096d33ee87288c504d52a0e65685f8935731b467d89ab150533a667485d09aaf1124141461b8c362342611cc23083d28ae5159034939735546094181830227ea4d8c9cb15aa428c4d84bb584fa2ed2572ce9501823b9254ec39303c52a661b38a98826f005c09b823c95330d545724a878d461992283cc95099e31ca263c4c70a0e2a1c54e84cf1531200e0e28d850b9a171469d8802853b06b414e455d8d3e15742244d079a0e39fa6aac277028d353607587089a932a040ba4d3b83aa09da683c0c11d9532d63d28a0c994b076417f4c399a76216642c82cd05923e3a5a5cb0506c63f0c1c187e08ce33c6c7b782c31f8d15b68228e911f0a15b482b419d8ce20672483c9071eed2c168fb82ca898f131c5824aad8cb23292488c74b196923c6341891086b70d6c5a54843809e341a3dcc5b5155917962c285e48b1b004c3dc42658b1a09920e0c1c11085221e0df888691d314e4478409b8706026a0cec19d11d103f60de80fc84ef070413b418786fe061a3d0c3170f412446347891086c70b2c83d8fc286b70d8c1ad836d187111ce16d8ea6825f05c4097813508e52dd65a8933f16e913462688a4497872f0c60b426584ca4e72668cf8119a21bf26a1c31d174134f60e689b69a6b14ac30993d8981f1d7c1364709838a361438448599ede0b4480c434fa1e635a2165c34f048734d416582431dd90b2e16682cb1df50d3e42c834f1ed20b6477545478d0a151a1e0cc0f07820b341688f6c981f0f046078f629a773d947ee4d35859e0b241688f1c91b3236481a4c27984e507a044d24701110fae79783eb1d41036e06d82aa960b504c5824bcd979a31d24d0c1a10d3a1cea25dc52b09762682698c38505e6201a061c0c31d9911862308c849a531cec20c85b5077d344e4f68c790532344a687cd0f08f611d479844f189e20dd2526c2991499298e83f878714c517a620d89a90bd110ee6fb843a9a3b0e7c14b44799a1e414c23c8f329a1f3cdc82a847720b1341e13081da99af453c1ba47bb839e1dc22d0c5a10f750cfe19f928a93eb11ec78b492b92563dfc29e8f7c884710dc211843913e90376244848701b931ee135826f04a629a25fdc2f306721a7a5fbc7df08392ede1c182aa897b04f425e4a018452258219fc37507060cfa18fd24f04ad0a5e090829685ab2e5c9284297852e19244ff829785aa094414b8bb71bb62e5c500831f03d5280614b82d504a22edc6ed8b9714012ede1be829724f22fdc5db85f90c2e2fd42f88998867f068c19f869e97ef2edc0f5859708b22edc10d925124a60bdc28d8806976f47a416ac2d50c9227fc16a4a0197ea17fc38185f307930f2481b42d585aa28040f540cf819e0c92500c2d5052e28045db87030c82185c2fa899997ee26625dbca0124e20a5c54dca9b0035280642982d585aa280414b8bb71bb528068f3829705aa31145fd82532346114c8e28a011a09311611391e697f719a400d8bb789262d665fd80b9017a0eea593c72b229e2582500c49322710b5614b845910c61cc46fb811905aa3c8a14bc2970c9227fa213c427140210a468e4b059a1e13446a44a19823208720f8c1f103ce395a4ffc5210b2d24be0fa82ef1cb9099e933880b04ce24ba4b0c68104d11eee4ff8a19099628422c0c20b03fe396221dcb5919ae10fc21d89d686bf2edc1af4455988a243c6874297966a2f0414a8455052e094486c8453092e49e493d8255036a0c7410d81190926043c30d8cc925c20cdc2d8846f141e1eec95d85170b012136517809312d1212e2fa8b0887b3145440940efa0b61fac42680ee852f2f0414a83d9052e1ee42cb4297a4f249ec191831d070e0f6422a81b5039e212c12990d924e6114c08c84930c360a5c04f87ab02e2)) (q (ReplayFast.packedGroup 6 0x162e71487f90fc241647e982c51f09140e02b855b077e122c1de9253037a18ec403853b0bb6177c28285b91021130e0cd830111891296378848e85fb1a3c7eb8f2c8203040417e44019fda3fa423a8fe680931004024447994e629344a24419a4aa496c50e416782ce4a649214401880236140e28387051a07aa200cd85038a045c89183db823207a21c1c1191b0a071491f42a98a760a1e0ea8c1284cb1a7434386950b861662117c6bb2241056e0d8801306e235c4879809f0dfd04de09b8b2b099e2c3a09bc4c30a05037e09989930691025e09983830026125c24a80df01d603b408987df026e05a404b891108de22c209bc4970026037c07581330706044c07687df08a21a0489181190212045c0d8813702b608bc5df80530ec602041f48d16845f167c35b81e91abe1fd209bc4970026037c07581330706044c07687df0862114434091230232042408b81b106e2434c3848809177e07a4028822f026e1a3c9ee907b069908be3218ddb178104de1b8882d20c5037e24b8133070606c406f845908a21adc2d68137100a0c8c31b80bd10be09cc1b88170826f06c41c18133092a037c24b845908a21adc2d6822f108e02f405b840705524bbc0b7885f0c160e0c42f868d255a09342378133002604dc470422f81be125c22c816d092e037c22884590b5a06c41c18133092a08bc40d841f002609946b390e50d6e182415a42658d6e357a117d1390816211c402816d873e07a206fc495092e06c4154816d0832099406f84eb14f204ee5ac91f881bf0aa40b6847923f2037c35b897e81bf125c13281b1055205b423c84eb0cbe125420c8a0707b647e4117813307060a1c06f8bbf064203e45d087ef027624b2143c0130bbe1f8443984131009037e1c1849704ca06c4154816d08f213ac32f91f902660a1c24a8419140e08bc06f92f1055e104c43c840121c6295c687447984ca125c275816d092a04cc0d88383110a14ac89c8bbf092e0aa420c865f0eae037a132c1b1092e1254154816d083204cc1c1816f02e2155c51991cf04ca11e489c8885177e4b7223cc535036228cc24a801323f211e485285d50a52163c2c58ba1157635f223cc8010b3d09968e78479094a3b1413244a5a5ce32f434790a5082d11e61c1894e883304cc1c1846f083228cc23690db0cbe234c89e852b110a2d4a20cc46f0706243427584a506a2106c132888500aa14a49ce8d2884cb105c132841882db0aa424a8497036205b423785b308f2025a2d9c46f026605bc519853508da0eec32f88d316a644f223cc22f055205b423c819b092a11bc24b8133070606c4486835100fe16cc43c90e3074602fc47b8d7b1a3111e624a8383036232b444e416d892e0aa41178133070606c46c087dd108e2064402836b01ea11e40b8816d224a376c68c4479870604cc1b5843108f213ac32f8a070e9632b446d44798266155c6ed885d08f222bc2964d81855208bc24a8133070606c40cd8d8102de155c29a884f077600c440d8ddb0c82204c42e4d81892e13ac1a28a068553125424b813303620dc40b8809708de0aa448888b08553004c0d8837121e635c404f86ff056612540998171092e025c23783830fbe0a8c1548d8109d6197c43c847f06c536063478413255908be24a8497026606c400986430c6636041b88d7121e605c404b809f09d611bc37f92cd140e4274159822f082642a26c0c3830c66004c9fb8789104621a45584d7d83d225fa6bdc49720ca12541c192d102423c8c37593f705720b4c7e59385067211fa68cd3f716ca27dc3198d189abf27c488a4d198d6e217a67ace79058a39aa178c7e105e132a62c8932308920d0c1f84c7b8d0a0bcc416479ba3361e6a5d9c49308ad2e762ce8cad0b0617dc49ac28b08fd177600985dd094e24d256ec9d1195210f46604abba27247e45ce4a8f9a322b7496a4a4b84a231ea524c5c900261f443f387a50af5291e2be90fd03d1021e3a58087238a2eca522c253172d290e1cf8fcc8c63012c47742058a7e08146d983c70c61290629f8631267100a629f8205078e010c0144889810a211a40ec36f06ce289a3ead3f70072254c3ea80a704e6419c05292ef006e20744448d9704da16740ca818d0336201c54790e2903b00e49fb8273014e2074099859d24d632b42c48cfb11c209dc3954a3f9daa4362181cabb20ee0c0a51ec54f0ea128e60759222946f27842218cf4946b0e7c74381e89467004c00480111b0e1f92138c2710f0d24fe24588fe90a314740188850910732ac4414835850e202408781e88ccb42b441a816e8c1b041c3d142f185e2037a1fed09b239e477209dc06d009607146c281bd054600843ef813b108d04965258125148a124c0928a4507fa125c52443fd948228e4311893e824b14246bd893f024a28cc1408a38824b28e451f893f035a292c29987830e521de43c9877b0ece35f452383871496049463e8a48824b049451a8a4b0d4e1424332860d148228f426d86ab07fa28da332c3230d6e292c9fb869f093619342f68d5f0cc928fe49f93f7147228fc52483210c1e049414091af146528fe51c893f035a292c299875d8f061ca463e43fd947e0ba41fe845b0eba290a6bec93f053228e26afcd5f147d35ee5228a3d087a24fa6bbc2970b3d19ae354866a826f162400b8bb323e206fc3a981369ae7) (ReplayFast.packedGroup 6 0xe165e088310aea06bc32686dd084227745dc8367228504562eb88311782004c4dc8c63111e13141a98385174a41c415285cd009e17e43c28bb903aa10f410d8219022a0872262cc63137206b429184db17710e161c290c7178220c467e85d7002615c44dc8c63115a06b42cc858b06a62e9409987d908be108438e88370c32427434f84c50c9a25522ccc5711372318c0d688ad218e1a8c5e0883119fa317426b935b0ef21e4c63f8c610a460c1c1a98ba51236427417d8c068b1726e463190c70a1e31722b8d0c7286e06bc2828519862e48dc393877f26b62742282c281062e0d9c2878bba88ef16b421840918122049497f895283ef07dc2828efb08ee3e32282c47508f63bd226ec81d15ee0d9451842afa0d214ec0ea82ae820b16241288697020913462a7804f1ca1121e0d887e4888f00e44bc440f98c6111c63243ff9eee14fc81a43eb80620c8c0374179a4d616d420b83b3076e153c2ad841b02f202bc0fa83eb03d6256467486bb10620d1c67083070a5617e450c835304aa2f5c5638d8b166e2b921f5c1eb015e05b20bcc5b5082e153c2ad82190a9e156c0bc4387a38a156c8fc4383873e3caa1bbc40325d50d8e027821a863f058c4f642f9908201ba122c2b7148506860d0869d083d063e2e5858a82cf059c27384db14f9059e5ca8cda82c349ac656859d110e161c16a90d91845040e3dc828281fb0cf439840d5832a41cc69440a584320e4c52b404f82060354045804f073e059c6b08cef0b86172c2e480fd02c2055c052800f21e601dc8338efd05162064423883482070354045804f073e059c6b085c30b96172400985e108be21bc6c384870499029602780d501fa0584045839f02ce35842ba85710b86172c2e480130206117c29d886f014a0a2c2c38031255a350c73b41038116059c6b0889119de063a07ec5c90aea170c06a808b009e0e7c0b38d61112233bc2e58013014e063c22f40d581fa0e0c07e85c30b96172400980d50fc2035c22f886f105a0bec14640d58aea170c2e4804f01fa22442b885cb0026040c22f853b110e21bc145858701aa091417c848709264ab217cc23b063a3f0a122c16906ed035606a88d32129040e2ba85c30b9203f44488957002617242e585c30ae215d402780fd020617840b484f3140e0dd20b1cbd1050231e2081c5311122367c0818169257a23841ba41038a62040c2ce40fd8b8617240228163048a03f2081c257063e040c0c4c611114503f600985c90ae2058c29d858701fa0e7c2e588dd1ad6221c22f85c3008a0624124835b1e2e0b6c80641898312065415e82f10595058e00985c90b9615c402792bd05f2117c29d828b06c6058c65e837282c717242ba804f257a170c022889105f2172c009845f0ae214ec145858706c603f41cf886f07fe058c49f841706e623741c386d101420b3c16883ea870f32441798c7b100a09ac1c343ff8b920be42e5801308be0de21c3ca0f26d50d8e99081590fc60dda17cc5c30b92011402785cb0a6217843f082f9032a367c0ac873b1ad90be602785c3008a17243f085751122004c2e58571073e03f417c86bd11b90be695e87e111c20be45478375067f13a424c42f98fc21fe42f086110a0a228c50f8caf081e001c00b80b7264620fc5d7851909e903f601c8045073e170c2e480fd0ff21f8466440fd808a15d42e185cb0b92004c22f80fd007222444bb8b7716f217c4050812115c909163fc818f8fc20af2081cb8f16661d2c0e68aba81fb15c42e185cb0b92004c22f853b10de25dc5af858726de22fc2458800808b0e7c022404f809e005c00780070b3215d42b885c30b96172400983a101fa165422f87710206063c21880b717ee1cec1df923b0c220ad412283850d260aac2ff85ea848b0214444880503d1063e0278007074201142e580130b92170c2b88575009e003c07e8595002e001c3b8810308be1fe43f0828d1bcd040e64889cb03c503f62cc85750ae2172c2e4855f002603f42c58cad0a76063c08188070c0200e45bc8b770be2239a0c7c0390bb1040e1c38d1681fb0a2c2cc8cad020502ae09284d109ba02aa027c571031e0a2c027859905f2221c07e8103848a06841ff40fd814e172c2c586e91ac5013e0c785990aea170c2e585c900260a2c24c839f0362013c3f68a3311220a0c28283ff067d013e2cc8575036212642b885c30b92004c08c828d0ec603b42c78057039e013c08180fd1b1205441b143ff8fa2004c2b8853b0b0e172c2e48245086206540c6893f10010ed60ca818d02dd0cfe0508de71a6220b217cccad031f17240c785cb0026117c2ca85c30b3215d42b88499073e1edc15a82f9076a1d8c19f87ed1aae1bf219fc01308be20044d0873b090a1f840ca83ff15a50be624c801308620be41de87630fda34b217cc49905f20464146858f00ae073c08142f98fda1fe43f08de6831f16542cc8575093203ec2ce85cb0b86004c2b885990aea172424c839f0f6e0ad42d9818f02320dd42ff858f1609063e3db82f9031e068419f42f98a7617843fc87e10506204c451864d019a23e417c837510b226aa2d9c08b04aa454494c8d610bfe1ff415e45998b9617248ad431f9d8a0c7a2c7d09104ee26da2c5ce290b8617242c5863d1121162e82c8dbd0b1638a47c282c505a20b5c7e98ff52026035c87f8bfb055d))) (q (q (ReplayFast.packedGroup 6 0xa4c07786c5003e16bc083812f0ade33ec1138013045622f42248c710c9a08841448111185604b40d6921b0eee1c544718330851331e44f682931629058e5448c4722aa3452083c107025f2c4c4f5829318ed041e07786c5020e257c58a801f0b5e27dc2108595117a193457481ab092e114458790d9044e2b6c1ac88a71615041e00f86c5020e27b40778595117a19342d789f7084226ec0978949012e26bc1ac831502c606bc08841638f021c9c24b877f22de294a097c3691a9e044624b8a52820f1b140778595117a193434880130f4a1adc2d781f5038a0a4c0888a6d034a041c8a682b5213a02b40ec8c71092a300427d812b18de0dfc185928082231b1407786910526165445e864d00261e940fa8097020f011463c86b701de16bc4718107141a1fe42fe4107808a30ac077825900720c1c1908c01101641fc150849518de500c38c870f0e2e0cb411083d721b233b463583a71f9d03be20c8347009e041c08c80ee820f04bc4dd816318ee041c18f8347022214dc0d6935b0ef61e642518c01063a03ba088c04502c604bc63b81070cc617fc1c180e9149e345c009834701661aec1748595073e0f6408885e1060e0aa453a412f820e058c33185ff070603a4527831f1a2e0d1c05986d9062e4e2429b86bb05d20e7c088c04503620e0c1ec85e10a2a124c44d812f0b6609541444107a4b22782077c04502c617fc68b83471322086410f804b01de3f0c1658107038103be1a3821f0746058c2ff866301de1b6418b8fec81df0d4c1a3821f0432345c4c8831f0026058c0598c77137631b42ca80ef06e230ac329890f0fb6300463981d50d76272a077c04502c631b44dd85ff0cc60c7c52781a509ca03a4291838318e6044461680ee820f0124083811100fe095a0b1c38d02c60a043338163071a0a044f081630d6a106422f8a4f06ca069c1c68281068e345c009850d0aea1adc07483230c9612542f689ed022a278c45a880d124627944d789df0b5a42720b1c163092e31ca0b1c1151376110c20c89bb08be293c1a38d17002614342ba86b70646192c2f6866d02c5117e22f89bb092e14dc0b18097022a30ac2218ae118d9117e20c8d17068e0e34140845f0ccf125c4f3445f802614342ba86b7035e27b41b38323012e192c4d785ed0ca626d44f0438d97520d1c20c8115131a00e459c80190a1a15d435b86f10dd20c1c1c68389141a058c2f6866706122e4424b910b08a2177c22f4667808a15d435b85ad185a1a7c29b864d22de42dc33346f1931a108421789f90b5a2f1a374c98d0dd2125c29b46e9a766058a36ccbcf13d51af62018a3a8d473fcc0fd8f828d1f01140de88cb0d1e1a7a0edc81903b51a76334834906791a6e022811d0fe11a5e022811d021a1fc409987fa8d270114427469195722732111c1b1044507d65ea81f48d1f1e94192467b8b5a47e461e466b80722dd230cc39f1e2d184602285cb0f8d182603581228bd7089c59341bf8b5a06fc40044d389a6194439187930cd50d261138349032a1e6a2eec06b00da207a2edcddb0229112e22583828bb34dd422c45d799c2063a010c06b00da00822eac2730b77013c4bf45b3832a04d434d45a7837a1d0c2d78d35124116963a1847e8133030404c45998f3a289a214cc5d15fa0a4c4e842df852626ba16ec95d08522bea073c2df05ba039c3484141807205045544539a536215a138c0bd04e1062629c81888b1703d451c43dd816e0f722b8c69311e1076e0f0852b037a303c0ed434b86a60d2a179c2f3138514ce0de87d28a5f262486a43338666093228cc65711d114161ec8712899f0ba455b4267a4d2099a0f7c8a90b49072629781ee831314ac0c441bf8a9e29620d0c1bf1555052e21f84291975045608a8ad9039204564188bc113722e9c0d08cfd218e013c5dc8c69022a29ac26786bb029614cc2e88c6118b6108436c44cf98c60e1621e9364822b06848638c69177226e42678c610296318c08a81ad087a0e12267cbc118d22ee4418804f0342431c67e8ba713721944267850518b614cc63181ad0a320972299c6bb258514660d088ac8a0b133c3288429222e1d3c3c9888f150d0e1661b8bfe85d3013c2e841a183420a7624b8c6283432f042eb8bb918d220c42ba80130a1a1adc4dc81ad087a0684630865119e617b49a941a193722ee421e81ad18d214cc3bc874909b6142414e81a114d6024c33d83f518520f4445d429d89b6193432f8ba5228106864dc8bb9087a31a426d86a703420f4414e41a193722f042eb8bb9087a06b463485330ef61d9c2848595002620c428686b7227a4aac22d838513f2232c34f845117fe068424282e9106d0e162ba86b70d3a17749a941c9870a50dc0e489d1092e2ee41b390c7062e124c9a588368393125c24985bb218d052e24b8ba71782052c27481c918b6169c27f90c70d46175c5dc849318ba20dc28284e10c062e949d38c288297431c4dc8bb914ca29ac273809318ba03a40a586e30f5e2bba282c4e906e21fa21c2c1af070a431c282851913b91416140850517890e160d785d710622f04009850d070a0a04191849b178a17b41b38bbb09ae148a1c2c9dd06ce0e145e088310aea004c2eb850d0d6e14245dc85710ba2117c2d6843104b60c1c184849b133a177c885457186ce1adc21085c504b61fbc262c3091339) (ReplayFast.packedGroup 6 0x1c408385950f0a005c07a8929037632d405e8261280e03fc28c914f139204f422886eb0a4e0b449c2413d808a03d435d888280e303bc00f8111009e3bc402d803916be2d1c038822f185a124c2108b6b16de0e9c8ab87690e6e0f2a038c039003e2d7c4bb80ef00d6004c055860d0222013c778806d16e6110c038823b036901c601c801f16be03bc088804f1de20e8c86c8b9708a23b9c03886ea8157011400f80ef0222013c10c81d11de201b40098039027a06340cd80bd04c21a041a287fb04be11442188ee70dba32e40a68223015601c47fa425f808a03bc009801f027a0444027822f033601b40c687fb043207443408261074600e41118b5116f204945b6836909ca0de411cc5152011088e3c28cd704ad04f6022801f01de0444027821903a23bc403685af0026439409e86bb04461e1411382510ff22c12111c0450b1208e4423413d808a03bc009801f0222439411d806d009e3bc40358223022e211c2ee813d06820cec1af825e84770114036806b1dce114424a810d023a13b46584223808a1624110801f00da01ac0778013007201c41138223084210c448b841a8447058c1018311030b30ac5368c73030a31e2101cbfd14ba30640c28c1e82c727ac0b18d0c837701140d88844836b2d44979807116e62de43ce890b06a6088c092412f892e1142088c111022e04bc00f80ef1986114c10f82172246073474387d7118249e483d4199802e2802097c11101de19ac86c82290026007c8e281cf0ec624ec0e885b9224604bc22c843b1576125452d8fe4825f01148e281cf00264364114876303a208ac05e893b0b7206d424987eb16b22aec4c88787008a044c1be851b03320a4411d41118cd603bc009812f036a06ec22990d90452089c471837d0cc617fc08881230dfe0e7c01e824f201904460dd811108a506ee09780ef09262d64661849701de47e468986630bfe06ec1018c6f179a4e046354203853234443118d00837727a44dd89eb025a48a2097c4591a26007c0778cc3087604bc1018c7518da135463990bb03761dec69e87991802128c24a8c768407007c07782991a160d9c6bc8d110f3a30c41848c1a825f007c07789bb13ce0d9c6bc89eb0f3a30c409741bb81de31bc5ac896723f231aa097c309133d04b6222842d13bd044600f806d00d619ac077801321b216e4114822b0f621bfc08e8045017a16e400981a31b222394499873b09261162083c7bb0f79026e0508dc90a59007e00f81070c3a04b4192820301de041c30e809b025e04440dd91c521fa37b2101c04501de1b14083861d013604bc08881bb21b208a409691c514c6310405e87a90966211a0ddc43108a2448487e81bb106504b6088812f013603bc083861d002604b42188451224239342bd90fd150a066c61d81bb824207c2096c0ef0d8a4364113810702221a4404d8a53025a0c1c56481bb1376110c10141bb8ace1e82096c11101de1b1486c82270136294c083812f0c3a06ec210812d0406238c3ce8c7884070b7c32988e30f3a26ec3ed8ac483773264890412f825e04b4362809b0376041a096c12d020d06ee0dd8a53137606b463c8ac51ade159c34841bb94a61a0c077829313da24744a4848105be1334562412f81de1b1404d81070c3a2b0c4af8b1515d21a0c2a5848115b60d645118a5f15f1026e083861d01de026c61690fd2389026e1cf81070c3a026c10181110d2204bc0dd81f520fe0c9400a412f81de026c08885af020e187468782f9006604bc11781f521d614ac24990db0bee0a22097c0ef0b5e0be40198d0f020e187404d820302222a5c09085fd092632fc562409b81360c9c08886c5020e18740098595112e04bc687831f152e43f4484431f81de16bc00986c50b2a1aec0fa81d90242272a097c12f0222041c30e878f037743f40f3412f808a03bc00985af0d8a165435d889702221a4404d8327020e18741d191230742002444887fd11da3a1c87e93628137044407786c50d7616bc00982df044e4534135812f032a06340cd86e1013606ea144c3d9158906ee07785af0d8a0b7c113826b038a1aec083861d0072080c1448cfb1822150c43f8691064a159c7ff86a31ece3ebc2a081ba85bf0b7c615428981de041c30e82030d8a16bc113826b038a1a445de856705120a4c83c8c008513159c83c899e8137076404d86590f09026e0ec839105f6026a097c26b0cbe234c84e82fb118d04b630e8ac28223257c57481ab020e149458a410781de041c097801f0ade044435b85af221609dc5df411185120444574895f020e04bc00f8af90ade03bc2d786c5002633ec110822b044e22f456d844906b22c348a3871b0efe125c90c8b0e8223041c097801f0ade03bc2d786c5002604440968cfb0456089c45e8449092a0f4a096c107025e1924088801f025e041c07780130b5e183c41189af0ade1adc3f7844913ca04b44dd828906b247ac19690d70d5226144f189e513c2132c22e881682230a24083812f003e15bc35b80ef0b5e157c009829318b20184088860f0fde47ac4118449185631c418f832d18d6435c3248331130a31ba198d1070e661db43b28c6c865b0114009856f0d6e16bc3f784490c1e4364682864919510c7e07780130d6e16bc3f7844918b210842178c6b073a163c4994111852631640778111084210bc2558c6a8223)) (q (ReplayFast.packedGroup 6 0xa9440146a3a352165a34fc52b0e8e07a42cb468986a2430454e41d580ea075414088aa8a1b004c34082290a19055e0188157069119ae009806d00d606ea2bacc6d19ee0a644f0450d8dfe068a221c055077507566458c81190630bc38c8c0480eb01d40ea832315bd07564c781d5157e0a4c5d641d583aa00e459d41d583aa2e4c5dd8075131e00645d681ab0d122f7c35b8575092e14345068be317ba17b424a844317b62c445e985ad05be19346798bc883ab2eb40ea866b17bd075603a8223177e0754885860f003215d450685df0f091a4667e82e880eb263c03a8bd3177610bc5f0869117ba1ab40d685130f061ca45d68c7d17c51a465f1898f17c2124c5ed86231759199e02a90d680eb01d45ee8bbb17c22eb4333898f1afe2eb203ac68917be11345d686bb00ea199c34840758b5a01d2348c98f03562f8418b94310e4a1e64314939317c51a265d6866b8532263a333c36717c50eb61d680430d9d196628e836a8c8f232c4164247848e1dd21c0c8c307020e0c1618a4287030b141c04645824a069c0d289728c5f04546ee8ddf0786379a315c179249220022d2d2d1249214a40bc8d9f082210b2022c0450b49040e0228102849701141254627808a222203fc04500fd1836022887c8bc701145ce45e1808a29222eec0451269173e02288508b7301146b945b3808a173a2a9c0450aa50bc602282f08b23011436b456d808a191a244c04509110d0e022834281b7011406d4569808a2fea2b1c04511491576022855c8ac3011466840dd808a03720aec04502b913b602284ec8aab0114568454b808a247a199c045066514de0228c1c8a5f011468d452d808a34b2291c04519551466022889489e3011443044cd808a2452265c04517950936022824c898f01145d144b3808a2eba0afc04502bd128e0228b868937011445c4241808a0902179c04505e511fe02288ce85070114141445f808a23fa1b5c04506d511560228884888b01144484441808a237a089c045022510b6022884687f701141fd4419808a216a029c04500a50f5e022886e879701143444055808a01521d3c04508810e6e022847e87230114405438d808a201a069c04501a50dfe022880486fb01143154365808a1ff21afc0450bc10d7602287f886b301143fb4351808a1fd21a4c0450fe10d1e0228d908683011439f4331808a1f9a196c0450fc10cae022874c863f01143224311808a1f4216fc0450d3d068e02281a2856b011444f429193321c0c5fa84e128290a264ad8ae7085e2baa131c04504c618ba133ca970bed099615b82cf1e05097e16883828493011451280171a1108f6022807f047908ae5538beb155d088e1118d932215088e190860f04920c84307822b0936088a115c223008a442c5df822b0c86097c190860f0026099487f878b0e86206c29787890b2209b2132c0450a62090212fc0450426343c15887fd11ae18fa124ca0d044508ae88582a5177e004c11585550b0614ea115c32122160a9411582350fde1adc2cf42358bfa2192115c045177e004c2a882650ea61e22111cab1186225fa101c2931305058e9598568827b125c27541118ac6158457340ff808a1e22077c68d046901c61ce90fc803f00e400f813d16ee00e400f897716a206ac038830716f248dc392879902222d1c2f88626803f03bc00f858d0b2e0a2407f401f81fe007c108807081ff058c111816318f203fc00f80ef040614a4298822b0b1a1dac0e681951802243c61583710491080e2cb816318f203fc00f80ef0406300413385cd0476097a133c16318f203fc07786dd0902097e4878c2a844704f463b4107800e005c0834203839a42bc1138469032a06642d791eb19ca09445674163822201c407780ff02c616bc10190af0026066484580b90ec6292a101c04501de058c2d780ff003e004c0e8820f0362080c11d878504ce17842c5810701da027c1cf803c8407011409e80ef003e080c0e8830702c616bc07f86830d761204111879d0842165421880bd1576106c839885a8447343422a8c188407007c077816306a6238c8bc823a8333001c0cc418586e20d2207fc0ff02c7347403840ff81de097c35d8163044e43642288111003e01c40b180ef044e097c34185af229a06541a8909b215e083c86c917904460a2435d8039238633b45cb8431140e13c426390590ada17c407f4163844601c4088801f04be0a241cd80ef06ea058c11090af041e095c2e691250e6227220b1c25f00e20dd41cd86bb060e044411189c9052210840b1818504061e7422a429187360a24148839f0e610a4609080708513013c00f425f808a007c07785af00e20444111889104760dd44058c56847716542d78013044e4534857819503a214ec15a85e311c1088e00f80ef064606d602280130a1a15d435b85af0c961fe43c281d1043103fe07f8a8a829b011443c40ff827a053407f839b18f2312468a81a728621c943888d1301de089c00f8013215e43940e281cd03a2065460f82e7053e23820a6c30700e104f60388323003d03fe00f80ff1a2a0c8c03840ff98f2069c1ae81290d5e0c5c1c787250e421c4438a80ff183e044600f831d00e103fe07782a1245a0cac0e28221215e344a038c01f022201c4055c04f043d01c600f806d00d603bc00980ab0f561834088804f0432074477883a30b5e) (q (ReplayFast.packedGroup 6 0x124c28d80d501ea14540288059092e004c04f809d032e1bfc3c381d502be219c33581ea82bf027c0af815506e2152c56941d5818602cc009819f013a027c2268059052e203a0cbd0a50a52065a0cfc0b3018611342cf4197a14a224c28c40c383aa02cc22980c30b5e065c06a851b0a2a014402c8493092e06c4136819f01f22064159833b19ca05d20cfc453073e16bc33280f5088a0f641898325033e2e64129844683ab02cc22980c30b5e06c4249851b01aa03d402c8497088a0924059845301860e7c0cb90e508d2014433a851501aa01640d88665092e004c18681d5021e048415981bb19ca00f20eac4530b96007c5cc888d043d030e059851501aa01640d884930a3603d424b80c302de04cc0ee8307024217fc1388d4304920752138c059016606c424b85ff0926146c06a80f515be09261cf83d883bb016405985150186119c0d8816f032e0354249851b01ea125c87783a303b9067e2ff866319c62c2c67c83191fe1030e0cb80b301aa01640d884930a3603d424b91250186064c0cf81dd8cd617fc1ec8ade833f449406180b308a6055409980d500b206c4249851b01ea014424b85ff07b21c142e5801b0229030e0cb80b30a2a035402c81b108a6146c0b8842d06fe20640d181e9018603dc344852906e216720cbc0b30a2a01640d881950336219c0b7819704aa18320cbc0590166145443381b1032a05bc0cd855708a6146c24b85af032e173c6c390e30bfe0dcc66485691059065e02c80b30a2a06c40ca816f0263095443340f586fa148c20684530b5e03d206ac0b300b2145455e876f0262145428d849301a904c6059851500b22af412a876e81ab361c1b98905239e44cc983824c816701640d880d5021a02cc274876f157a00c412a86928167016405980d5024204c40d8810d00621a4c59a815784aa0b2a098c01f036203540868561036203541d184970bfe02cc02c92790b3e35c40988d0f05623322098c1b100b202cc06a83a30b3e35c4249927908d604342208517092e17fc0ab812100a219ac0368131032e3bc434082ad0b15065e124862e82af02cc24b89fe81ab02cc24b89ff01a904c66828d3e81ab0164249849703620354274813523fe155c34184b908de17fc66440d580a203541cf8497022a014468280b3052a331402c81b11a8621d4080801f092649e46bb846b132e109c7fc4101892e17fa06ac39f1bb502ce02880b301aa08bc1cf85da81eb19cc9b6846c81ab02cc859805100b2124c24b81b1073e013c1338e4d152e11ac07a810101aa1672080cadf04ea141207aca971c9a42cc08a814101ab035487e872b013e1f3a059c059092e06c4059804f216646a40ab8e4d152e03562f0859d1ae21982059c121074604348d484bf0d7642cc0288493045e1b742e88c2d016610ac28081dd017e07d415984b311f61bac37c801f07122a82059c6bb0ba208bc24b80b28187359c0f440518926125c0d8805109d2145428b80c301aa11542da84cf073e35dc24980510a2a03d40cd80590b4a438a07ac1b1092603541cf80510a2e13a402a84cb0a2a44e40618bc300b20acc1bf842d02b635f206ac05109d206c40c9856100b2064c0d880510a2e124c274813309960134091800507421454061819504fe35da061c44307720d6409990c080a3124c0d880510186065420584428187124c02886bd0a36016424b81b10186155c0d1816f06d611540b8845f01ea1134204911b033e093440982710e05030e028851b092604cc09a80c3077243041ac40c380b2064c0d880510a36124c099813509960134091844d000a0e846bb405181860e7c02840c3892606c4061810d009a4924968852901aa068c208817880a346a402c8493092e06c4087805102de2af4220819506fa15d42ff881280a306c428f86872352124c89c8059092e040402a8051026a0df4098873b178641cc93688130e0504c60808051092606c402a813506fa04cc29a8011021e0c1c28f86852272016424b83b90a56446c0cb8909102612743b581d48203124c1dd83bf0a52035424b8493077e446c29583bb021e06c428f8683235201640d180bd08224be42358813052215d2061c1b10a3e1a0c02c84930246206c87780f72646119c79c85290a5634a424484b92149016624984970362004c0848117023203b489185ff0552054c0a781330262054409a87ab00b244e40f481010a3e1104342866311c61e4406183d2820344e4099851b08a610241db852f020249e430d405982320aa40a880ed00261eac09a8133029e054c0ca9123022e042424b81b100b2007c220851b0d462bfc16646a38362042415481350ac10b362ff8b990d3e4a0c30b82cd00350aa607680eb092606c400981130fbe110c154469f8bfe33145d2900c8553125c08b91230552145408c80eb01da044c28b8681022a376c4ff8691148d0aa60d88493055214a422a8113092e1a7c94186a28d3f06c424982a90a52115407580ed02261a0424b9123022e46a429085da888315841f442a981d603b40898681092e448c15491a90bfe0a4400f42a9802603ac07681130d3e1a043ef91230232045c0d8845303d228d402986a308820aa489f46a381da03ac34084970bfe448c08c81171712045234fc117023203ac0769123022606c4295869f00261a043ef81090d46114c0f4835107e2) (ReplayFast.packedGroup 6 0x4e2422342738302007a138c603007201440a081250c8a159c74c42038072080c5ae4237807226041498b5a80b349ac11b8059156209cc01c81410af608bc692801e846f2ac49fb827113ed08ae40d912303d1016619a801f00b22ac4139822f007208dc9a78aaf156a324c26d822a80b332b49358ab104e64fdc01c85c9110e1f04145872b19f606540c680b900b21fbc13b8237088a302a19ad26b27ee0cd4138857a866b4fdc139884124d62ac44fb8a83022e379c10e80a106e64aa419a90ae872b06545db437d891a298a1bbc60f141a004c36e800d117a177c69a42778aa209da13dc01d04f625921b5c0d70ee10d6626d8b2286832c241b38ae686670a8c5304047808e107a18fc2df0892131a18cc2a114850c4e2968498860740dc81283c51d190bc604f803c85d7101c05f425f859e097a133c63d04cd0ba6526894085b32b1c1498bb48033096400c875e80b30164266400180021b9a16bc119022e087a166c1b102de119c0ca866b21dd0ac62d782e8855303b40dd4237846e088c5fc8aa706122a8a148c05303c109f64be8293155d09c614580fe84cb27d4806424995ba28dc21a8d2683bb16bc69a878d03d107561d081e8836f1a0c9734197832e336c53e84e51981065e26c84df198d05f60cb817d025e1adc00991250c7a44844fb861f0b56177c0db910b14ad06de2d381e91336045c08a852704ca1baa0cbc641025d05f62e585c5025e0e9c1cd8641046904be0cb812f02fa172c892819f0d6e1e3c3ea4197825e05f40cf91250b96171429a832310ca065a0cfc07725dd065e35b821f093607a20bec17d025e4fdc4fb417d8b8603fc145812f8d6e004c2ca82550f4a04bc32582411f8504be097864902f904be09785950d6e004c2e58873036e165435b80130b9621cc0cb80bb07d6067a0cbc5950d6e004c2e5819710e506de0be85c50d6e102c892811f05e20464664419f84a643648928255153604520cbc17d0b8a15b41bf417da24a1adc4fb8397224216ac0be81150242376c99183bd280e13c4926417d872e49cc4fb801f04aa44942e0849708ee40dc16b8f7682bf013c2bb40a38c7a15dc02781b680f30144051407780ee01e421641038b92170c31e844480030e7c00040998072009404c400180022cd4363847f000102162748135036605ba032c47f16690006042839f0d8e387408180011aea01946c7815f0a2a13e401c8b830bea2e2a0afce1107da0f543a0873d0d861cbc009815f1c1611d41ca415f8d8e05f46fe84ff09fa057c3ac83ab05d60ebc70b80430a8637142e585790426356a0afc17d1bfa065c0af86c702fa37f429d85830c22045c70b83c71ab5057e27f84fd0a860ec4021815e832f057c29886c7078e166c70b4103873e040c700417d995a48f2032c39f0206380470e8001010a0e7c6ba817d032e1d140328dcf05b24af46f941978dea42646d7417d8d8e385c2e5859b27921614290831f1ef1040e6d38085873e02140cb40d993fe165c047c6330c860e32042c085047e000470e829701b21b1c2e58d75003e13fc70b8e110a7a0fb4700808f0242356c06083c71bfa100c4f7408f9c2e16f408180c1011e356c6d781ff1b461bb437786bf0d821d642b58dfd0a860dda081c4ff09f2275c61689ce81b3036436340f5809e178206cc2970b2a021427d84f901b2145469740d98b9617342e28515097e004c183867d02fa13f427c845101b235044d28c8c81b30a0c08184a90892129c2ad80f4810b000470e86c71aea03640cb82970b96004c70b819f04a236bc6e7802d0a221bb439680651c020b6c1628d8f010a37620cfc9011c39065e70e8de505a236ba0afc1171ab5036670e80011c221b1c23a8e0b08f6363c06c8d75003e0fb4700815f248d019e2a081fb00cd057e2e285cd066502162e685c50b0e035c29c82f30c8e100c612407d88a20fa2000c15f04aa01f4042800109fa449414b83c108b2114c86c84931415057e2cf807d82be021427c8039032e114486c8b3d010a057c0cb845121b244942e685cb0b8a13f427c82550b2a067c966807d14122f941408c8c80fb004c14181030892156c03e811503aa027c2528465095e2fba0eac9c1228a006a0cfc4fb09f228445f682811929065e0af8e1d09fe13ec27e844d032e347c24886d2832f00e40cb825502be1134939801f0b9a172c2e28013010a022c27f817d0cee13f4966819f09262a3462592151a45067e04e84e9026a1dbc25b88250976437406c87090c29065e0af844d1c3a13fc27e8b7d09222e045bd85ef16fd057e89286c6803b0074578827d176102161298ed4810311c42018081010a196422841558102189a07ec37901f903d6907859081ab194c5d540c3877e10441a040b3a4ae0aaa02cc86b0b6d01461cf80b30362124c28d80d501ea016424b80510bfe0f62028c19f0166124c06a80c3089a01443b9870280a3067c02c80b30362124c28d80d501ea030c226815f00a2065c436809f0a2a1a6c477869702aa012c18190f90d2a372a0cbc497063a17fc1ec80f080a302cc0d880d50a2a01640b78f8100b202cc0d88515033e05bc0ca815f01f2030c22680510f0e107c14b886d0cd624b20afc0b3018611340d884930a36035407a851500b2125c0af816f0ac617fc1ec830d0aea35dc5cc415f833e02cc061844d0362))))) (q (q (q (ReplayFast.packedGroup 6 0xb4411392df0791028e04780ff0c7e43fc11386250e5500de01980370152023c011803b2122077c14a81eb16b204446ed88c1194a028a0efc0232216008c848803b006607a489c80370152023c0ef8ded1bb625746298bf283bf00ec019808f148d02a6047802301fe00cc01d8037001603e405481df212243e418091390ab2184c3c281118afa0a545cf8ded002a3a5c45b82b7062e04444ad80c11cd9077e05480ed011e008c07f80330076077c2be829503d603c45cf8ded0be607f496f8201042f0dd480641fd854a089c5cb85f91711077e01180ff006600ec01b800903d20bec0ef85c50b9a097484e834304ad077e01d803303d2023c011800b000a072487f81df0a62179c2d785cd119502a6011860f221607f435b80a925be14bc2e38a0c81531adc011860f0f9a090405441fd8046023c07f829503d63114885803300764b7c24a90ff16b218fc5c440a988fe2832047c0a90066085c10f8551009e023c2bb40a981fe00dc00280070012002c0118033042e087c2a8804f0aee091c12b80ed0ae60dd40e6800b0012001415781fd0151091e0e682510b124a1443482af069a07f60c982e28047008c24b81fd0066046410b828f043d008e08c803303fa087c011828f042d008e0fe8033043e013c00282170aa2078c07f803700460ebc4404023806607f410f804f000a085c2a881e30046419486c8263052e2c12011c009055607f4019821f009e001410b855103c609640f28039007600dc0118007076e088486c8b9708ae091c5f9931b1d0a030415b8ebe848f115c1dc8ed3048e15043eb9036848f070c37692bb0df6091c81343b9920e3d644d682a113390ede01981fd043e013c00282170aa2078c01d83b721b2115c7dc43b783fa00cc10f804f24410ec66218dec852f03b41ba41fd8232001401d803303fa07a40f0852b20f6156483f8ca312420a5c56a8a0d058b08d41cd4297806637b401d8037002a25745f9847f058907f601d80ff052e00cc002829503fa07844f883b083fb0a540f5803b01fe0a5c01991c503fa2e5c1358927002a376c94a8ad483fb07ac8e28033007603fc14b81fd052a03b4113825104022c141db8b5913e62ecc39843b79aca006a1d7c0ff006600ec14b8251043e0ebc5c243b1994641fc5c443af875e18b435c80ff006e095c0028033043e085c2a881e321b2002c004826d105a06540c688e106ea05a48f043af800a00cc10f82170aa2078c86c80ff006e095c01d84570c5a0ebc62a801e875f0024923816909de12541ba86431a550a3e2a8815e81ff04640198059043e085c2a8804f27ee0a3c05180ff00b200cc10f804f042e25fc0e6803900762e345a4893681ff285c07f431180b2089c08a41bf8b9618cc02784950a020e8c2b786b7002606fc319856f06221124414813d063f0fa400f41bf8b5a0c7c0df43ab8446302a016cf77005a3b4a1b7c60b0ade2b020bcc0bb082205e41df402f805e3aa40158eee825b329c0968ceb085e27a21b5c4210876200421843698b5e16b49b642c7858e3fb21acc35900722d9c5b4897500a22d8c5cd89390a1e2d821acc0391ce62da4092836f06f2029c43883398bfe3b3219ac25b003d0cc62a284b0808f0134023431b8a9e057a126c1030fad06a64ee894713ae26e44ed85f1035102560498095024908e64ed8cdd0532319a03ec6850d1a1a548fe8364806b048402c8d0f0b1a066405791c506360be4420826b006a00cc01882510472125c6f4801f0ffe01f211cc05904d60944525826f044e16348e280130472304c00f824d08a23572126c6bb088a0b2a11cc57d052a07d4198849301e2080437c86190a3608e41268be886630a542be845704021be218dc0590b5e16342cb430f824a05140f942c5861e30340608ebd058a3a92187ccf51ca50b962a885af0af10a1e200822311a909f6294815e84ef088437b427381fe0cc40af427193b627744eb89b9123a251a09bc137161a0d64592425d85be0ce41b242459a8e2cac2708b1a846f3384610422385a209120afc15f0af508260278b19161210bc4b54207902a105a101c853043d07fe019836a82c707fc29f816283e70e7c78741cb8332321a0a0c0130a520a1a048c9fb003d016622380910072050402c849704f901660a086b5035e016404884210072144c3bc87490396254c55a84d703e603041fb801e83e7135c35a81af0842144c3bc87930d6a00e42bf8aa5012e04941b482728397050435a81af00b2108428987830e52024401c82030526135c0e5822312dd072e187933b05ca049404b89708283024402c842100722d745538973040e2d5c35381ad09ae0ea43bd87350e22050403082371686097410481f303962d5212ec421079d08de01c8973035a4fdc55886b70fde193426b85f504b9081e01c897300b22ac4048817d003e0e7c01c8d5900a20492048c059084200e4223809116b62d7455385ef040e2d5c028801f014e0e7c0a0812509c632dc2b3912f0b663b62103c03901222d74223803916b625cc0d6935b0ef61cd45538059084208dc1048207079e050211bc03912e606b45538d6f0ace0502048c447007208dc5598ab50072254c0d5809104e209f2048c0590072014400f80a701220e7c6a9812484e31d749ad4237846e0c6c1498203007209dc13e827112f509de11b831b0406) (ReplayFast.packedGroup 6 0x7d201fc1b101da03ac01f807d0092046406f809900a2018c0698595010601cc128850d0aca04d47c091d106fa0dac2289062810702640d880ed01d600fc03e80490232020c0ca86810e8e07241fd40d3807e03ac07680d30d0207aa069d22100920264041cd4d04ae00fc0d8815100a6076a039c2510105012601f80ed036201240a8834900e60e841ed4073836203b4024835301d6014403980d28093042401f80eb01da01244b081ea8093042404c82570092046489281e88213037c04c80eb01da01440d881090a1a08a40a78135194247141f083a108ae0c7a084c09904a2037c04c81b10107094c2c4808281bf01f404c80eb01da06c40a980df0b121434084823c81bf02640b480eb093d01f608c80970266026401f80ed0362004c2ff83a10692291c6f68bd900fa08b43b180550c2e0c4203ec09906e203ac12b80df0e1201f205fd1d50f69026602c803f807e0b5a044c28100e901f607590f900fa1ed2031d13901f603ac076801300ae3a1c3ef82a8807f03ac05f803f0e120a3201fc099002602240d880eb007e0cac07687df0cce013c34080630742050a044c099011206c40cd80bf00fe095a0a1c7d713321c0c08a85f50605026601f8112811302fc01f80ed009e03ac02881b100260d4c0b2825100e602240d1407380261a043ef906513321c0c5f385f50d4e4eda031c04f00a2116201fc15700a2013c0ca81930cd6053c0a8813502860794076815300261eac01f80630b42116406240639d9639fc0128d0700c61b2c36a809900e63e048084157826a04cc0a88153009e0144345870502ae13040f784d70d31055e08c87d71871019e01c80668297013c33d40ef8d0603ba07bc0f70c11051e21c814a81e3066c0784141863a050209ec1bd055d04be4978dec821b14cc86a4103a5a2174a06ec0dd056904060de81d681e3062c24440bf809e092a00cc01900b102be15d82d31dd102a61c18a4305720e0200cc0130242006405480af092e11642ca80be815f02bc05483a31a1e004c08b8121003203c42e685c50b2a0b2c1c0825d0d1a191a078c4590a2a33fc07840af95aa2b0c0548d0f0026045c090801902ae02bc28a84590bb217342ca8897028e097416540af8746140408b8019015e090c12f82511232436495d40af815e02a41d18501021a045c0908019125a07ac12f85cd1232004c2c382eb2576225c5db842c81530e8c05440bf825e06fc65a40a98152045c00c80af017e07ac14a80350f96097c29340bf815e02a4280811d022e048400c81010596007c2ca825104aa02fc0fd88dd257643640038115033a149a05fc01f046e125c8b980bf21fa20ac56a40bf8d76007c8908cf1185a045425180be8203045c0908019014102fe0098cb501d24e143108a2a81530e8c08b812103e600647b082db1fd900660808087003200d40f540878a02343c09080130206019400c813d0c7612540549121251a021c31580bf25a210b41b792af096904f609e85e28033012c090819100324afc16285fe832306f429581e1027f14c42ef81468153099c59a81210152071446b813f0b2a17fc35b8201032208d209fc59d0bba49b2054cb350242099c0fa813f01522a0a09fc1f5015204f69228595021a004c24c80af091d02a600e810d023a045c68783a3092a05f409e846d027e17b4054847f088104fe0098cb5102616544fe40878a02001c95d401d986a08dc699400782da161c00383e50026007407a85c90b961a3432b8caf095e11243c5915b147900762c3800707ca16b40098219010e100c20385cd089a1574216908b0f4a04d409f801c810f161c2ce83a30026304c08b811d043216b4538803103ea075404384ab13ee0d3c26e8ad51fb107562d689f7182e16b400385870b3a0f941d180131826045c08e821914e207d40188c2d04ae075409f8d71085a2b54208882083ab0d4c0fa81170026304c00e8abd097e26c200ec1f51a06077c00e4007800e05540ea420180260e6c65a41df80b616742848013182607d40ef8cd31a0608043568181046e1fcc2cc42478ab60e4c2e6841c83fb0d743ad40e9973e07f459480e900a228ba074c96900722acc5978b13060a16bc074914d04da09dc57141fd80b2077e0ef8a2f048e2b8c0948b2f06c21a9c0fe8968848f0c145978227165a03a487241fd93f62c4a0efc059173e077c597883d12d22bd458982d90b5e07f412d81b115aa47ac07c87a3048e2b8c0c283331ae1091e58984db0d5507f657a8367165d077e4b4843d162506e6353896c81d32c7c0dc8a2f016a007c426839f09ca17fc2fa80e92082112c76d41b9960e25a405e8b17085e2c7c02c8af5165e0e7c00f84e100a22ca422886ab1aa22b8c88884ea826f13244898a9482234b34469816b07f903fe472842c8033006442440cd937a0332054c95f161e2c5409b8b0d035a19444aa40a39f4606e480e408f898a26e201dc03b09ce138c645403b94ee138453740378cf20bfa019c1e50761008e17a82610345002e08c808f004600cc01d8009000a00dc05181e905f6002c89f82e50a6e291a005c03b0066028c0f480a9011e002c6b48114801700ec01b8033014607a405480ff0b2a023c01183772386007c6f6800b03b208bc3c28237054a0a5c1e040a3806e00cc054808f01fe00ec14a81eb0146376c41c8863172e)) (q (ReplayFast.packedGroup 6 0xe7c031811519da096400f934f07fe02cc46e8e8500d202bc74e40b3822a09548bc8ba5200902be1ff8039145623740fc8a4100d22a447438edc8103009c03980810d6e1264013807308621b7400f839f01063a1c24280af255a4abc1a2837e815f07d481983630489020608f802700e610c400f85d10b56020443d8e87073e0f2c34881f5048a2bca040c5d127ee0e7c02240738d7608bc2e88115073e124ca108082804f046422880510926125c1cf801f004e0de419e801b06b1009e23f839f244e11442e285cd0842007c01c859501024b2c1288375004e24ac193890507be01cc21289190b02070c37686fb015e44bc5ec8103116e40ac1128e68815f33148974081873e489c00f80810036331480640818cd225441a5817f0fd2094c29181728037489c804801b01020eec417924d1d8d02b60d8841b0b0e41cc02ac055018502a60288451081606c400980cf02360dfc129833b1a9101e60ca918080ef013c3eb4031806201dc03c40a7816e008204fc84b15f901ee03d8390813b1abc18b919e813314c42c3877c812b025423c4083813a376c2938083041e1bac6ed82cf022e0262041c09d0106086204ec04500b102667918f1f07863ca204ac2e914a901166ed852701061bac04a8019022e086412f8ddb009600642ff86dd00260e6c02281b5027e4ffa04acddb0106045c29386eb166a097a041c1211bb501f609085da80f70aac1b480da80e7250c09b40718a9a057a037c5c300e1019660583ab262d01861c080a905a202ba02dc98710aa0332024c04900a20912024c8f3145a139c590404795ee01240d6843d03721dec3bc87610e92011c8928af70092136c0288aed1b062b842fa847d07e6410456b845b07a222c2023c051007e467495781748047210c1bf4017812a0124090806100a2011c578804900d6004c00b80310f5600fc02d8c9f00ca32740118c09018e243c0f98c33057e0dc455685f9184d0186028804715e201240358013002e298401887ab007e027437f805b01ca019446692451485016e0288c9f0092011c5788013002e00c404e86ff0cd601ac53087ab00ca327414f80e300b60c743378141054630cc3458061097a16fc59f833f09ed01863298c950a0e325c850405b809201440238af10026005c018809d0dfe19ac05689c518c631cc21c805b00ca32740458c09018e181498e879f0f2a1b6c38680c902f644c2024c051008e2bc40328c9d002e271401f81b10026350c6048605009201ec01c8b57013e093c4078307193e243c98e8c330f2a089c3868bb10bfe0a1415e8c9b053e0d8c0e282e6809301440328c9d0362011c578803f1a863024302801700c2065440d83070092327c98e87970f2601bc5ab8c850222327c64a81ef0ca21f22037c051007e06c41b88171259a13aa030c051138a31cc01f8065193a01241598c9f02b62d5c1b68072809301440328c9d0362011c578803f1a863024619890f193d011e0f2805900a231cc4e280470872318a023c07d03ca0144023827b0b5e004c00b809d013e1bfc0328c9d138a00fc0d88c6305f2159c03081231d26449422781e6808f01f400b809f03ca01440328c9d138a06c463185d908a2159c0308083069201bc3188047009241ca041c05100ca004c00b809d013e1bfc01f81b102460c1c64e8325119a18a43cf871f079a0e9413d8d05017a0d1c2b2407d80a22c7464d4065812e0144345807d00a231cc00b89c518c6449421c8065200901f6028801702d627146318c73224a135421c903300cb05f422c4023a122126200bc051193e014464285f5004601f40288c73012e30cc00b89c5010630246e482a118c60e7c21c80651f95020e009813f0bf901f60288097002e321401f81b1070601f412f82b91486425c0418ba107461d52041d09701661d5203ec03f0706014404b8c33002e321403e8c090542290c84d80b3132d01f604b803f036203e45d082e30746425c3d9402380a232142fa801700fa00fc0d88c9d0bfe00e45ab83711866243c6048ba107463fb401f838300a2321412f82b91486425c3aa401780a2321403e8353007e06c464f85f5002e05bc55e8133192a07bc06a8c3300460e0c0538321193a1efc3d787a70e721c5425090a108b60b0c0fb4023993e0c1c2ff83210046302200bc05100fa06c40ac80170bfe27c4647832106462bc414881f48047026464a401780a2327c03e801706460c7464e8c09121e30cc1b88082802f01446428c9f0bea01f40ac84bf060e0d4c0d88af101a631cc00b832101f2327406f80e1004630cc32987bf0f5a1e64314856718c5008e029837111a601fc01192b881c332741838353093a18040c140df80fa037c1b8805881bf034c00b82ef053e01441908c9d15e201f40ac84bf190a327c2fa830706a606c461986530f7e1eb4385879901ce0c1c09081ed0c51005e0288c85193e17d403e81b118120c9404b8c330542290c15580db055a16c400b853102720f8c209814c81a7014427540a798120cdc18c4099892a1c64646409580a2020e01c8b5680fb00fc8ce813502ea12fc0d880e11f5201446428c9f0bea1a2c64a8c33007e01f424a8461191a11b4885845d25b6405a03ecc9f0caa32742ff90cf0f4e1c54850829f057901ce01c8b570be2014404a80a706f20ce2031c05927ee27e41ac404984fa) (ReplayFast.packedGroup 6 0x1601f90e28007006c001831d007e003c02f8005003632b493585fd000623f40d8813306a204841b1400f800a28fc00e4005803a017c001804f000a449412990d9022a003c04181210405003e02f800502fa16b400d85cd088a094c86c8115007e017c2e68255224a004c001804f057a0cb4090878506c6156c4924005800a017c007801b0b2a095c5a08a50800b001400d8013000602f4087839f0075003e02f801b0b2a003c2e68003009e30b42d680050026094486c803f073e0c8c24c81210a8e0a0c01e820300e6121a007c003063a017c0078003009e1b74616801b002201a4928805707660d8c0bc810b0cd501a600d805f0022000c027839f00b9015e02f80130f0a006c01f800500060efc1cf80fb00760ed42df84eb08c64ab201dc03f037619ac1784011870e02b48fc400f8036003c868813b017a04cc20c400f8242017c0088003009e16b42e8839d0dba30b40028363150649ac65681e305de003a008c5890b264e7413f400f836e1f8c01c835b018a25d44bb8d2505810016007800500be000c008836300ae00ec1d0800300be013c04180628077003c02f803b0022000c1b181cf03a6006c9358cad0b9a171422881b306a22344228804f00dd00ee008800300be003c1b181d30b5a0582008c00f0036017c2ca801100be000c191806919fa02ec03c837e8023017c001800f00ae0d8a007c011001e004c0108002803b007402f401b8232006a013c04f14ca04541588ee7045e1a840d48167004e0ca401d8c6718c60e14634403b871e1c9c3bf803b087a0ea201dccdb05c23362013ca6b14fa10f45f5401b80be01f423f801b1b7e000c02f85c50b9a0e7c02788130242047c06e8027017a102c04081148037000c191801f060e00ec00d8cc714f63174662867e807728144a589bf1406512433f401b80fa017c2e6808b02fe007c23f85c5073e000c027808d00b600ec6168089050201d411d810719da0dd400d8619105e45142394089803e00ec0bf839f0112017c04580030476085a046c07d00be1734045817f003e000c18380af0152031c04980c30166027403a867f0119031e54a8a6f0a1606ac06840c3850202ce1838c8b063a2bbc60287ad0c0a44a2057c05f0116007c0018a93191234e40d280930d5245241408c4d047601d2054c05f0116007c00185f119162a540498281013a01d4046c1290476313a03ec05f073e000c02783230bfe04840348c2d09ea02344098499090a47e403e408d80b613d41248dbc811704842ce805f00060d8c045808d0b8a173402785290a620e340b0806f08a1023618e80028117017c001808b0242013c07e80628117000c02f83a30b3a448c1d08cad06c616a4004839d254e0de42fc82bc810f00fc6e040819602185c44c847b1346185c475889880e3051c096406f84360bdc31b8e7680bf34742cf400380be000c68e405f8006167a023c0c112b9000e02f8059001a0064001844d004d000e0018d1d00b1008e026855280070164090806f010e000c0fa81190b9a11442ec80470b2a1a3c346811902fa0c8483f8a63072a0df401183dd195e2af484e837480470c840be802304ad011e222812f0649000e08c8307008e01c400f80870b9a16542ec8325088a114403781210102000c26e86c901520bca038c0870b9a176400985950f4a0b7c0be8451008e0c1c090811900e2007c040800306a62a02043c00d00df017c97a404780b210ec023805f824201ba023c43b0842003200dcc2d0e62124c00d401d824201a2006c39f001a017c0348397003a07d42f4804723f243645ac84ab2162068476285ff0311011e4d4805c803b003402f80690b5a30b400f8119060e1b7400e80810006047c1a9804709ba51446b8405f8242003600c839f010e07a400987850ab6020c02f85d10d760034629801f022a47e4676843101661b42043c05f0ba21aec0f4800d0b2a004c2958ccf010e020c4d4907f0236040411982a504a219a439840879bda03a45738b0312622c2202fc1e90b5e26cc02ec083022900366788013092e00344fb8a0d0bbe0e7c04381dc808f2a646594003809201641fc830700062cac578896504f606ac05e914d0e01000e0248059060e2fac4ad8af7035a45043298ad7000606c46b883710116011a001c6a70092256c0d683a90ef21d245b891410c9e476c4138a27159a27ec0c0808d21560fd4065805f00ba000a040c059022a2c245738b03017a4534601825a80e301a40378c2d003e0c1c0388b0915ce2c0c1a0825a80e301a42d6806f0c9a007c0248059185a046418380af224a0e8400480710186020433840c3803e01241a992bd21b209ec5f5895b19ce2bda057c06900de30b400f80490c9a0c1c0578353257a436413d90a312c62bda057c11900de016400f804900d216b434186dd0b2a402449284dd015205f40ba408182ea1372038c6830ae2262c1b2406f80d216b400f85cb0c9209f402780f500de17242688207073e471408f85b9022a12a40f3915b0092175a034c01f060e01a42e5864904fa013c07a806f0b9219341cf8071086201448ad84bf03ce013c10482dd051210e45f8893c80e301a4027801f0c922a5c26885cb00de09f407a8071023217dc0f88049031e01cc02884f30cbe01441ba821c80e724343a84069804e01cc21881190b7a020408a85af2242))) (q (q (ReplayFast.packedGroup 6 0x10c5ff89b9002e318c20781ad186e31a200bc02d0002010c43a89b900a201cc4568c69008a005c00189950bfe13949e64017887e007a000c02d003a30a44dc800100a2005c634840f035a194c00f923322850006016801d1852011c0e2804317fe0dec4dc811500e60694094804105420002020c02d137201cc00e8c29044201046344001a1b2125462d8c5f0162181c079800105d90076016811516ca46ac62d801d012e01cc4ca8c690bea19b414e4047852a0c8c14a8219022a2d9401689b9008a011c00585eb185200fc0398acb0252125c63186b10121011e14a8323022a2d942c68013052a15cc0cc802d008e30a4113914f04d2008440d4047808e01cc08a802d238a316c0218bff137201146348129034a168c05886a50ca61b7c0c38c630926317a023c11516ca00b48e28c5b003a010c023805108ae026a023c2271a421202022c02d18c9010637b801e805b2d9414a8115005a010402e8045044e196c4ce808f13ba0d9c91b87250e4e1c443718097092a01cc4ca89d3217e47044ea829f00ad0116020805d13b200b414a8115135a0d54022865b133a023c35987250e22500c24a89d2808b01044d68221008a2674023805d835e069c4eb8051128d011e020804713b9011608a802d18620a52020c02d052a04540d5829900ce010402282211862305466f804785420c241aa85fb246d01160338041053206ac0168295022a196c60a8cdf24620172016cb65052a04540168063039a011c113804504d209ac1a9819522ed011e08a829500c6073401682990472337c0238ccb0c463332023c239062e00b40d5829919be17c402083550ca6105425f94310e421c545b28115052a018c0e6819912760a7c84b804721424e3c53f8cd5044218e417e826a80c700b414c8239182a018c0168067853201141b38cde805b08e418b941716ca045401689dd06ce019c0c2805700e6275426993e480cf000c11c8b65005a27748e18b4d06e223d4039402d805a010e14a81150086036477840638082243c66f4047853e0d5c094921d0e361b8c0a4801e808b2d9414a82990356045411380450cb630540238cd500ae0a7c66f83090d520e3c392871123820172023c04700e60a640d5812b19be1aa432886e51329017624a8ccc808f0a6408a8b65235632ec1b88481222208c432e83e719aa007c2298071201d011611c811516ca089c14a82990356000c8d88c150f8a337a021c31d052900063888000808330a414c8c3e804f009c01c8b4f022a013c0318359173610840018219039a2d1418484971205009e08a804f0082000c0da8ef110ea009c028899106ea0e8434f4041822a000c0da804f1de221d4013801f008601044454027803e045411d91790b9a0dc40134043886246ac016843d1115010643a8ba500860cd40208c2880871e74634404197fe243c633403d800616541f88d3b187500b64ce89db135a243c4ee4029807a3ddc01482d1005900f60018fe48053010c01e8041001a000c7f280291eee02ac10c899b24a244e44fc909123864ff2021c03d0082000c7f285bd206a00a412c8b97148a0944769900505363dda020c029007a01040018fe5172e094480282c91eed0106001802903d60864928913921223ddc021804117e9010e001861d23862362020c0031fca00a41688503206d00a60228029007a000c02080430b2a043400c81e8808b00a401e8043009e011408a40438052036402e404180520172016c24d206d00a680e80391eee00b481a80291d0a000c7f282cf022e3c8a016c02d03ca3ddc12c901d007201dc0218fe5042208547d18e8500821522021cf7700f200b601680430c6200d2021cf77000600b480e803d00723a140149035124e094c523826b02fa1892016c0031da63ddc12c8fe503f601f401680e90086020c2be855f0b7a093481b80670a821bb4383908707120e2c4d3828f0145010e0168f771fca07ec7698043008e3a12021c019005b01f47bb8fe5005a3b4c80e804301063bc443a404383f6096401c807703861bb437990870d9a4b047d182131d0a010c06081c680fb00e47bb802d1fca07ec30e807d00ff0934a1e40778a8201da03ed01d206a020c198403d80fa00f416b805880fb000c7f28f23059e3dda01ec03d0ba901e6168807780ee40da01ec03d00b2084c0e782111fca3ddc9fb807904da02d440d800b038209341114079807a01640e682111fca3ddc01c8b4904c64ff201ed3f700f209bc0c6819b0172000c7bb8fe5059e3c8c005803d056e3f2a03cc0590b76016403ac003043101be01f82cc804b0fbc5cc858716620094015cb9900d22e641f7802b01b201ba039ca7f128e0a64535402b87de045c0f98b990b0e05541f2844d0b9a172c2de8407080610140098ec11fc23fac0158545007201cc0038f6102c618741898785048e1564257875080e7045c7608fe900320b34039406f80d2101c2028fe908b2147428d815500de167a039c11700720c3a037c58707ca00640098ec1022e07cc0428145012a072c77891ab03a215540fe82c680d3055495d402597320fbc7608e71004a491c0f485c518a2030400a806919da0452034ce711fd60fe42018fe1002a082c1d6405f8006087a02bc22711a500f606b81c100fe258200ecc65086626e200dc1ab034e2532008c551009e333a007d05b01ed) (ReplayFast.packedGroup 5 0x8c00680170032013c1d18082802f008c1d180170006006408b819f244e01a4017801f00562464228806f0072049401382d108fe44ba013c0390b9610942e685c5001a16f40138ecf0a8a058c30e84451141009e1f681451e41008e00b80030156016200bc001073e000c00b80ab047e00342de801f0046172c2288e97002a1f0c28a80491d1240fc10290208047000c0068fe500fe376a00bc01f002e0e8c001802308a2489c018802a8047005c2e685c50b960e8c11f800d002616f40118027022e489c0178069123210940b185430a8a1e1419683a71bbd009e00b803108a1008e00b84510062005c1d18023244e01a448c4023802e172c00c85950b8a173400182190c3a012c16882cf056e11141c18a430a5e07fc06b813c802f0e8c00680010106013c00c400d80060034743839f03d24c0c10c8018801b005c0068019009e00b401186dd185a0e8c2ad932309060134009819f003e01b408e80331076110200bc00d003200b402783a30ab64c8c89c804d0026000c2ca8785004e005c7789091054e04f41ba80a7007500ce95792ad023a0152013c00d0032013c01185ad13ee045c00185ff0595008e2d6800d0b9a008c01680190ab64c8c08b80130006009c01e878501de0e441ae8060804f00b489c848b004d00b60068019009e01d2011c2df0916008a013c5cd07ad0036006804f00bd00362d6800d00061724139831b0b0a090401b907f02d90036001800d135205b2006c5ad00062d648e283b320fe00342e6858e801b003402c401d91920dca00bc0030432094416a40018006000408a8027002e00d40008027002e00740fa8059022a42bc11082271452422c0cd8004803b0454000802700b2005c8578227211609340cd822b1a1e045c05f82ab00c1005e00081150b5e009c02c8013003a1aec0288497003e10a4459802d001a145400c8595002e08345098176805b125c87e401d80820004013801d08521adc08a85af00b2004c6af8043007e00b4022895d15ce18d4581834103561fbc26b864d024d00b60098001004e016408a801d0d6e357c0218ccf006600b2022c6b700260c5418589b918c62ffc0d684d70fde19344328127073248ca020c001004e0104584403f8002009c2148045013d00b60cb8001004e10a401f802d008b17d402040438b5e0d743c2404198d20a4c4ee403f89ea3ff2016cae716124e24581401d8002009c01680fb0852314c0198a65003a25740748b090a1e2c0a019c001004e0064002402d8002009c6298001004e00640008027022a299c00e8101007e06c4877805300650076138829327aa319a00bc1d91aa900060008239005a)) (q (ReplayFast.packedGroup 4 0x2c0434011800a07aa006c01309d9001e2cf8005800a108400680130006001c2ca839f002a013c2e185c9049a09cc00c868d03d2291c0a5810d0aa205f4120878b104610c422484c306be439412880170d3a1c145d280112352057413a4017818a21dc1974007800e1aec00a85c3051609ca00ac0050842008a003c013001a0014210843101321672002c017000e0e7c2d6800d002a107c05d80b7031a11342e58013000600040028019022e01b40108027003a28cc09887e4803b005c2d6800d002a107c0098003000e172c226839f0002001400c85cd033600740be819f04aa111401e8b4a803b009c00b85ad001a005420f80b70026000c00385cb089a0e7c00080050032008403681170b9a063405d819b0f0e29a4082801d007a35c4052807b0bca288200ec003043209e41b9801d0959009e00b8007089a13d400b80070b5a003400a841f016e000c2e5844d073e00040029145003e009408b847f00b641041698f26800b066c00284f500b6285200ac027000602ac00a40278006001c2e580170026161c2038015132201ac07f40158032005c00384070b0e172c0068003073e000400f8ded009228546cf8113001a001c2e58001073e000c74b8015059e2262003c017001a000c40080230296001a011c001001a0e7c04140178002) (q (ReplayFast.packedGroup 3 0xdd433480188013002400590db07b1001e008801700420014003830d12761c0a003c021000a000493c839f24e21454003800300a2124c011817f003e009412a8fd88003008400292710002004a008c00524f249ec00b8011017a1f02000c027002a125c000801d0052001454f801b092600ac2928a1b08723442015cd451a96180c18b8d371ba500a600e800523da271a00ec437003d005e00b80050039009e0288014804733fc86e8400803b04b42118000802f005c6c9801d0027000c0094021892e005200ec00508a500661329008802f0014229800500062cd40324015800a1164002843b073e00a2009c0650142) (ReplayFast.packedGroup 1 0xa8021000a000493c839f24e2147428a801100060144249800f000e002400590dd010e0a1a005c005002e49e428e851507b211ac078800d2266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30102 : (runProg 6 (evenMask 217) (s30102,get4 s30102 0) p30102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h82 h88 h90 h96 h100 h102 h106 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30102 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R Z7688 u34 34),(R u1 Z9 1)⟩,⟨Z984,(R (R Z4886 u72 72) u106 106),Z984,Z984⟩,⟨Z2002,(R (R Z5599 u96 96) u102 102),Z2002,Z2002⟩,⟨Z3018,(R Z6539 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z4428 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1190 24),(R (R Z5156 u100 100) u126 126),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2212 u44 44),(R (R Z5732 u96 96) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3247 63),Z6838,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4634,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,(R Z5272 u100 100),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5804 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3525,Z7096,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z732 15),(R Z4797 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5396 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6092,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3763,(R Z7264 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R Z7737 u34 34),(R u65 Z34 65)⟩,⟨Z1023,Z5057,Z1023,Z1023⟩,⟨Z2030,(R Z5634 u106 106),Z2030,Z2030⟩,⟨Z3086,Z6600,Z3086,Z3086⟩⟩,⟨⟨(R Z294 u72 72),Z4484,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u26 Z1236 26),Z5193,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,(R Z5750 u96 96),Z2318,Z2318⟩,⟨Z3264,Z6900,Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4692 u126 126),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1430 76),(R (R Z5297 u106 106) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3614,(R Z7129 u34 34),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4831 u72 72) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5450,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2806,(R Z6170 u82 82),Z2806,Z2806⟩,⟨Z3864,(R Z7354 u34 34),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4254,(R Z7765 u34 34),(R u1 Z91 1)⟩,⟨(R u24 Z1077 24),Z5082,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2047,(R Z5670 u100 100),Z2047,Z2047⟩,⟨(R u108 Z3113 108),Z6720,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4538 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1295 26),Z5217,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2349,(R (R Z5770 u100 100) u106 106),Z2349,Z2349⟩,⟨Z3320,(R Z6972 u34 34),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4753 u72 72),Z669,Z669⟩,⟨Z1490,Z5325,Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R Z5859 u126 126),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3666,(R Z7181 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4853 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z5470 u100 100),Z1817,Z1817⟩,⟨(R Z2880 u54 54),Z6248,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨(R Z3980 u72 72),Z7571,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨Z160,Z4340,Z160,Z160⟩,⟨Z1167,(R Z5127 u96 96),Z1167,Z1167⟩,⟨Z2109,(R (R Z5712 u96 96) u100 100),Z2109,Z2109⟩,⟨(R Z3175 u126 126),(R Z6769 u34 34),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4580 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z5255,Z1341,Z1341⟩,⟨Z2365,(R (R Z5788 u100 100) u126 126),Z2365,Z2365⟩,⟨Z3455,Z7012,Z3455,Z3455⟩⟩,⟨⟨Z712,(R (R Z4777 u72 72) u106 106),Z712,Z712⟩,⟨Z1510,(R (R Z5375 u100 100) u106 106),Z1510,Z1510⟩,⟨Z2664,Z6030,Z2664,Z2664⟩,⟨Z3710,(R (R Z7228 u34 34) u82 82),Z3710,Z3710⟩⟩,⟨⟨Z967,(R (R (R Z4869 u72 72) u102 102) u106 106),Z967,Z967⟩,⟨(R Z1919 u102 102),(R Z5492 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4018 u72 72),(R Z7643 u34 34),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u100 100),(R Z7693 u34 34),(R u65 Z21 65)⟩,⟨(R u24 Z988 24),(R Z4890 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2009,(R Z5604 u96 96),Z2009,Z2009⟩,⟨(R u127 Z3045 127),(R Z6544 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,(R Z4444 u106 106),Z244,Z244⟩,⟨(R u24 Z1194 24),(R Z5163 u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2219 108),(R (R Z5736 u96 96) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3251 127),(R Z6844 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4648 u126 126),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u26 Z1395 26),(R (R Z5276 u100 100) u126 126),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2454,(R (R Z5810 u102 102) u126 126),Z2454,Z2454⟩,⟨Z3547,Z7104,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4802 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1617 24),Z5408,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6126,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3794,(R Z7277 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4210 u96 96),(R Z7742 u34 34),(R u1 Z38 1)⟩,⟨Z1052,(R Z5063 u100 100),Z1052,Z1052⟩,⟨Z2034,(R (R Z5653 u96 96) u100 100),Z2034,Z2034⟩,⟨(R Z3095 u44 44),Z6638,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z298 u102 102),Z4508,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1280,(R Z5198 u100 100),Z1280,Z1280⟩,⟨Z2329,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2329,Z2329⟩,⟨(R u63 Z3268 63),(R (R Z6907 u34 34) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4704,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1453,Z5308,Z1453,Z1453⟩,⟨(R u113 Z2530 113),Z5833,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3619,(R Z7134 u34 34),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R Z4836 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,(R (R Z5455 u96 96) u102 102),Z1786,Z1786⟩,⟨(R u127 Z2834 127),(R Z6186 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3874,(R Z7361 u34 34),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4308,Z7793,(R u65 Z116 65)⟩,⟨(R u24 Z1087 24),Z5086,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2054,(R (R Z5679 u102 102) u126 126),Z2054,Z2054⟩,⟨(R u108 Z3117 108),(R Z6738 u34 34),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z375,(R Z4548 u96 96),Z375,Z375⟩,⟨(R u26 Z1299 26),(R Z5221 u126 126),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2353,(R Z5774 u100 100),Z2353,Z2353⟩,⟨Z3352,Z6985,Z3352,Z3352⟩⟩,⟨⟨Z695,(R (R Z4759 u72 72) u102 102),Z695,Z695⟩,⟨Z1494,Z5350,Z1494,Z1494⟩,⟨(R u49 Z2610 49),(R Z5865 u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3672,(R (R Z7192 u34 34) u82 82),Z3672,Z3672⟩⟩,⟨⟨Z940,(R (R Z4857 u72 72) u96 96),Z940,Z940⟩,⟨Z1837,(R (R Z5474 u102 102) u106 106),Z1837,Z1837⟩,⟨(R u118 Z2896 118),Z6290,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨(R Z3990 u72 72),Z7587,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4348,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1176 u88 88),(R Z5137 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,(R (R (R Z5716 u96 96) u100 100) u126 126),Z2128,Z2128⟩,⟨Z3200,(R Z6783 u34 34),Z3200,Z3200⟩⟩,⟨⟨(R u26 Z478 26),(R Z4592 u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1364,(R (R Z5259 u96 96) u102 102),Z1364,Z1364⟩,⟨Z2378,(R Z5792 u102 102),Z2378,Z2378⟩,⟨Z3463,(R Z7040 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z716,(R Z4782 u72 72),Z716,Z716⟩,⟨Z1516,(R (R Z5381 u100 100) u126 126),Z1516,Z1516⟩,⟨Z2669,(R Z6035 u82 82),Z2669,Z2669⟩,⟨Z3721,(R Z7237 u82 82),Z3721,Z3721⟩⟩,⟨⟨Z972,(R (R Z4873 u72 72) u102 102),Z972,Z972⟩,⟨Z1926,Z5497,Z1926,Z1926⟩,⟨(R u113 Z2958 113),Z6460,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4028 u72 72),(R Z7648 u34 34),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,Z7708,(R u65 Z25 65)⟩,⟨Z1005,(R Z4894 u72 72),Z1005,Z1005⟩,⟨Z2016,(R (R Z5608 u100 100) u102 102),Z2016,Z2016⟩,⟨(R u127 Z3056 127),(R Z6555 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,Z4460,Z261,Z261⟩,⟨(R u24 Z1198 24),(R Z5174 u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2274 108),(R Z5741 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3255 127),Z6865,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4660 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1401,(R Z5282 u102 102),Z1401,Z1401⟩,⟨Z2478,(R Z5814 u102 102),Z2478,Z2478⟩,⟨Z3575,Z7111,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R Z4807 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6132 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3830,(R Z7291 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R Z7748 u34 34),(R u65 Z62 65)⟩,⟨Z1063,(R Z5072 u126 126),Z1063,Z1063⟩,⟨Z2039,(R Z5658 u96 96),Z2039,Z2039⟩,⟨(R u108 Z3100 108),Z6664,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4520 u96 96) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),Z5205,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,(R (R Z5758 u100 100) u102 102),Z2340,Z2340⟩,⟨(R u63 Z3272 63),(R Z6922 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4714,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,Z5314,Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R (R Z5846 u106 106) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3651,Z7152,Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4842 u72 72) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1791,(R Z5460 u96 96),Z1791,Z1791⟩,⟨(R u127 Z2846 127),(R (R Z6196 u34 34) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3879,Z7433,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4324,Z7814,(R u65 Z127 65)⟩,⟨(R u118 Z1111 118),Z5094,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5694,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z3127 63),(R Z6751 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4556 u100 100) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1303 26),(R Z5240 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2357,(R (R Z5778 u100 100) u126 126),Z2357,Z2357⟩,⟨Z3372,(R Z6993 u34 34),Z3372,Z3372⟩⟩,⟨⟨Z703,(R (R Z4767 u72 72) u126 126),Z703,Z703⟩,⟨Z1499,(R (R Z5364 u96 96) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2624 113),Z5911,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3683,(R Z7215 u82 82),Z3683,Z3683⟩⟩,⟨⟨Z950,(R (R (R Z4861 u72 72) u100 100) u106 106),Z950,Z950⟩,⟨Z1871,(R (R Z5480 u102 102) u126 126),Z1871,Z1871⟩,⟨(R Z2910 u88 88),Z6336,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨(R Z4002 u72 72),Z7604,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4356,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R Z5144 u96 96),Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R (R Z5720 u96 96) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3232 63),(R Z6819 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,(R Z4604 u102 102),Z512,Z512⟩,⟨Z1370,(R Z5264 u96 96),Z1370,Z1370⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z5796 u102 102) u106 106),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3491,(R Z7044 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z720,(R Z4787 u72 72),Z720,Z720⟩,⟨Z1534,(R Z5385 u102 102),Z1534,Z1534⟩,⟨Z2680,Z6059,Z2680,Z2680⟩,⟨Z3738,(R Z7247 u82 82),Z3738,Z3738⟩⟩,⟨⟨(R u24 Z976 24),(R Z4877 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5504,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u26 Z2978 26),(R Z6494 u34 34),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4036 u72 72),Z7659,(R Z4036 u72 72),(R Z4036 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4184,Z7729,(R u65 Z29 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4900 u72 72) u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2025,(R Z5621 u102 102),Z2025,Z2025⟩,⟨(R u127 Z3063 127),(R Z6560 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z268,(R Z4472 u96 96),Z268,Z268⟩,⟨(R u24 Z1202 24),Z5183,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z5746 u96 96) u126 126),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u127 Z3259 127),(R Z6884 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4676,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u26 Z1409 26),(R Z5291 u126 126),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u108 Z2493 108),(R Z5818 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3593,Z7121,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4812 u72 72) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u126 126),Z6155,(R (R u118 (R Z2801 u114 114) 118) u126 126),(R (R u118 (R Z2801 u114 114) 118) u126 126)⟩,⟨Z3860,Z7336,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4240,(R Z7755 u34 34),(R u65 Z68 65)⟩,⟨Z1072,(R Z5077 u96 96),Z1072,Z1072⟩,⟨Z2043,(R (R Z5662 u96 96) u126 126),Z2043,Z2043⟩,⟨Z3108,Z6713,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z343 79),(R Z4530 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),(R Z5211 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,(R Z5764 u100 100),Z2344,Z2344⟩,⟨(R u127 Z3296 127),Z6939,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4728 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R Z5318 u102 102),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R (R Z5852 u106 106) u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3658,Z7171,Z3658,Z3658⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z5464 u100 100) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2852 127),(R Z6230 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3883,(R Z7446 u34 34),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z139,(R Z4332 u100 100),Z7829,Z139⟩,⟨Z1129,(R Z5101 u126 126),Z1129,Z1129⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z5708 u96 96) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3163 127),(R Z6760 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4568 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1307 26),(R Z5248 u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2361,(R Z5784 u100 100),Z2361,Z2361⟩,⟨Z3395,(R Z6998 u34 34),Z3395,Z3395⟩⟩,⟨⟨Z707,(R Z4772 u72 72),Z707,Z707⟩,⟨Z1504,(R Z5370 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R Z5990 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3691,(R Z7220 u82 82),Z3691,Z3691⟩⟩,⟨⟨Z961,(R (R Z4865 u72 72) u100 100),Z961,Z961⟩,⟨Z1897,(R Z5487 u126 126),Z1897,Z1897⟩,⟨(R u113 Z2940 113),(R Z6411 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R (R Z4010 u72 72) u100 100),(R Z7633 u34 34),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4364,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1186 24),(R (R Z5148 u100 100) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2146,(R (R (R Z5724 u96 96) u102 102) u126 126),Z2146,Z2146⟩,⟨(R u63 Z3237 63),Z6828,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4620 u102 102) u126 126),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1381,(R (R Z5268 u100 100) u102 102),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5800 u102 102) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3500,(R Z7050 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4792 u72 72) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z5389 u102 102) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6068,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3759,(R (R Z7251 u34 34) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z980,(R (R Z4882 u72 72) u126 126),Z980,Z980⟩,⟨Z1977,(R Z5508 u126 126),Z1977,Z1977⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6520,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,⟨(R Z4044 u72 72),Z7672,(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4140,(R Z7689 u34 34),(R u1 Z18 1)⟩,⟨Z985,(R (R Z4887 u72 72) u106 106),Z985,Z985⟩,⟨Z2004,(R Z5600 u96 96),Z2004,Z2004⟩,⟨(R u63 Z3024 63),(R Z6540 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4432 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1191 24),(R (R Z5158 u102 102) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2214 u44 44),(R (R Z5733 u96 96) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6839 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4636,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,(R Z5273 u100 100),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3536,(R Z7097 u34 34),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4798 u72 72) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5399 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6102 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3764,(R Z7269 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,Z4204,(R Z7738 u34 34),Z35⟩,⟨Z1046,Z5058,Z1046,Z1046⟩,⟨Z2031,(R Z5636 u106 106),Z2031,Z2031⟩,⟨(R Z3092 u44 44),Z6604,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4488 u106 106),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1273,Z5195,Z1273,Z1273⟩,⟨Z2319,(R (R Z5751 u96 96) u126 126),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R Z6902 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4694,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1440 76),Z5303,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2510 49),(R Z5827 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3615,(R Z7130 u34 34),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R Z4832 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5452,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u63 Z2814 63),(R Z6172 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3866,(R Z7355 u34 34),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4270 u96 96),(R Z7767 u34 34),(R u1 Z92 1)⟩,⟨(R u24 Z1078 24),Z5083,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2048,(R (R Z5671 u100 100) u126 126),Z2048,Z2048⟩,⟨(R u108 Z3114 108),(R Z6721 u34 34),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z366,(R Z4540 u96 96),Z366,Z366⟩,⟨(R u26 Z1296 26),Z5218,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2350,(R (R Z5771 u100 100) u106 106),Z2350,Z2350⟩,⟨Z3324,Z6975,Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4756 u72 72),Z671,Z671⟩,⟨Z1491,(R Z5341 u96 96),Z1491,Z1491⟩,⟨Z2594,Z5860,Z2594,Z2594⟩,⟨Z3668,(R Z7185 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z887,(R (R Z4854 u72 72) u96 96),Z887,Z887⟩,⟨Z1824,(R Z5471 u100 100),Z1824,Z1824⟩,⟨(R u118 Z2886 118),Z6252,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨(R Z3982 u72 72),Z7577,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4342 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1168,(R Z5129 u102 102),Z1168,Z1168⟩,⟨Z2121,(R (R Z5713 u96 96) u100 100),Z2121,Z2121⟩,⟨Z3196,Z6772,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4582 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z5256,Z1343,Z1343⟩,⟨Z2366,(R (R Z5789 u102 102) u106 106),Z2366,Z2366⟩,⟨Z3456,Z7018,Z3456,Z3456⟩⟩,⟨⟨Z713,(R Z4779 u72 72),Z713,Z713⟩,⟨(R u26 Z1511 26),(R Z5378 u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2665,Z6031,Z2665,Z2665⟩,⟨Z3716,(R Z7231 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z969,(R (R Z4870 u72 72) u102 102),Z969,Z969⟩,⟨(R Z1920 u102 102),(R (R Z5493 u106 106) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6454 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4020 u72 72),(R Z7644 u34 34),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4156 u102 102),(R Z7694 u34 34),(R u65 Z22 65)⟩,⟨(R u24 Z989 24),(R Z4891 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2010,(R Z5605 u96 96),Z2010,Z2010⟩,⟨(R u127 Z3049 127),(R Z6547 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,Z4448,Z247,Z247⟩,⟨(R u24 Z1195 24),(R (R Z5164 u102 102) u126 126),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2223 108),(R (R (R Z5737 u96 96) u106 106) u126 126),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3252 127),(R Z6845 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4652 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1396 26),(R (R Z5278 u102 102) u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2475 u44 44),(R Z5811 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3566,Z7106,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4803 u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u24 Z1623 24),(R Z5414 u126 126),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2738 113),Z6127,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3827,(R Z7279 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4212 u96 96),(R Z7744 u34 34),(R u1 Z40 1)⟩,⟨Z1053,(R Z5064 u102 102),Z1053,Z1053⟩,⟨Z2035,(R (R Z5654 u96 96) u102 102),Z2035,Z2035⟩,⟨(R Z3096 u44 44),Z6640,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4512 u126 126),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1282 u90 90),(R Z5199 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,(R (R Z5755 u100 100) u102 102),Z2330,Z2330⟩,⟨(R u63 Z3269 63),(R Z6908 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4708 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,(R Z5309 u126 126),Z1468,Z1468⟩,⟨(R u113 Z2531 113),(R Z5839 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3620,(R Z7136 u34 34),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4838 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1787,(R Z5456 u96 96),Z1787,Z1787⟩,⟨(R u127 Z2837 127),(R Z6190 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3875,Z7411,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,Z7799,(R u65 Z117 65)⟩,⟨(R u24 Z1088 24),(R Z5087 u126 126),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2055,Z5681,Z2055,Z2055⟩,⟨Z3119,Z6747,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4550 u96 96) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1300 26),(R Z5236 u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2354,(R Z5775 u100 100),Z2354,Z2354⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R Z4761 u72 72) u106 106),Z696,Z696⟩,⟨Z1495,(R Z5352 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2621 113),(R Z5872 u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3675,(R Z7193 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z941,(R (R (R Z4858 u72 72) u96 96) u126 126),Z941,Z941⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5477 u102 102),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u118 Z2897 118),Z6292,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨(R Z3992 u72 72),(R Z7590 u34 34),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4350,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1177 u88 88),(R (R Z5138 u96 96) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5717 u96 96) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3201 u54 54),Z6806,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4596 u102 102) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1366,(R Z5260 u96 96),Z1366,Z1366⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z5793 u102 102),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨Z3465,(R Z7041 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z717,(R (R Z4783 u72 72) u126 126),Z717,Z717⟩,⟨(R u26 Z1517 26),(R Z5382 u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2670,Z6040,Z2670,Z2670⟩,⟨Z3722,(R (R Z7238 u34 34) u82 82),Z3722,Z3722⟩⟩,⟨⟨Z973,(R (R Z4874 u72 72) u102 102),Z973,Z973⟩,⟨Z1928,(R Z5498 u126 126),Z1928,Z1928⟩,⟨Z2961,Z6472,Z2961,Z2961⟩,⟨(R Z4030 u72 72),(R Z7649 u34 34),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4172,Z7714,(R u65 Z26 65)⟩,⟨Z1006,(R (R Z4897 u72 72) u126 126),Z1006,Z1006⟩,⟨Z2019,(R Z5613 u100 100),Z2019,Z2019⟩,⟨(R u127 Z3057 127),(R Z6556 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4462,Z262,Z262⟩,⟨(R u24 Z1199 24),(R Z5176 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5742 u96 96) u126 126),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3256 127),Z6866,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4664 u106 106),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1403,(R Z5283 u102 102),Z1403,Z1403⟩,⟨(R Z2479 u44 44),(R (R Z5815 u102 102) u126 126),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3579,Z7114,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z747 79),(R Z4809 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6136,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3854,Z7320,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4228 u106 106),(R Z7750 u34 34),(R u65 Z63 65)⟩,⟨Z1064,Z5073,Z1064,Z1064⟩,⟨Z2040,(R Z5659 u96 96),Z2040,Z2040⟩,⟨(R u108 Z3105 108),Z6691,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4522 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z5206,Z1287,Z1287⟩,⟨Z2341,(R (R Z5759 u100 100) u102 102),Z2341,Z2341⟩,⟨(R u63 Z3273 63),Z6935,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4716,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1473,Z5315,Z1473,Z1473⟩,⟨(R u113 Z2535 113),(R Z5847 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3652,Z7154,Z3652,Z3652⟩⟩,⟨⟨(R u79 Z788 79),(R Z4845 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,(R Z5461 u96 96),Z1808,Z1808⟩,⟨(R u127 Z2847 127),(R Z6200 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3880,(R Z7434 u34 34),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4326 u96 96),Z7819,(R u65 Z128 65)⟩,⟨(R u118 Z1112 118),Z5098,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5696,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z3128 63),(R Z6752 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4558 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1304 26),Z5243,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2358,(R Z5779 u100 100),Z2358,Z2358⟩,⟨Z3373,(R Z6994 u34 34),Z3373,Z3373⟩⟩,⟨⟨Z704,(R Z4768 u72 72),Z704,Z704⟩,⟨Z1500,(R (R Z5366 u96 96) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2632 113),(R Z5915 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3684,(R Z7216 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z951,(R (R Z4862 u72 72) u100 100),Z951,Z951⟩,⟨Z1873,(R Z5481 u106 106),Z1873,Z1873⟩,⟨Z2912,Z6406,Z2912,Z2912⟩,⟨(R Z4004 u72 72),Z7614,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4358,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1183 24),(R Z5145 u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R (R Z5721 u96 96) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3233 63),Z6822,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4606 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R Z5265 u96 96),Z1371,Z1371⟩,⟨(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R Z5797 u102 102) u106 106),(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126)⟩,⟨Z3495,(R Z7046 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z721,(R (R Z4788 u72 72) u96 96),Z721,Z721⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5386 u102 102),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2682,(R Z6062 u34 34),Z2682,Z2682⟩,⟨Z3739,(R (R Z7248 u34 34) u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u24 Z977 24),(R Z4879 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1946 u34 34),(R Z5505 u126 126),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u26 Z2981 26),(R Z6495 u34 34),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R Z4038 u72 72),Z7664,(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4188 u126 126),(R Z7733 u34 34),(R u65 Z30 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4901 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2027,(R Z5622 u102 102),Z2027,Z2027⟩,⟨Z3068,(R Z6566 u34 34),Z3068,Z3068⟩⟩,⟨⟨Z270,(R Z4476 u100 100),Z270,Z270⟩,⟨(R u24 Z1204 24),(R Z5186 u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2295,(R Z5747 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z6891 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4678,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1412,(R Z5294 u106 106),Z1412,Z1412⟩,⟨(R u108 Z2497 108),(R Z5819 u106 106),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3595,Z7124,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4827 u72 72) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6156,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,⟨Z3861,Z7340,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4244,(R Z7756 u34 34),(R u65 Z70 65)⟩,⟨Z1074,(R Z5078 u100 100),Z1074,Z1074⟩,⟨Z2044,(R (R Z5663 u100 100) u102 102),Z2044,Z2044⟩,⟨(R u108 Z3109 108),(R Z6714 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4532 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),(R Z5212 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,(R Z5765 u100 100),Z2345,Z2345⟩,⟨(R u127 Z3298 127),Z6943,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4732 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5320 u106 106),Z1481,Z1481⟩,⟨(R (R u113 Z2540 113) u114 114),Z5853,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3661,(R Z7176 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5466 u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2855,Z6242,Z2855,Z2855⟩,⟨Z3885,(R Z7450 u34 34),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,(R Z4334 u102 102),Z141,Z141⟩,⟨(R u24 Z1130 24),(R Z5116 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2083,(R (R Z5709 u96 96) u100 100),Z2083,Z2083⟩,⟨(R u127 Z3164 127),(R Z6761 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4572 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),(R Z5249 u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2362,(R (R Z5785 u100 100) u126 126),Z2362,Z2362⟩,⟨Z3397,(R Z7000 u34 34),Z3397,Z3397⟩⟩,⟨⟨Z708,(R (R Z4773 u72 72) u96 96),Z708,Z708⟩,⟨(R u26 Z1505 26),(R Z5371 u96 96),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2636 113),(R Z5991 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,(R Z7224 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z964,(R (R Z4866 u72 72) u100 100),Z964,Z964⟩,⟨Z1911,(R Z5488 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R Z6412 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R (R Z4012 u72 72) u100 100),Z7636,(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4366 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1187 24),(R (R Z5150 u100 100) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2155,(R Z5728 u96 96),Z2155,Z2155⟩,⟨(R u63 Z3238 63),(R Z6829 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1382,(R Z5269 u100 100),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5801 u102 102) u106 106) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3517,(R Z7052 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R Z4793 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5390 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6072,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3760,(R (R Z7253 u34 34) u82 82),Z3760,Z3760⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4883 u72 72) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1978,(R Z5587 u96 96),Z1978,Z1978⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R Z6534 u34 34),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,⟨(R (R Z4046 u72 72) u126 126),Z7682,(R (R Z4046 u72 72) u126 126),(R (R Z4046 u72 72) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u96 96),(R Z7690 u34 34),(R u65 Z19 65)⟩,⟨Z986,(R (R (R Z4888 u72 72) u106 106) u126 126),Z986,Z986⟩,⟨Z2006,(R (R Z5601 u96 96) u106 106),Z2006,Z2006⟩,⟨(R u63 Z3025 63),(R Z6542 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4436 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R Z5160 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 Z2217 108),(R (R Z5734 u96 96) u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3249 127),(R Z6841 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4640,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,(R Z5274 u100 100),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5806 u102 102) u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3545,Z7098,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z737 15),(R Z4800 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5400 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6106,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3774,(R Z7274 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4208,(R Z7740 u34 34),(R u1 Z36 1)⟩,⟨Z1048,Z5060,Z1048,Z1048⟩,⟨Z2032,Z5639,Z2032,Z2032⟩,⟨Z3093,Z6616,Z3093,Z3093⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4500,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1274,Z5196,Z1274,Z1274⟩,⟨Z2326,(R (R Z5752 u96 96) u126 126),Z2326,Z2326⟩,⟨(R u63 Z3266 63),(R Z6905 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5306 u126 126),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z5830,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3616,(R Z7131 u34 34),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),(R Z4834 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5453 u126 126),Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z6174 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3868,(R Z7356 u34 34),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4272 u96 96),Z7778,(R u1 Z104 1)⟩,⟨(R u24 Z1079 24),Z5084,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2049,(R Z5676 u102 102),Z2049,Z2049⟩,⟨Z3115,(R Z6731 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u24 Z369 24),(R Z4544 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1297 26),Z5219,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2351,(R (R Z5772 u100 100) u106 106),Z2351,Z2351⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R Z4757 u72 72) u96 96),Z689,Z689⟩,⟨Z1492,(R Z5342 u100 100),Z1492,Z1492⟩,⟨(R u49 Z2597 49),(R Z5861 u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3670,(R Z7190 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z917,(R (R Z4855 u72 72) u96 96),Z917,Z917⟩,⟨Z1825,(R (R Z5472 u100 100) u126 126),Z1825,Z1825⟩,⟨(R u118 Z2888 118),(R Z6255 u34 34),(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨(R Z3984 u72 72),Z7581,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨Z164,(R Z4344 u106 106),Z164,Z164⟩,⟨Z1171,(R Z5131 u106 106),Z1171,Z1171⟩,⟨Z2122,(R (R Z5714 u96 96) u100 100),Z2122,Z2122⟩,⟨(R Z3198 u54 54),Z6776,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z455,(R (R Z4588 u100 100) u126 126),Z455,Z455⟩,⟨Z1362,(R Z5257 u126 126),Z1362,Z1362⟩,⟨Z2367,(R Z5790 u102 102),Z2367,Z2367⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩,⟨⟨Z714,(R Z4780 u72 72),Z714,Z714⟩,⟨(R u26 Z1512 26),(R Z5379 u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2666,Z6032,Z2666,Z2666⟩,⟨Z3718,(R Z7234 u82 82),Z3718,Z3718⟩⟩,⟨⟨Z970,(R (R Z4871 u72 72) u102 102),Z970,Z970⟩,⟨(R Z1922 u102 102),Z5495,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6455 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R (R Z4024 u72 72) u106 106),(R Z7645 u34 34),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R Z7696 u34 34),(R u65 Z23 65)⟩,⟨Z990,(R Z4892 u72 72),Z990,Z990⟩,⟨Z2013,(R Z5606 u96 96),Z2013,Z2013⟩,⟨(R u127 Z3050 127),(R Z6548 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z256,Z4452,Z256,Z256⟩,⟨(R u24 Z1196 24),Z5166,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 Z2224 108),(R Z5739 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3253 127),(R Z6847 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4656 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u26 Z1398 26),(R Z5280 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2476 u44 44),(R Z5812 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3572,Z7107,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4804 u72 72) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u24 Z1624 24),Z5415,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2739 113),(R Z6130 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3828,(R Z7282 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4216 u100 100),(R Z7745 u34 34),(R u1 Z41 1)⟩,⟨Z1057,(R Z5066 u106 106),Z1057,Z1057⟩,⟨Z2036,(R Z5655 u96 96),Z2036,Z2036⟩,⟨(R Z3097 u44 44),Z6649,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z300,(R (R Z4514 u96 96) u100 100),Z300,Z300⟩,⟨(R Z1283 u90 90),(R Z5201 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2331,(R (R Z5756 u100 100) u102 102),Z2331,Z2331⟩,⟨(R u63 Z3270 63),(R Z6910 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4710,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,Z5310,Z1469,Z1469⟩,⟨(R u113 Z2532 113),(R Z5840 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3642,Z7144,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4839 u72 72) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1788,(R (R Z5457 u96 96) u106 106),Z1788,Z1788⟩,⟨(R u127 Z2840 127),(R (R Z6194 u34 34) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3876,Z7412,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4320,Z7802,(R u65 Z118 65)⟩,⟨(R u24 Z1090 24),(R Z5091 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2064,(R Z5691 u106 106),Z2064,Z2064⟩,⟨Z3124,(R Z6748 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4552 u96 96) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1301 26),(R Z5237 u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2355,(R Z5776 u100 100),Z2355,Z2355⟩,⟨Z3357,Z6991,Z3357,Z3357⟩⟩,⟨⟨Z697,(R Z4765 u72 72),Z697,Z697⟩,⟨Z1496,(R Z5362 u126 126),Z1496,Z1496⟩,⟨(R u113 Z2622 113),Z5903,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3680,(R Z7195 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z948,(R (R (R Z4859 u72 72) u100 100) u102 102),Z948,Z948⟩,⟨(R Z1843 u44 44),(R Z5478 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 Z2899 118),(R Z6310 u34 34),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨(R Z3998 u72 72),(R Z7596 u34 34),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4352,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1179 u88 88),(R (R Z5139 u96 96) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2131 u106 106),(R (R (R Z5718 u96 96) u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3202 u54 54),Z6815,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4598 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1367,(R (R Z5261 u96 96) u106 106),Z1367,Z1367⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5794 u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3488,(R Z7042 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z718,(R Z4784 u72 72),Z718,Z718⟩,⟨(R u26 Z1518 26),(R (R Z5383 u102 102) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2671,Z6042,Z2671,Z2671⟩,⟨Z3733,(R Z7241 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z974,(R (R (R Z4875 u72 72) u102 102) u126 126),Z974,Z974⟩,⟨Z1933,Z5499,Z1933,Z1933⟩,⟨Z2965,Z6480,Z2965,Z2965⟩,⟨(R Z4032 u72 72),(R Z7651 u34 34),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4176,Z7717,(R u65 Z27 65)⟩,⟨Z1016,(R Z4898 u72 72),Z1016,Z1016⟩,⟨Z2022,(R Z5614 u100 100),Z2022,Z2022⟩,⟨(R u127 Z3061 127),(R Z6558 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z263,(R Z4468 u126 126),Z263,Z263⟩,⟨(R u24 Z1200 24),(R (R Z5177 u106 106) u126 126),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5743 u96 96),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3257 127),Z6868,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4668 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1405 26),(R (R Z5284 u102 102) u126 126),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u108 Z2491 108),(R (R Z5816 u102 102) u126 126),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3589,Z7117,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R Z4810 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5437,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 Z2783 118),Z6140,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3858,Z7321,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4232,(R Z7751 u34 34),(R u65 Z65 65)⟩,⟨Z1070,Z5075,Z1070,Z1070⟩,⟨Z2041,(R Z5660 u96 96),Z2041,Z2041⟩,⟨Z3106,Z6692,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z340 79),(R Z4524 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),(R Z5207 u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2342,(R (R (R Z5760 u100 100) u102 102) u126 126),Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R Z6936 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4720 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R Z5316 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R (R Z5849 u106 106) u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3654,Z7155,Z3654,Z3654⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4846 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1809,(R Z5462 u96 96),Z1809,Z1809⟩,⟨(R u127 Z2849 127),(R Z6219 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3881,Z7443,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4328 u96 96),Z7822,(R u65 Z129 65)⟩,⟨(R u118 Z1122 118),Z5099,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5701 u126 126),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z3140 63),(R (R Z6754 u34 34) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4560 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1305 26),Z5245,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2359,(R Z5780 u100 100),Z2359,Z2359⟩,⟨Z3375,(R Z6995 u34 34),Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4769 u72 72),Z705,Z705⟩,⟨(R u26 Z1501 26),(R Z5367 u96 96),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2633 113),Z5943,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3686,(R (R Z7217 u34 34) u82 82),Z3686,Z3686⟩⟩,⟨⟨Z952,(R (R Z4863 u72 72) u100 100),Z952,Z952⟩,⟨Z1893,Z5484,Z1893,Z1893⟩,⟨(R u49 Z2920 49),Z6407,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R (R Z4006 u72 72) u96 96),Z7617,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4360,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1184 24),(R Z5146 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2142,(R (R Z5722 u96 96) u102 102),Z2142,Z2142⟩,⟨(R u63 Z3234 63),Z6825,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4608 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,(R Z5266 u96 96),Z1375,Z1375⟩,⟨(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R Z5798 u102 102) u106 106),(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126)⟩,⟨Z3496,(R Z7047 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z722,(R (R Z4789 u72 72) u100 100),Z722,Z722⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5387 u102 102),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨Z2691,(R Z6063 u34 34),Z2691,Z2691⟩,⟨Z3756,(R (R Z7249 u34 34) u82 82),Z3756,Z3756⟩⟩,⟨⟨Z978,(R Z4880 u72 72),Z978,Z978⟩,⟨(R Z1948 u54 54),Z5506,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u26 Z2984 26),Z6500,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R Z4040 u72 72),Z7669,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4190,(R Z7734 u34 34),(R u65 Z31 65)⟩,⟨(R Z1021 u88 88),(R (R Z4902 u72 72) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2028,(R Z5623 u102 102),Z2028,Z2028⟩,⟨Z3071,(R Z6567 u34 34),Z3071,Z3071⟩⟩,⟨⟨Z281,(R Z4478 u102 102),Z281,Z281⟩,⟨(R u24 Z1208 24),(R Z5189 u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2300,(R Z5748 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z6894,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4680,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1428 76),(R Z5295 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u108 Z2498 108),(R Z5820 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3596,Z7127,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4828 u72 72) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5442 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),Z6159,(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126)⟩,⟨Z3862,Z7342,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4246,(R Z7758 u34 34),(R Z87 u82 82)⟩,⟨Z1075,(R Z5079 u102 102),Z1075,Z1075⟩,⟨Z2045,(R Z5668 u100 100),Z2045,Z2045⟩,⟨(R u108 Z3111 108),Z6716,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4534 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),(R Z5213 u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2347,(R (R Z5768 u100 100) u106 106),Z2347,Z2347⟩,⟨Z3317,Z6959,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,Z5323,Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z5857,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3663,(R Z7177 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4851 u72 72) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5467 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2859,Z6244,Z2859,Z2859⟩,⟨Z3886,Z7567,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z148,(R Z4336 u102 102),Z148,Z148⟩,⟨(R u24 Z1136 24),(R Z5118 u102 102),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2084,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2084,Z2084⟩,⟨(R u127 Z3165 127),(R Z6763 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4574 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1310 26),(R Z5251 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2363,(R Z5786 u100 100),Z2363,Z2363⟩,⟨Z3451,Z7002,Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z4774 u72 72) u100 100),Z710,Z710⟩,⟨(R u26 Z1506 26),(R (R Z5372 u96 96) u126 126),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2645,(R Z5992 u34 34),Z2645,Z2645⟩,⟨Z3701,(R Z7226 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z965,(R (R (R Z4867 u72 72) u100 100) u126 126),Z965,Z965⟩,⟨Z1912,(R Z5490 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2946 113),Z6416,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R (R Z4014 u72 72) u102 102),Z7639,(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4368 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1188 24),(R Z5153 u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5730 u96 96),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u63 Z3239 63),Z6832,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4628,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R (R Z5270 u100 100) u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3519,(R Z7058 u34 34),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z730 15),(R Z4795 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5391,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2699 u100 100) u114 114),Z6076,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3761,(R (R Z7254 u34 34) u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4884 u72 72) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1989,(R Z5589 u102 102),Z1989,Z1989⟩,⟨(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),(R Z6535 u34 34),(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126)⟩,⟨(R (R Z4048 u72 72) u126 126),Z7684,(R (R Z4048 u72 72) u126 126),(R (R Z4048 u72 72) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4148 u96 96),(R Z7691 u34 34),(R u65 Z20 65)⟩,⟨(R u24 Z987 24),(R Z4889 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2007,(R Z5603 u96 96),Z2007,Z2007⟩,⟨(R u63 Z3037 63),(R Z6543 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4440,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1193 24),(R Z5161 u102 102),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u108 Z2218 108),(R (R Z5735 u96 96) u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3250 127),(R Z6842 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4644,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1394,(R Z5275 u100 100),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3546,Z7100,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z741 15),(R Z4801 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5402 u106 106) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6118,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3793,(R Z7275 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4209 u96 96),(R Z7741 u34 34),(R u1 Z37 1)⟩,⟨Z1051,(R Z5062 u96 96),Z1051,Z1051⟩,⟨Z2033,Z5648,Z2033,Z2033⟩,⟨(R Z3094 u44 44),Z6620,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4504,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1277,(R Z5197 u96 96),Z1277,Z1277⟩,⟨Z2327,(R (R Z5753 u100 100) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3267 63),(R Z6906 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4700,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1447,Z5307,Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z5831 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R Z7133 u34 34),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R Z4835 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1770,(R (R Z5454 u96 96) u100 100),Z1770,Z1770⟩,⟨(R u63 Z2826 63),(R Z6182 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3873,(R Z7358 u34 34),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4306,Z7781,(R u65 Z115 65)⟩,⟨Z1082,Z5085,Z1082,Z1082⟩,⟨Z2050,(R Z5678 u102 102),Z2050,Z2050⟩,⟨(R u108 Z3116 108),Z6735,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4546 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1298 26),Z5220,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2352,(R (R (R Z5773 u100 100) u106 106) u126 126),Z2352,Z2352⟩,⟨Z3327,(R Z6982 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z694,(R (R Z4758 u72 72) u100 100),Z694,Z694⟩,⟨Z1493,(R Z5343 u102 102),Z1493,Z1493⟩,⟨(R u49 Z2598 49),Z5863,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3671,(R Z7191 u82 82),Z3671,Z3671⟩⟩,⟨⟨Z939,(R (R Z4856 u72 72) u96 96),Z939,Z939⟩,⟨Z1828,(R Z5473 u102 102),Z1828,Z1828⟩,⟨Z2891,Z6280,Z2891,Z2891⟩,⟨(R Z3986 u72 72),Z7584,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4346,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1174,Z5134,Z1174,Z1174⟩,⟨Z2125,(R (R Z5715 u96 96) u100 100),Z2125,Z2125⟩,⟨(R Z3199 u54 54),Z6778,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z459,(R Z4590 u102 102),Z459,Z459⟩,⟨Z1363,(R (R Z5258 u96 96) u100 100),Z1363,Z1363⟩,⟨Z2368,(R Z5791 u102 102),Z2368,Z2368⟩,⟨Z3460,Z7035,Z3460,Z3460⟩⟩,⟨⟨Z715,(R Z4781 u72 72),Z715,Z715⟩,⟨(R u26 Z1513 26),(R Z5380 u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2667,(R Z6034 u82 82),Z2667,Z2667⟩,⟨Z3719,(R Z7235 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4872 u72 72) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z6456 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4026 u72 72),(R Z7646 u34 34),(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4164 u106 106),Z7705,(R u65 Z24 65)⟩,⟨Z1004,(R (R Z4893 u72 72) u126 126),Z1004,Z1004⟩,⟨Z2015,(R (R Z5607 u96 96) u126 126),Z2015,Z2015⟩,⟨(R u127 Z3051 127),(R Z6553 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z260,Z4456,Z260,Z260⟩,⟨(R u24 Z1197 24),(R Z5173 u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2241,(R Z5740 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3254 127),Z6849,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4658 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1399,(R Z5281 u102 102),Z1399,Z1399⟩,⟨(R Z2477 u44 44),(R (R Z5813 u102 102) u126 126),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3574,(R Z7108 u34 34),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4806 u72 72) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R Z5432 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R Z6131 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3829,(R Z7289 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4220 u102 102),(R Z7747 u34 34),(R u1 Z43 1)⟩,⟨Z1058,Z5071,Z1058,Z1058⟩,⟨Z2037,(R (R Z5656 u96 96) u106 106),Z2037,Z2037⟩,⟨Z3099,Z6660,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4516 u96 96) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),Z5204,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R (R Z5757 u100 100) u102 102),Z2338,Z2338⟩,⟨(R u63 Z3271 63),(R Z6914 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4712,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R Z5312 u126 126),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z5843 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3644,Z7151,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4840 u72 72) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1789,(R Z5458 u96 96),Z1789,Z1789⟩,⟨(R u127 Z2841 127),(R (R Z6195 u34 34) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3878,Z7431,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,Z7804,(R u65 Z126 65)⟩,⟨Z1110,(R Z5093 u102 102),Z1110,Z1110⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5692 u106 106) u126 126),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3126 63),(R Z6749 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4554 u100 100) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1302 26),(R Z5238 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2356,(R Z5777 u100 100),Z2356,Z2356⟩,⟨Z3359,(R Z6992 u34 34),Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4766 u72 72),Z702,Z702⟩,⟨Z1497,(R (R Z5363 u96 96) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2623 113),Z5907,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3682,(R Z7199 u82 82),Z3682,Z3682⟩⟩,⟨⟨Z949,(R (R Z4860 u72 72) u100 100),Z949,Z949⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5479 u102 102),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z2902,(R Z6311 u34 34),Z2902,Z2902⟩,⟨(R Z4000 u72 72),Z7597,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4354,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1180 u88 88),(R (R Z5141 u96 96) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5719 u96 96) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3203 u54 54),Z6817,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4600 u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1369,(R Z5263 u96 96),Z1369,Z1369⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z5795 u102 102) u126 126),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3489,(R (R Z7043 u34 34) u82 82),Z3489,Z3489⟩⟩,⟨⟨Z719,(R Z4786 u72 72),Z719,Z719⟩,⟨(R u26 Z1519 26),(R Z5384 u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2678,Z6050,Z2678,Z2678⟩,⟨Z3735,(R Z7244 u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4876 u72 72) u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1939,Z5503,Z1939,Z1939⟩,⟨Z2977,Z6490,Z2977,Z2977⟩,⟨(R Z4034 u72 72),Z7653,(R Z4034 u72 72),(R Z4034 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4182,Z7722,(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4899 u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2024,(R Z5615 u100 100),Z2024,Z2024⟩,⟨(R u127 Z3062 127),(R Z6559 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z267,(R Z4470 u96 96),Z267,Z267⟩,⟨(R u24 Z1201 24),Z5179,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5745 u96 96),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3258 127),Z6882,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4672 u106 106) u126 126),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u26 Z1407 26),Z5290,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u108 Z2492 108),(R Z5817 u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3591,(R Z7118 u34 34),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R Z4811 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5439,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z6148,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,⟨Z3859,(R Z7333 u34 34),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4236,(R Z7753 u34 34),(R u65 Z66 65)⟩,⟨Z1071,Z5076,Z1071,Z1071⟩,⟨Z2042,(R Z5661 u96 96),Z2042,Z2042⟩,⟨(R u108 Z3107 108),Z6697,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4528 u96 96) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),Z5210,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2343,(R Z5762 u100 100),Z2343,Z2343⟩,⟨(R u127 Z3295 127),Z6937,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4724,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R Z5317 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R (R Z5851 u106 106) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3656,Z7157,Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4848 u72 72) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,(R (R Z5463 u96 96) u126 126),Z1810,Z1810⟩,⟨(R u127 Z2850 127),(R Z6220 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3882,(R Z7444 u34 34),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4330 u100 100),Z7827,(R u65 Z130 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5100,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5704 u126 126),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z3162 127),(R Z6757 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4564 u100 100) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1306 26),(R Z5247 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2360,(R Z5783 u100 100),Z2360,Z2360⟩,⟨Z3378,(R Z6997 u34 34),Z3378,Z3378⟩⟩,⟨⟨Z706,(R Z4771 u72 72),Z706,Z706⟩,⟨Z1503,(R Z5369 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2634 113),Z5987,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3690,(R Z7218 u82 82),Z3690,Z3690⟩⟩,⟨⟨Z960,(R (R Z4864 u72 72) u100 100),Z960,Z960⟩,⟨Z1896,Z5486,Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R Z6410 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R (R Z4008 u72 72) u96 96),Z7631,(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4362,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1185 24),(R (R Z5147 u96 96) u126 126),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2143,(R (R Z5723 u96 96) u102 102),Z2143,Z2143⟩,⟨(R u63 Z3235 63),Z6826,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4616 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,(R (R Z5267 u96 96) u126 126),Z1376,Z1376⟩,⟨Z2401,(R (R Z5799 u102 102) u106 106),Z2401,Z2401⟩,⟨Z3498,(R Z7049 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z723,(R (R Z4790 u72 72) u102 102),Z723,Z723⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5388 u102 102),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6064 u34 34),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3758,(R (R Z7250 u34 34) u82 82),Z3758,Z3758⟩⟩,⟨⟨Z979,(R Z4881 u72 72),Z979,Z979⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z5507 u126 126),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u126 126),Z6512,(R (R (R Z3012 u106 106) u114 114) u126 126),(R (R (R Z3012 u106 106) u114 114) u126 126)⟩,⟨(R Z4042 u72 72),Z7670,(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4194,(R Z7735 u34 34),(R u65 Z32 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4903 u72 72) u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,(R (R Z5624 u102 102) u126 126),Z2029,Z2029⟩,⟨Z3080,Z6588,Z3080,Z3080⟩⟩,⟨⟨Z290,(R Z4480 u102 102),Z290,Z290⟩,⟨Z1235,(R Z5191 u126 126),Z1235,Z1235⟩,⟨Z2312,(R (R Z5749 u96 96) u126 126),Z2312,Z2312⟩,⟨(R u127 Z3263 127),Z6897,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4684,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1429,(R Z5296 u106 106),Z1429,Z1429⟩,⟨Z2504,Z5823,Z2504,Z2504⟩,⟨Z3613,(R Z7128 u34 34),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4829 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z5443 u96 96),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),Z6160,(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126)⟩,⟨Z3863,Z7352,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,(R Z4252 u126 126),(R Z7763 u34 34),Z88⟩,⟨Z1076,(R Z5081 u106 106),Z1076,Z1076⟩,⟨Z2046,(R Z5669 u100 100),Z2046,Z2046⟩,⟨Z3112,Z6719,Z3112,Z3112⟩⟩,⟨⟨(R Z349 u72 72),(R Z4536 u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1294 26),(R Z5215 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2348,(R (R Z5769 u100 100) u106 106),Z2348,Z2348⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4752 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1483,Z5324,Z1483,Z1483⟩,⟨(R u49 Z2545 49),Z5858,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3665,(R (R Z7178 u34 34) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5469 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u24 Z2878 24),Z6246,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨(R Z3978 u72 72),(R Z7568 u34 34),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨Z154,Z4338,Z154,Z154⟩,⟨Z1155,Z5125,Z1155,Z1155⟩,⟨Z2104,(R (R Z5711 u96 96) u100 100),Z2104,Z2104⟩,⟨(R u127 Z3166 127),Z6767,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4576 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1312 26),Z5254,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2364,(R (R Z5787 u100 100) u126 126),Z2364,Z2364⟩,⟨Z3452,Z7009,Z3452,Z3452⟩⟩,⟨⟨Z711,(R (R Z4775 u72 72) u102 102),Z711,Z711⟩,⟨(R u26 Z1507 26),(R (R Z5373 u100 100) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2647,Z6016,Z2647,Z2647⟩,⟨Z3703,(R Z7227 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z966,(R (R Z4868 u72 72) u102 102),Z966,Z966⟩,⟨(R Z1918 u102 102),(R Z5491 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),Z6428,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R (R Z4016 u72 72) u102 102),Z7642,(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4426 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1189 24),(R Z5154 u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2210 u44 44),(R (R Z5731 u96 96) u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3241 63),Z6835,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4632,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,(R Z5271 u100 100),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3524,Z7095,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z731 15),(R Z4796 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5395,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z6088,Z2700,Z2700⟩,⟨Z3762,(R (R Z7256 u34 34) u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4885 u72 72) u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2001,(R (R Z5598 u96 96) u100 100),Z2001,Z2001⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),(R Z6538 u34 34),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126)⟩,⟨Z4130,Z7686,Z4130,Z4130⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30102 ok30102)

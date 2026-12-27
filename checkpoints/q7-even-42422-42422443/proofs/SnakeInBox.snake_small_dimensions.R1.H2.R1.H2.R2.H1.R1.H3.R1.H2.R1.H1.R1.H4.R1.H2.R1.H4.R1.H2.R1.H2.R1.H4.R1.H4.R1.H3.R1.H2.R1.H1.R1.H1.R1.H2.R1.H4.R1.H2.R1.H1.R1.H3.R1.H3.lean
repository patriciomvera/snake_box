import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 990883184466690086) (lf 57349)) (node (lf 31338833174565) (lf 9297978760649094119464) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480645) (lf 81371645861908) (lf 7315480645) (lf 7315480645)) (node (lf 1990771) (lf 74774576168968) (lf 1990771) (lf 1990771))) (node (node (lf 11342520455) (lf 1080959579020197934) (lf 7785480240) (lf 11342520455)) (node (lf 62125695688745) (lf 9150539919346505515054) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 105015708942384) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658419772) (lf 909804098328018956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87970662154376) (lf 8855193839290336739344) (lf 990895279094595644) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 1117005965339394126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 107764958265412) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 846758100785922068) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853200012) (lf 963865983540641816) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 516155) (lf 76972189581324) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 129755190820972) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293509) (lf 101162854842404) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 819744752043212816) (lf 990885382684540970) (lf 1204363)) (node (lf 57728186064937) (lf 9298086847040151207976) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523139655) (lf 122608700391460) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 76969035464716) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 927847087293972544) (lf 909824986633027634) (lf 11476885643)) (node (lf 133603213631667) (lf 864791190456238134) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960574963860) (lf 129749620613168) (lf 120960574963860) (lf 120960574963860)) (node (lf 1056863) (lf 882786895388770324) (lf 1056863) (lf 1056863))) (node (node (lf 14295408787) (lf 8855274904083629555728) (lf 8707854102468317904964) (lf 14295408787)) (node (lf 3825541145) (lf 9150566962934502342742) (lf 3825541145) (lf 3825541145)) (node (lf 1827035) (lf 108859436556358) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 81371645739028) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 1116994970222805016) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 945832893937762316) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943819) (lf 666607519426314248) (lf 16040943819) (lf 16040943819)) (node (lf 3293523) (lf 1062960569982205988) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9463472261) (lf 105564055535640) (lf 101162049536048) (lf 9463472261)) (node (lf 12550758539) (lf 1134999473396383784) (lf 12550758539) (lf 12550758539)) (node (lf 6510223377) (lf 14966128676) (lf 6510223377) (lf 6510223377)) (node (lf 8121147497) (lf 882782497342357516) (lf 8121147497) (lf 8121147497))) (node (node (lf 3154255887) (lf 116554675683395) (lf 7748515317645549535288) (lf 3154255887)) (node (lf 7852154917) (lf 1116994970223116346) (lf 7852154917) (lf 7852154917)) (node (lf 8120967255) (lf 122607492825138) (lf 8120967255) (lf 8120967255)) (node (lf 2023663) (lf 801722100888240148) (lf 2023663) (lf 2023663))) (node (node (lf 3825410057) (lf 8043735258429244735504) (lf 115455700910160) (lf 3825410057)) (node (lf 136352328261800) (lf 9298276037806919712880) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990887) (lf 120959097602128) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 91267250044964) (lf 3244331) (lf 3244331))) (node (node (lf 6509830161) (lf 1080980466318344216) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 860280997248581652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 747672311913824264) (lf 7584211047) (lf 7584211047)) (node (lf 3490145) (lf 801731996492890150) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 92369916264488) (lf 108859436351536) (lf 13355786375)) (node (lf 25841409253391) (lf 7600923345159537033262) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 1004413778718703654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 8117396131735627300876) (lf 16980599019) (lf 16980599019))) (node (node (lf 26939175837705) (lf 927820693310210064) (lf 101162855039032) (lf 26939175837705)) (node (lf 65424633258023) (lf 9150566950839874437184) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 105015977869372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8657969217) (lf 801722105317441556) (lf 8657969217) (lf 8657969217))) (node (node (lf 12684845205) (lf 9298239956233342550032) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 945830694914506760) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 115461539659858) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 7785021476) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 1135039055815114776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1605768) (lf 1004413777510744084) (lf 1605768) (lf 1605768)) (node (lf 62129856913457) (lf 6936804508817045258248) (lf 62129856913457) (lf 62129856913457)) (node (lf 3285391) (lf 8707691956389057855526) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3506557) (lf 846770192460939306) (lf 548869)) (node (lf 26940786663433) (lf 9150422822457658785832) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315480589) (lf 105014769303588) (lf 7315480589) (lf 7315480589)) (node (lf 111830139851395719213236274) (lf 6567707499954620760076) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11342585993) (lf 864791194952532022) (lf 828760195756130354) (lf 11342585993)) (node (lf 35737416572945) (lf 9150548926545760272430) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820693) (lf 107758515421232) (lf 6241820693) (lf 6241820693)) (node (lf 139105067180253) (lf 76973599227916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 6862972500923845558288) (lf 909834882237677636) (lf 5570453523)) (node (lf 3825655849) (lf 8043744303011894837332) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 1004413780866187334) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260681) (lf 882786896194338836) (lf 3260681) (lf 3260681))) (node (node (lf 270359) (lf 1116988373152940056) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 860285394758287372) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 630578717038575624) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260743) (lf 103361072824356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 954852740864573456) (lf 909824986230177840) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 9150539916047970631720) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998051014) (lf 111057050353700) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 909804095509135372) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 105559559266368) (lf 97863514849330) (lf 1155085)) (node (lf 1089973376620322978) (lf 8855364996966898057270) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5839151175) (lf 14966226992) (lf 5839151175) (lf 5839151175)) (node (lf 974943) (lf 945837291111481364) (lf 974943) (lf 974943))) (node (node (lf 3691192343) (lf 8043645186436697161744) (lf 1062957271984472132) (lf 3691192343)) (node (lf 66524816023593) (lf 9150666042126304673878) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095471648) (lf 945866985240674378) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195173) (lf 1062930883168501780) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 963875879145439256) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 76972794044428) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 828737101985251336) (lf 1941613) (lf 1941613)) (node (lf 3211609) (lf 6979977252) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221601413) (lf 10939531288) (lf 103361072824368) (lf 13221601413)) (node (lf 12684976269) (lf 7084369475098456277038) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 12818743332) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 76972793659404) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956871) (lf 119857706958938) (lf 882806689819557944) (lf 9731956871)) (node (lf 7852236857) (lf 8855365002464456196160) (lf 7852236857) (lf 7852236857)) (node (lf 6510256153) (lf 105015709139000) (lf 6510256153) (lf 6510256153)) (node (lf 1958079) (lf 891794094777827348) (lf 1958079) (lf 1958079))) (node (node (lf 3959644171) (lf 9298113855443775946768) (lf 129749620686928) (lf 3959644171)) (node (lf 67623924949035) (lf 105012487553032) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 14966128720) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 93463857414180) (lf 3457327) (lf 3457327))) (node (node (lf 12953329809) (lf 117654187327512) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504384708614) (lf 860285395295158292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 74772159791112) (lf 16175194347) (lf 16175194347)) (node (lf 3195235) (lf 909818389160394790) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 1134999476013858856) (lf 1062960569982206000) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 864786792409727022) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 91266445205542) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315707) (lf 846753702739410956) (lf 16846315707) (lf 16846315707))) (node (node (lf 82209907356971112272592904) (lf 79171279847440) (lf 990893080876646456) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 1135012667535917120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 909834883244310596) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050817) (lf 828743700665794580) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805747853) (lf 864783491727163416) (lf 10805747853) (lf 10805747853)) (node (lf 8389140541) (lf 1004423672310235144) (lf 8389140541) (lf 8389140541)) (node (lf 15839568068) (lf 120953259155548) (lf 15839568068) (lf 15839568068)) (node (lf 3522875) (lf 909824986230177828) (lf 3522875) (lf 3522875))) (node (node (lf 127005338443943) (lf 7084333443002902364200) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439435) (lf 945860935041040404) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454063665) (lf 846751502105542664) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506545) (lf 846767997195878438) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 801734197529428010) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 8043645199630836695080) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628113) (lf 105015306240036) (lf 7315628113) (lf 7315628113)) (node (lf 16309182643) (lf 7305577262904345001996) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 1116992774085738550) (lf 882803388868755506) (lf 5033271307)) (node (lf 11216124835161333678120) (lf 9150566940944269787182) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 51132995510293) (lf 122609103093808) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127525053) (lf 1062926485121990668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161191059) (lf 783705506442493968) (lf 909834884653596740) (lf 14161191059)) (node (lf 35737953558553) (lf 981901273442500692) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 1004418178912763974) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 882786898610257940) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 100062001020952) (lf 221199) (lf 221199)) (node (lf 96716463925156082222497824) (lf 882782499154460684) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 630578722407284744) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 107757508788260) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483101701) (lf 107212048171024) (lf 97864319909936) (lf 2483101701)) (node (lf 12349415560) (lf 9150548923247225389096) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092016033906830) (lf 115461539381284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 1062926485121433612) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940491) (lf 1135012670153392192) (lf 1062947375842918450) (lf 9731940491)) (node (lf 4094107699) (lf 9150666024534118629430) (lf 4094107699) (lf 4094107699)) (node (lf 1108007568553951430) (lf 891810589130145842) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 81371645378580) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 9298023783451228373008) (lf 111057654382666) (lf 12282159251)) (node (lf 136902151184567) (lf 1117012562409160794) (lf 136902151184567) (lf 136902151184567)) (node (lf 843843) (lf 122609103339594) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 801731996492808228) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 1116998268757737496) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 105012756643852) (lf 1614019) (lf 1614019)) (node (lf 16175177963) (lf 74772159692808) (lf 16175177963) (lf 16175177963)) (node (lf 3391835) (lf 115456506216484) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 783718705078321192) (lf 107757508788272) (lf 1543577607)) (node (lf 12617859212) (lf 9297978763947629002798) (lf 12617859212) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 122606686961702) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712122552) (lf 801717704855011340) (lf 16712122552) (lf 16712122552))) (node (node (lf 13892706443) (lf 138549404860512) (lf 8117477220718175928376) (lf 13892706443)) (node (lf 4093943829) (lf 8855392024062220468288) (lf 4093943829) (lf 4093943829)) (node (lf 1549291054145634328) (lf 122607895380024) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067577) (lf 1062930883168043028) (lf 8658067577) (lf 8658067577))) (node (node (lf 1532059) (lf 981863890047156240) (lf 1062964968028962898) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 860285394489851912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 14966227024) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 103358119936036) (lf 3326257) (lf 3326257))) (node (node (lf 417827) (lf 119853210615832) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 1004406080929234964) (lf 15503909063) (lf 15503909063)) (node (lf 16040943823) (lf 74774575710216) (lf 16040943823) (lf 16040943823)) (node (lf 3342691) (lf 91267250126886) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13745036271621) (lf 927837191689322542) (lf 6979977264) (lf 13745036271621)) (node (lf 131403384938639) (lf 7822347324439237607470) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 122606687518758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084829) (lf 882782499758440460) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 82209907429036952849055752) (lf 6420223621556246741008) (lf 882808886426894396) (lf 82209907429036952849055752)) (node (lf 135802102669491) (lf 8043735292514105196622) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 1004418178778546244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1157563659344281792) (lf 8707691946493453205524) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14832607393) (lf 1080956277062172696) (lf 14832607393) (lf 14832607393)) (node (lf 1548475) (lf 1062954524547579912) (lf 1548475) (lf 1548475)) (node (lf 7047274567) (lf 120959097798748) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 1062947375842476068) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 783718700582027304) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 990873288258060308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991730552880) (lf 882780299124572168) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3195253) (lf 882796794214907942) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335429) (lf 89619861536784) (lf 7453367404769078444074) (lf 1335429)) (node (lf 31338833158153) (lf 9298023796645367906344) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241689613) (lf 105015977410596) (lf 6241689613) (lf 6241689613)) (node (lf 8121131093) (lf 666609717644263436) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476770955) (lf 102265520914490) (lf 882803391284674610) (lf 11476770955)) (node (lf 3691405331) (lf 1135002771931267118) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 120959097602096) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513899808129212) (lf 81367081975828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 107759924805700) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1135023662652194900) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 108858631249990) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 909808496374530068) (lf 3277077) (lf 3277077))) (node (node (lf 778255) (lf 864793387331960856) (lf 778255) (lf 778255)) (node (lf 96718788228421268019740704) (lf 909804096918732812) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 6567707497755597504520) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 107759924707364) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 92369915805720) (lf 909828284765110320) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 9150566937645734903848) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 120952655151140) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 747674510937079820) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155205) (lf 1080977171206242382) (lf 8707709980683172020280) (lf 1155205)) (node (lf 4094058533) (lf 9150449853951027707962) (lf 4094058533) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 945860937054306354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 747678907372978196) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 8855364976076177129488) (lf 8707854105766852788298) (lf 14429905047)) (node (lf 1116998273120780456) (lf 9298276025712291807322) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990885) (lf 111063493148746) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 909818389160312868) (lf 3309863) (lf 3309863))) (node (node (lf 2214797329) (lf 1080977167783411736) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 81370236092436) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 747672308155727880) (lf 16980484325) (lf 16980484325)) (node (lf 3375457) (lf 129749620686884) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79187223900077411688054791) (lf 864783498371137576) (lf 107759924707376) (lf 79187223900077411688054791)) (node (lf 129754989936780) (lf 837765194645454894) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211795902611) (lf 1004406082137194534) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615707) (lf 801717707270930444) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 783705503086870544) (lf 945857082321141816) (lf 7600842263877932630150)) (node (lf 11363716799950966112292) (lf 9150548936441364922432) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1794139) (lf 909830485197799484) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 7231925398996240449556) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1080943082923098128) (lf 1062970466124005468) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1004411577682149384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 115455701016658) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 5369102372) (lf 3359031) (lf 3359031))) (node (node (lf 10773348921001831055364) (lf 131948912312344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1622212) (lf 891794096455729172) (lf 1622212) (lf 1622212)) (node (lf 16040714415) (lf 7748434226463977652232) (lf 16040714415) (lf 16040714415)) (node (lf 3260777) (lf 801731998506172454) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9740061028098951421958) (lf 95663954444323) (lf 115456506216496) (lf 9740061028098951421958)) (node (lf 1071961176664227982) (lf 9298086850338686091310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 122606955659306) (lf 7852433491) (lf 7852433491)) (node (lf 68727329366077) (lf 909804095912099852) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 7822176171160722800656) (lf 945859281344397372) (lf 720655664502898824)) (node (lf 135801968418983) (lf 8855401038958056620110) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 107759119622212) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 7453331363877431509012) (lf 3219847) (lf 3219847))) (node (node (lf 14832607373) (lf 837765192095219736) (lf 14832607373) (lf 14832607373)) (node (lf 16980123837) (lf 860268902083624972) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 129757338239080) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 101160438923300) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 7084369471799921393704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241787979) (lf 122605479460884) (lf 6241787979) (lf 6241787979)) (node (lf 16175186156) (lf 74773770665992) (lf 16175186156) (lf 16175186156)) (node (lf 3375481) (lf 91266445082662) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 1062940778773151782) (lf 90117)) (node (lf 22542605918217) (lf 7084387486198430908456) (lf 22542605918217) (lf 22542605918217)) (node (lf 5033730061) (lf 122605479559188) (lf 5033730061) (lf 5033730061)) (node (lf 7852679251) (lf 1062924286635638792) (lf 7852679251) (lf 7852679251))) (node (node (lf 92918464454789) (lf 1116988376039227438) (lf 129750157590576) (lf 92918464454789)) (node (lf 35737416622097) (lf 9298113871936450363438) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 105015977410608) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 990868890010124300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 9150341744470226436112) (lf 990895279899902012) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1135020364117311566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 107759924928580) (lf 68725718605909) (lf 68725718605909)) (node (lf 3457287) (lf 8707709960891962720276) (lf 3457287) (lf 3457287))) (node (node (lf 990895282450497676) (lf 981880382318559256) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 516151) (lf 122604942032908) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 129750157590623) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 882808885621522468) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 837759150552727568) (lf 828760191729549360) (lf 1335435)) (node (lf 57727649128457) (lf 7896161319033439420456) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 108864469516324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 801717702841630732) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 963875884313002048) (lf 909824989048946738) (lf 13624369291)) (node (lf 133602945163411) (lf 8855301946572114755638) (lf 133602945163411) (lf 133602945163411)) (node (lf 117112082825364) (lf 129757338239024) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007735) (lf 891794094777729044) (lf 1007735) (lf 1007735))) (node (node (lf 14295408773) (lf 7600923328666862616592) (lf 990899677946413124) (lf 14295408773)) (node (lf 8120639529) (lf 1080981565830070358) (lf 8120639529) (lf 8120639529)) (node (lf 1827031) (lf 122608835002438) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 945837293393559572) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 1135009369000722456) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 1004418175020449804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 747672307484622856) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 111058459639844) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10000343173) (lf 107215269134360) (lf 1062950674377408560) (lf 10000343173)) (node (lf 15772115115) (lf 9150666016837537234984) (lf 15772115115) (lf 15772115115)) (node (lf 7583965201) (lf 129755190755364) (lf 7583965201) (lf 7583965201)) (node (lf 8121131113) (lf 909804095509233676) (lf 8121131113) (lf 8121131113))) (node (node (lf 5301739535) (lf 117658683703382) (lf 8117450199120411656248) (lf 5301739535)) (node (lf 7852154901) (lf 1135009369001033786) (lf 7852154901) (lf 7852154901)) (node (lf 6510272537) (lf 1004406083345154104) (lf 6510272537) (lf 6510272537)) (node (lf 2023647) (lf 828743699055116308) (lf 2023647) (lf 2023647))) (node (node (lf 84626873552489231146975240) (lf 954842292282884112) (lf 120953259130960) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 860268901815189512) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 120952655151184) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 828755793682972708) (lf 3309867) (lf 3309867))) (node (node (lf 6510092321) (lf 1117009263874179096) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 1004396185324437524) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 747672312719130632) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 828753594659766310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 92365419733032) (lf 111056043720752) (lf 11208351879)) (node (lf 61026049810471) (lf 7822284274044454305838) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 122606687223846) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 828739304229896204) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361882121) (lf 954842291477086224) (lf 8707809059874974351416) (lf 44531361882121)) (node (lf 65424633258007) (lf 9298140903429819285568) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 122608163913788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657838145) (lf 6936804515414115024916) (lf 8657838145) (lf 8657838145))) (node (node (lf 12684845197) (lf 9298275985030361579536) (lf 12684845197) (lf 12684845197)) (node (lf 4362575931) (lf 1004418174752014344) (lf 4362575931) (lf 4362575931)) (node (lf 7852564517) (lf 115456506323026) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 828760191729549348) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 1135043453861691416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 105013293219860) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 828737103596027912) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375473) (lf 828753598686363686) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 90119) (lf 3539325) (lf 93463857463338) (lf 90119)) (node (lf 57727649128487) (lf 7600923341861002149928) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787973) (lf 122606955348004) (lf 6241787973) (lf 6241787973)) (node (lf 16577880275) (lf 6789068428839538032652) (lf 16577880275) (lf 16577880275))) (node (node (lf 756683911430455428) (lf 927841589735833654) (lf 846774591849726002) (lf 756683911430455428)) (node (lf 62126769446953) (lf 9298122879135705120814) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852433477) (lf 122608700391472) (lf 7852433477) (lf 7852433477)) (node (lf 139105067180221) (lf 990868890815528972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 8117477227315245695044) (lf 10134659219)) (node (lf 3825655833) (lf 963886874932985940) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 122608834707526) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 7748515297854340235284) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 1135002771930857496) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 801717705861644300) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 6567671468958578475016) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293511) (lf 1062952873400696868) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 963859940119330832) (lf 97861903990832) (lf 1089541)) (node (lf 12349415590) (lf 9298113868637915480104) (lf 12349415590) (lf 12349415590)) (node (lf 999912930287337614) (lf 122609103093796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 76971182948364) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957195) (lf 107215269396544) (lf 97864320155698) (lf 1140957195)) (node (lf 1089971177395601554) (lf 954863183003811894) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7986667591) (lf 860288695843356722) (lf 7986667591) (lf 7986667591)) (node (lf 909407) (lf 990873288056274964) (lf 909407) (lf 909407))) (node (node (lf 5838675991) (lf 864770299735310352) (lf 108859436433478) (lf 5838675991)) (node (lf 66524816023577) (lf 9298239994716249522262) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 1004418179181199434) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 81371645935636) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 981890277923356696) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 122604942589964) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 846751500763168776) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277145) (lf 129749620490276) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 131952334995480) (lf 1062952873400696880) (lf 13221666949)) (node (lf 15906349227) (lf 819750796135940142) (lf 15906349227) (lf 15906349227)) (node (lf 50033618214931) (lf 7785406500) (lf 50033618214931) (lf 50033618214931)) (node (lf 17181909238) (lf 1062926485121531916) (lf 17181909238) (lf 17181909238))) (node (node (lf 11745239183) (lf 1080983768276009050) (lf 891813886658396216) (lf 11745239183)) (node (lf 3825508373) (lf 9150512907644345892928) (lf 3825508373) (lf 3825508373)) (node (lf 8120868889) (lf 945860937456959544) (lf 8120868889) (lf 8120868889)) (node (lf 1827007) (lf 81369229557780) (lf 1827007) (lf 1827007))) (node (node (lf 6107389979) (lf 963849491537641488) (lf 7785480272) (lf 6107389979)) (node (lf 67623924883483) (lf 122604673597448) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 129749620613200) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 1062942977795899428) (lf 3506479) (lf 3506479))) (node (node (lf 303139) (lf 1080981565829988376) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 1004400583371014164) (lf 14430101703) (lf 14430101703)) (node (lf 16175194343) (lf 990866690986606600) (lf 16175194343) (lf 16175194343)) (node (lf 3228003) (lf 91264834207782) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 819750800632234030) (lf 111058459639856) (lf 13356032135)) (node (lf 96218744414351) (lf 8855301942174068244526) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 122606687420454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250203) (lf 7453367388276404027404) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907429028706310520840) (lf 1080943082922508304) (lf 1062950674377801784) (lf 82209907429028706310520840)) (node (lf 93696104730989123407757334) (lf 9150666030031676768320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1004413780731969604) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018097) (lf 7748461254658811691028) (lf 17249018097) (lf 17249018097))) (node (node (lf 12684894357) (lf 954855485616750616) (lf 12684894357) (lf 12684894357)) (node (lf 12953559227) (lf 105012488110088) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 122610311299164) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 97861903990820) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 7822203205952626606120) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314768011) (lf 945837291984273428) (lf 129207314768011) (lf 129207314768011)) (node (lf 111225898279995991999184976) (lf 846751503716155400) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539313) (lf 882796791798988838) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 828755797709619242) (lf 1106053)) (node (lf 31339370061861) (lf 864783493874843688) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241787917) (lf 122607492284452) (lf 6241787917) (lf 6241787917)) (node (lf 1126035163082014898) (lf 7453151215494289850380) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5033517067) (lf 1135007172595253302) (lf 8117450195821876772914) (lf 5033517067)) (node (lf 11216124826914795094032) (lf 9298140893534214635566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135043605) (lf 5369225264) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606910172) (lf 76973599424524) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 990899676335702084) (lf 12013723795)) (node (lf 66524816023607) (lf 9298140914424935563348) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353237) (lf 990900776048754758) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 891794097865015316) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 1080963973643681816) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241712) (lf 1004410478438940684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742795) (lf 666607514057605128) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 990899676335603748) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 1080953530431176720) (lf 846777889042399280) (lf 4630585349)) (node (lf 1400875) (lf 9298122875837170237480) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 115455096930340) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 76973598867468) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155211) (lf 981897979403911246) (lf 97864320352306) (lf 1155211)) (node (lf 3825623077) (lf 8043645209526441345082) (lf 3825623077) (lf 3825623077)) (node (lf 999917328870719638) (lf 1004411580500721714) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 747678905225494548) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 7822347307946563190800) (lf 1062960569982255178) (lf 14429642899)) (node (lf 136901614297257) (lf 1135026961187078234) (lf 136901614297257) (lf 136901614297257)) (node (lf 106994141370981130044981282) (lf 1062960575552520266) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 828753594659684388) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 1135012667535654936) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 76973599350796) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 74773770305544) (lf 16980484331) (lf 16980484331)) (node (lf 3473755) (lf 120953259130916) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 819747502097350696) (lf 990899676335603760) (lf 2617319431)) (node (lf 15839232170) (lf 7084387489496965791790) (lf 15839232170) (lf 15839232170)) (node (lf 102158438020455122562727954) (lf 860285396503117862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200477880) (lf 8117369110137863028748) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11745222791) (lf 1117024659922944112) (lf 909828286778523704) (lf 11745222791)) (node (lf 7852236837) (lf 9150539929242110165056) (lf 7852236837) (lf 7852236837)) (node (lf 1549304248285167640) (lf 105015709433912) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658067569) (lf 81371645476884) (lf 8658067569) (lf 8658067569))) (node (node (lf 1794203) (lf 8855419019271705673744) (lf 1062964968565866578) (lf 1794203)) (node (lf 103916399648939) (lf 860288693024784392) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 990907373118521426) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 107756703318052) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 1080983764853276696) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 882810540257738772) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 6936777487219280986120) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 6789203551122010554406) (lf 3178857) (lf 3178857)))) (node (node (node (lf 22541666230281) (lf 954858789453594670) (lf 129749620490288) (lf 22541666230281)) (node (lf 855780147877691534) (lf 927837187193028654) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 860285396771553322) (lf 1744981) (lf 1744981)) (node (lf 68727732019293) (lf 8707745985290935238668) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 79724190736521) (lf 6862945479326081286160) (lf 882808888842813500) (lf 79724190736521)) (node (lf 101717107859607) (lf 954876377143345230) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 990899676537126980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 828743703081713684) (lf 3162371) (lf 3162371))) (node (node (lf 12684796045) (lf 1116985074618007576) (lf 12684796045) (lf 12684796045)) (node (lf 16980091067) (lf 105012488208392) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 120954064461916) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 97864319909924) (lf 3473729) (lf 3473729))) (node (node (lf 6715398561535624495238) (lf 8855220874082240544808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 1004423673115541524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279994892218925104) (lf 882780301540491272) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277173) (lf 909818391173873702) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 107212047581200) (lf 882798990822244394) (lf 1138823)) (node (lf 57728185999397) (lf 927833888658145320) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315431437) (lf 122608163455012) (lf 7315431437) (lf 7315431437)) (node (lf 8389566565) (lf 8707529812508821061644) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624254603) (lf 1080966176089964602) (lf 891810588123512882) (lf 13624254603)) (node (lf 3959840787) (lf 9150666020136072118318) (lf 3959840787) (lf 3959840787)) (node (lf 121510330671253) (lf 120952655151152) (lf 121510330671253) (lf 121510330671253)) (node (lf 1139548160517701820) (lf 801722100888141844) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1220629) (lf 8855256889685120040976) (lf 8117513256112264724548) (lf 1220629)) (node (lf 4362543145) (lf 9150666041026793046100) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 122608834904134) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 990873288056635412) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 954865381221548056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557171361) (lf 1004413776973873164) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 6789068426640514777096) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 1062958370958917668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 95668450738200) (lf 101160438923312) (lf 2483200005)) (node (lf 12550791339) (lf 9298140890235679752232) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 122610311200804) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577650871) (lf 7231889365801174908940) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 1135020366734786638) (lf 846777892800528440) (lf 1171471)) (node (lf 4094058517) (lf 8855364999165921312826) (lf 4094058517) (lf 4094058517)) (node (lf 6510272597) (lf 105015306682418) (lf 6510272597) (lf 6510272597)) (node (lf 2056431) (lf 8707610881700160389140) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 9150512881256066826256) (lf 1062960569982451786) (lf 963870385950048390)) (node (lf 136352328261814) (lf 1117024657037197408) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876163) (lf 111058459811914) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 91264834125860) (lf 3326247) (lf 3326247))) (node (node (lf 4362346521) (lf 1117005965339246616) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565910645915652) (lf 122605478903828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 6567788562548890320904) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408225) (lf 7785480228) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 864783491928686632) (lf 108857020432432) (lf 9597689991)) (node (lf 15839232140) (lf 8855274920576303972398) (lf 15839232140) (lf 15839232140)) (node (lf 133605361361107) (lf 882796792805621798) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389615675) (lf 7231952416195958210572) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 819734300642705424) (lf 990893079265935416) (lf 1187857)) (node (lf 11363716799950966112276) (lf 9298122889031309770816) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 103360469008444) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 801722102901522452) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 1116971880478933008) (lf 129750157590632) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1004413776705437704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 122609640210514) (lf 7852630117) (lf 7852630117)) (node (lf 3408183) (lf 120952453464100) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 136347495694360) (lf 1368103) (lf 1368103)) (node (lf 13289160840) (lf 1004411578487455764) (lf 13289160840) (lf 13289160840)) (node (lf 8855513644349823500462) (lf 801715507442368520) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309929) (lf 801732000116785190) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740061028098951421956) (lf 95668451147822) (lf 1062970465587003440) (lf 9740061028098951421956)) (node (lf 8781505959233624260750) (lf 7896161322331974303790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933397) (lf 105014769909802) (lf 5704933397) (lf 5704933397)) (node (lf 68727329235005) (lf 8117477196528920117260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 79724123619464) (lf 7895963147455695224848) (lf 103361072988220) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 9150548944137946316878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 122608700686404) (lf 53332555817045) (lf 53332555817045)) (node (lf 3285391) (lf 846758099175309332) (lf 3285391) (lf 3285391))) (node (node (lf 846764701211852940) (lf 864786790262095896) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980123837) (lf 666609717040283660) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 12818743400) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 990893079265738788) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 819747497601056808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529803) (lf 1062930883168428052) (lf 7315529803) (lf 7315529803)) (node (lf 140753663541484) (lf 74774575972360) (lf 140753663541484) (lf 140753663541484)) (node (lf 3424633) (lf 1062940778772955174) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 91267250585638) (lf 155653)) (node (lf 57727112241189) (lf 837761896110571560) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628107) (lf 105014500835364) (lf 7315628107) (lf 7315628107)) (node (lf 7852679219) (lf 666609713080860684) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731907717) (lf 1135002774548742190) (lf 6936804531906789441586) (lf 9731907717)) (node (lf 62126769446959) (lf 963865984212058158) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820741) (lf 103360468844592) (lf 6241820741) (lf 6241820741)) (node (lf 114852675792889672121417788) (lf 76972793921548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422724115) (lf 9297915697060171284496) (lf 1062952873401057340) (lf 3422724115)) (node (lf 1515577) (lf 9150666037728258162766) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 122608700784708) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 846758101591228436) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853150860) (lf 95663954444312) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 516143) (lf 1004393985764278284) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 129757338304620) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162439) (lf 103359462211620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 864780748316999696) (lf 846774590507466800) (lf 1335443)) (node (lf 57728185999369) (lf 954855486422417448) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 122608834625572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 828739301008506892) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 981890282822516800) (lf 945853783786258482) (lf 13624500363)) (node (lf 133603213598867) (lf 9150449851752004452406) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960574849172) (lf 12818743344) (lf 120960574849172) (lf 120960574849172)) (node (lf 1007727) (lf 909808493555646484) (lf 1007727) (lf 1007727))) (node (node (lf 116558232961156) (lf 7822284257551779889168) (lf 1062957271447568452) (lf 116558232961156)) (node (lf 8120639513) (lf 1117010363385905238) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 111063492853834) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 990873288862040084) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 927847081589604376) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151776) (lf 990868890211549196) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 74770012209160) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 115454224498724) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 117658683621400) (lf 101162854842416) (lf 13221568645)) (node (lf 15771984011) (lf 9298239969427482083368) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192721) (lf 129749620613156) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131065) (lf 76971183046668) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301985295) (lf 1080981569252753494) (lf 882806689014251576) (lf 5301985295)) (node (lf 4094107685) (lf 9298276008120105762874) (lf 4094107685) (lf 4094107685)) (node (lf 8120885273) (lf 891817741928415288) (lf 8120885273) (lf 8120885273)) (node (lf 2023615) (lf 846758097833033748) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 8855391997673941401616) (lf 1062970465587003472) (lf 1269787)) (node (lf 33539064487979) (lf 666607518017028104) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 122610311200848) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 846770192460890148) (lf 3326251) (lf 3326251))) (node (node (lf 1319057) (lf 1135023662652096536) (lf 1319057) (lf 1319057)) (node (lf 12027736550504854511682) (lf 105013292957716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 801715503818473480) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 846767993437683750) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 1080956280485314600) (lf 990902974870536240) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 7896071250339426730030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092909203) (lf 1004418176765280294) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 8707691942095406694412) (lf 16980598971) (lf 16980598971))) (node (node (lf 44533509398541) (lf 963849490866044944) (lf 945857084602859576) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 1080969471202164800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 891820484734795844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050873) (lf 7231952420594004721684) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832328845) (lf 783718697226534936) (lf 14832328845) (lf 14832328845)) (node (lf 68723839311931) (lf 990896930509520904) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 122609640308818) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 846774590507466788) (lf 3391803) (lf 3391803))) (node (node (lf 100617059377319) (lf 6715398561528040243240) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107553867) (lf 81370236452884) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 828737105206640648) (lf 62129722695729) (lf 62129722695729)) (node (lf 3457393) (lf 846767994779959334) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155655) (lf 3359103) (lf 6789203553321033809962) (lf 155655)) (node (lf 31338833174537) (lf 7822284270745919422504) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529797) (lf 12818186276) (lf 7315529797) (lf 7315529797)) (node (lf 16577880243) (lf 6936642381429482881036) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 100066497658934) (lf 8117414167024857743410) (lf 1138699)) (node (lf 62125695639569) (lf 981880382721572910) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704818709) (lf 122608834625584) (lf 5704818709) (lf 5704818709)) (node (lf 141304224653533) (lf 8707854071681992327180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 7822203192758487072784) (lf 909834883848290372) (lf 10403094675)) (node (lf 8120639543) (lf 8855401042256591503444) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 945864786217418822) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 882786897804951572) (lf 3326217) (lf 3326217))) (node (node (lf 778273) (lf 864791188308672536) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 846753702135431180) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 6789032397843495747592) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342663) (lf 103361878130724) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 981874338628845584) (lf 990889780730806320) (lf 872488965)) (node (lf 11342758024) (lf 963862685677174824) (lf 11342758024) (lf 11342758024)) (node (lf 1071978770998050958) (lf 6375997476) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130791) (lf 990868890009763852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957189) (lf 1080969474624847936) (lf 990889781536456754) (lf 1140957189)) (node (lf 1089973376418857106) (lf 981884780768084022) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038389123694614) (lf 882810542271004722) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457138689183988937637950) (lf 81370840072212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 8855301925681393827856) (lf 1062958371496099910) (lf 3691175955)) (node (lf 66524279021593) (lf 9298276023513268551766) (lf 66524279021593) (lf 66524279021593)) (node (lf 876647) (lf 1004423676739420234) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 1062930883705405460) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 105559559241752) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 1062926485121916940) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 882780298319003656) (lf 8389533805) (lf 8389533805)) (node (lf 3293529) (lf 7785283620) (lf 3293529) (lf 3293529)))) (node (node (node (lf 882786900221427845) (lf 136350381572120) (lf 103361878130736) (lf 882786900221427845)) (node (lf 15906201741) (lf 8855256906177794457646) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222141603906) (lf 14966226980) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200477880) (lf 76973598965772) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892722831) (lf 131952334995552) (lf 8707755016679445807160) (lf 13892722831)) (node (lf 7852204069) (lf 7896161332227578953792) (lf 7852204069) (lf 7852204069)) (node (lf 8120967193) (lf 105015709335608) (lf 8120967193) (lf 8120967193)) (node (lf 9445859000902036996286) (lf 990873288056373268) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269907) (lf 8855401004873196158992) (lf 129750157590608) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 1004393985495842824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990819) (lf 129757338239056) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 97859890708516) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 1117010363385823256) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 860288693830090772) (lf 15503843527) (lf 15503843527)) (node (lf 16175194319) (lf 74773770403848) (lf 16175194319) (lf 16175194319)) (node (lf 3260771) (lf 91266444820518) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 837765199141748782) (lf 115454224498736) (lf 1122313)) (node (lf 131403384971431) (lf 9150449847353957941294) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1062972118746890278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 882782498147827724) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849072140) (lf 1116971880478343184) (lf 1062950674914705464) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 9298239982621621616704) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 122608700489796) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 8117396136133673811988) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684894349) (lf 963862685005709336) (lf 12684894349) (lf 12684894349)) (node (lf 12953559227) (lf 74773770788872) (lf 12953559227) (lf 12953559227)) (node (lf 7449944167) (lf 1062970465587028060) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 990889780730806308) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 7895990182247599030312) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173398212802) (lf 1004418175557320724) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225344864161882050265136) (lf 8707709954294892953608) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3539315) (lf 882796793409601574) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 846770193803214890) (lf 1138821)) (node (lf 26940786647049) (lf 8855301938875533361192) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529741) (lf 105015708942372) (lf 7315529741) (lf 7315529741)) (node (lf 8389566579) (lf 666609716033650700) (lf 8389566579) (lf 8389566579))) (node (node (lf 9597722763) (lf 864793393975787578) (lf 882803390479368242) (lf 9597722763)) (node (lf 1466419) (lf 1080959575597514798) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 12818448432) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153060609606910140) (lf 1062926485658894348) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013756563) (lf 9150368766067990708240) (lf 107759119499332) (lf 12013756563)) (node (lf 31339772715033) (lf 1080980466318442580) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297944788) (lf 1004423676470984774) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178773) (lf 909808495569223700) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 1116992771199516696) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 891789698409218060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 6124985639985762959368) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 107759119400996) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 1116982327450206224) (lf 882806686598234160) (lf 1409392645)) (node (lf 32438747488267) (lf 981877084186689576) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965263) (lf 122609640030244) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 747674507178983436) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940485) (lf 113260637192270) (lf 1062947376379822130) (lf 9731940485)) (node (lf 3825623061) (lf 864793389479493690) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553951382) (lf 909832140035276850) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 6936723450620822208532) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 7896134284241535614992) (lf 111058459689034) (lf 12282159239)) (node (lf 136902151184553) (lf 9150666044325327929434) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 1062960569982378058) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 846767993437601828) (lf 3211559) (lf 3211559))) (node (node (lf 1826959) (lf 963883575726948376) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 122604942688268) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 1062924286098178056) (lf 16175177957) (lf 16175177957)) (node (lf 3490139) (lf 1062970465587003428) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 837761900606865448) (lf 107759119401008) (lf 4764803079)) (node (lf 15839084684) (lf 7822257252446690033710) (lf 15839084684) (lf 15839084684)) (node (lf 120410953392339) (lf 1004400584578973734) (lf 120410953392339) (lf 120410953392339)) (node (lf 17181909176) (lf 801717706465624076) (lf 17181909176) (lf 17181909176))) (node (node (lf 13892706439) (lf 1135039058432458864) (lf 8707773031077955321912) (lf 13892706439)) (node (lf 7852236821) (lf 963875879816708160) (lf 7852236821) (lf 7852236821)) (node (lf 1549304248956272664) (lf 122607895478328) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8658067553) (lf 6789203541226405904404) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 9150566924451595370512) (lf 1062970465587101788) (lf 12550627475)) (node (lf 138001394393267) (lf 1004410478170505224) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1004423677276291154) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 108856349163556) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 1117012562409111576) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 882786897200971796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 7305712368694143107080) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 6936777503711955402790) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740061023700435124228) (lf 963865988708352046) (lf 7785283632) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 8855364992568851546158) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 860288695306485802) (lf 6241820755) (lf 6241820755)) (node (lf 70926889558109) (lf 882782500563746828) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88520417976457) (lf 7084306408210998558736) (lf 891816085681651772) (lf 88520417976457)) (node (lf 135802102669479) (lf 8855392031758801862734) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1004423676336767044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 7231970434992514236436) (lf 3187075) (lf 3187075))) (node (node (lf 14832279693) (lf 1134999473395925016) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 74774576095240) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 122610311397468) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 846777889042399268) (lf 3506497) (lf 3506497))) (node (node (lf 8486322024707362447522) (lf 9150368779262130241576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 105013293416468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 891787500795248648) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342709) (lf 945847186716491814) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204359) (lf 756694357259911184) (lf 882798992432857130) (lf 1204359)) (node (lf 57727112224777) (lf 8855364989270316662824) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628045) (lf 107764957872164) (lf 7315628045) (lf 7315628045)) (node (lf 8389566549) (lf 666609718449569804) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 1116994973108994106) (lf 8707755013380910923826) (lf 11476787339)) (node (lf 92487031319406406267060242) (lf 9298239972726016966702) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 120960574963908) (lf 122610311200816) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153060608667254972) (lf 828743699055018004) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 5704458261) (lf 9150404794865009737744) (lf 8707809066472044118084) (lf 5704458261)) (node (lf 4362543129) (lf 9298239993616737894484) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 1062972120894373958) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 81370840432660) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 963872580610506776) (lf 1319067) (lf 1319067)) (node (lf 141300197728441) (lf 76972189941772) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 6936642379230459625480) (lf 15906726091) (lf 15906726091)) (node (lf 3195219) (lf 111056043720740) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 107214061027352) (lf 945857082320945200) (lf 4630683653)) (node (lf 11745452171) (lf 1080956277062631464) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 12818645028) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150697582724241866934) (lf 801717702841729036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973579) (lf 116554675683363) (lf 7453367412465659838520) (lf 1140973579)) (node (lf 7852236851) (lf 954865382027067450) (lf 7852236851) (lf 7852236851)) (node (lf 8120885333) (lf 1062954527366152242) (lf 8120885333) (lf 8120885333)) (node (lf 2056415) (lf 6936741465019331723284) (lf 2056415) (lf 2056415))) (node (node (lf 1677893641) (lf 9298086833846011674640) (lf 111058459885642) (lf 1677893641)) (node (lf 136351858475176) (lf 1135039055815114848) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 122609103437898) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 91266444738596) (lf 3162411) (lf 3162411))) (node (node (lf 6509830169) (lf 963886874261880856) (lf 6509830169) (lf 6509830169)) (node (lf 15369674949) (lf 860278798225293332) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 6789149491433807593480) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 129750157590564) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 963862690173468712) (lf 990900775847247920) (lf 10134560903)) (node (lf 1433647) (lf 9150422825756193669166) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 1004410480183771174) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255135803) (lf 7453313345080875483148) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854089) (lf 837748699420622864) (lf 101162049732664) (lf 26939175854089)) (node (lf 1499191) (lf 981890278326222912) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 945859282216828988) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034753) (lf 801722104512135188) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 1134986279256850448) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 122604673957896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 1062964968028889170) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 6979715108) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 138546787385368) (lf 30239724216359) (lf 30239724216359)) (node (lf 13289160840) (lf 909832138022010900) (lf 13289160840) (lf 13289160840)) (node (lf 1974385) (lf 8707664918298619166728) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 801732000922091558) (lf 3342697) (lf 3342697)))) (node (node (node (lf 92918464454791) (lf 95663954616366) (lf 120954064437296) (lf 92918464454791)) (node (lf 35737416622121) (lf 954858784957300782) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045651) (lf 122606955954218) (lf 64327672045651) (lf 64327672045651)) (node (lf 68726792364093) (lf 909804097522712588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87970662170764) (lf 8043537100045640073232) (lf 1062952873400860732) (lf 87970662170764)) (node (lf 9076653869361651925158) (lf 981897974907617358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1062957271447494724) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 7748479269057321205780) (lf 3293443) (lf 3293443))) (node (node (lf 990879889287708812) (lf 927837185984806936) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 2072765) (lf 1004384090159480844) (lf 2072765) (lf 2072765)) (node (lf 16577781927) (lf 7785480287) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 101162049536036) (lf 3195205) (lf 3195205))) (node (node (lf 1384489) (lf 8855256902879259574312) (lf 1384489) (lf 1384489)) (node (lf 5436432397) (lf 1062972117538930708) (lf 5436432397) (lf 5436432397)) (node (lf 17181843694) (lf 945830696323792904) (lf 17181843694) (lf 17181843694)) (node (lf 3449251) (lf 91267250389030) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 1062940779310055462) (lf 286725)) (node (lf 31339370061863) (lf 8855274917277769089064) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241738765) (lf 122606686879780) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 666609713886167052) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520453) (lf 837769597188259894) (lf 828760193340211250) (lf 11342520453)) (node (lf 62125695688721) (lf 8855401021365870575662) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852499029) (lf 122608163455024) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792886373586534460) (lf 1062926485121794060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5570207763) (lf 6715398548333900709904) (lf 103361878491196) (lf 5570207763)) (node (lf 4362543159) (lf 9298239990318203011150) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 909835982755938374) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 7453367392674450538516) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 1080959575597105176) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 122604942131212) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 5460866824533992112136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211591) (lf 990895278289027108) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 927831143100301328) (lf 882803388063301680) (lf 1597587)) (node (lf 101716168335497) (lf 8855392010868080934952) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 111063492804644) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 882782497342259212) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 105564055797824) (lf 990889780731052082) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 9298023804341949300790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 7785406512) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 81369229459476) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 7896071233846752313360) (lf 107759925002308) (lf 1237015)) (node (lf 35737953443865) (lf 1135024762163822678) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321745) (lf 122609103142986) (lf 6510321745) (lf 6510321745)) (node (lf 3178789) (lf 990873289667346452) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 954868679756480536) (lf 1269911) (lf 1269911)) (node (lf 1153027620231119008) (lf 1004423672578670604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 801715503818375176) (lf 15772246187) (lf 15772246187)) (node (lf 3178841) (lf 120952453726244) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 117660831105048) (lf 103359462211632) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 9298275998224501112872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 129757338239012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121032761) (lf 990868890009862156) (lf 8121032761) (lf 8121032761))) (node (node (lf 9731956875) (lf 1117010366271782998) (lf 8707746009480191049784) (lf 9731956875)) (node (lf 4094107669) (lf 927847082797678656) (lf 4094107669) (lf 4094107669)) (node (lf 8120967253) (lf 1004411580903374904) (lf 8120967253) (lf 8120967253)) (node (lf 1958111) (lf 882786895388868628) (lf 1958111) (lf 1958111))) (node (node (lf 3959644179) (lf 9150539902853831098384) (lf 120954064437328) (lf 3959644179)) (node (lf 32439015923739) (lf 1004384089891045384) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 12818645072) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 882798990016725028) (lf 3359023) (lf 3359023))) (node (node (lf 1581217) (lf 981902372551442456) (lf 1581217) (lf 1581217)) (node (lf 12027736546106338197510) (lf 122605479002132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 828737101985349640) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 882796790993518630) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 1116985077504344104) (lf 111057654333488) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 8043645202929371578414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361344659) (lf 1004423674323501094) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 828739305035202572) (lf 16846315739) (lf 16846315739))) (node (node (lf 44533509398537) (lf 981863889643962384) (lf 8707854095871248138296) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 1116998268757999680) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1004411581708681284) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 7453313349478921994260) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832607387) (lf 837761893560287256) (lf 14832607387) (lf 14832607387)) (node (lf 8389107771) (lf 990866691188293640) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 120959097700444) (lf 15906676933) (lf 15906676933)) (node (lf 3440955) (lf 882803388063301668) (lf 3440955) (lf 3440955))) (node (node (lf 96218610196615) (lf 6862972514117985091624) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 122605479264276) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722499121) (lf 828737106011947016) (lf 62129722499121) (lf 62129722499121)) (node (lf 3482023) (lf 846767996390572070) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 6936777505910978658346) (lf 286739)) (node (lf 57728185999399) (lf 7896071247040891846696) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436383245) (lf 14965669924) (lf 5436383245) (lf 5436383245)) (node (lf 16846315699) (lf 7231790286609372577804) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 1080963977066709046) (lf 846774594265645106) (lf 2885787659)) (node (lf 62126769446929) (lf 8855419035764380090414) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433429) (lf 111057050353712) (lf 7852433429) (lf 7852433429)) (node (lf 141304224653501) (lf 990868891620835340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013707411) (lf 7895990169053459496976) (lf 8707773037675025088580) (lf 12013707411)) (node (lf 35737953558569) (lf 9150548947436481200212) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853205) (lf 945864779774967878) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 8707745989688981749780) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 954863182198259736) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 1004406080392364044) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028456) (lf 6936606350433440595976) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359055) (lf 909834881834975268) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409359877) (lf 89619862126608) (lf 97863514603568) (lf 1409359877)) (node (lf 101166412513416) (lf 8855401018067335692328) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 14965932068) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130775) (lf 76972793561100) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940491) (lf 1116998271643877440) (lf 990889782341763122) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 1116992771199860790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 891817741525762098) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 1062930883167944724) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 9150449830861283524624) (lf 990902974870585418) (lf 5838921751)) (node (lf 106115288719529) (lf 1080983764853325914) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 111057654505546) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 91262686642212) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 1080969471201902616) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 1062972117002059788) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 891787497707962376) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359067) (lf 1062964968028782628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 136352529055768) (lf 909834881834975280) (lf 1105927)) (node (lf 15906349197) (lf 9150404811357684154414) (lf 15906349197) (lf 15906349197)) (node (lf 102157552558725185994768402) (lf 1004396186532397094) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140754200477880) (lf 7231925394598193938444) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11745222795) (lf 136350381572192) (lf 909828285167910968) (lf 11745222795)) (node (lf 7852204053) (lf 954868680561950784) (lf 7852204053) (lf 7852204053)) (node (lf 1549304248956272724) (lf 101162049855544) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105473) (lf 81370840170516) (lf 2105473) (lf 2105473))) (node (node (lf 1269899) (lf 9150548910053085855760) (lf 990907374527807570) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 860280996443275272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 7785406544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 101158828245028) (lf 3244337) (lf 3244337))) (node (node (lf 352291) (lf 1135024762163740696) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 1004403881905946644) (lf 13893165191) (lf 13893165191)) (node (lf 16175194287) (lf 1062924286098276360) (lf 16175194287) (lf 16175194287)) (node (lf 3309923) (lf 1062940778772693030) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13745036271623) (lf 864786796906020910) (lf 120952453726256) (lf 13745036271623)) (node (lf 131403384971407) (lf 9298023799943902789678) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206032956583854226) (lf 105014501474342) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072701) (lf 8117450174931155845132) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072136) (lf 1134986279256260624) (lf 7453367414664683094076) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 9298276011418640646208) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 945863680263340100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952513) (lf 828743702276407316) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832377997) (lf 92365419511832) (lf 14832377997) (lf 14832377997)) (node (lf 139101174472891) (lf 122604674154504) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986815079) (lf 1062972122370768988) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 97863514603556) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 8043564134837543878696) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 990896931314827284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991998988336) (lf 846751504521461768) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3178869) (lf 8707745999584586399782) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 846770196219133994) (lf 1204357)) (node (lf 57727649128485) (lf 9150449844055423057960) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315628101) (lf 122607894986788) (lf 7315628101) (lf 7315628101)) (node (lf 8389599349) (lf 7748299120674179547148) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403029131) (lf 927843788759089210) (lf 8707746006181656166450) (lf 10403029131)) (node (lf 3959873587) (lf 1116988373153349678) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 14965932080) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153060609606779068) (lf 747678904554389524) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161436819) (lf 9297942718657935556624) (lf 1062957271447371844) (lf 14161436819)) (node (lf 66524279136297) (lf 1117009263874277460) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 108864469794886) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 8707773011286746021908) (lf 3195157) (lf 3195157))) (node (node (lf 778263) (lf 1135007169977434136) (lf 778263) (lf 778263)) (node (lf 96718788228421268288176160) (lf 1004411577950584844) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181262891) (lf 666607514862911496) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 1062957271447273508) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483134469) (lf 1134996725959720976) (lf 891813885987192880) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 8855419032465845207080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465169) (lf 120959097602084) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 7231871351402665394188) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 113262784675918) (lf 846777890384609336) (lf 1187981)) (node (lf 7852204083) (lf 8855301948771138011194) (lf 7852204083) (lf 7852204083)) (node (lf 1108007568553853078) (lf 122607492530226) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 7231871355800711905300) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 927820694518611984) (lf 990902975675990090) (lf 14429642887)) (node (lf 105565532897448) (lf 9298239996915272777818) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925349) (lf 1062972121162809418) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 882796790993436708) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 113256140750872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 105013292859412) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 74774575611912) (lf 16980517101) (lf 16980517101)) (node (lf 3318163) (lf 120954064437284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 864783491727163427) (lf 1062957271447273520) (lf 4765048839)) (node (lf 129754989936780) (lf 7896044228741662457902) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605092925651) (lf 1004403883113906214) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056315) (lf 8707664920497642422284) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 756683904919994384) (lf 909828287583830072) (lf 13892968591)) (node (lf 7852040213) (lf 8855401031261475225664) (lf 7852040213) (lf 7852040213)) (node (lf 1549304248956256280) (lf 882808887433527356) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8658067521) (lf 6936777493816350752788) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 9298140877041540218896) (lf 120954064535644) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 891817738707189768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 115461539561554) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 111055640854564) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 1135026961187029016) (lf 1466531) (lf 1466531)) (node (lf 13356277897) (lf 891817739512496148) (lf 13356277897) (lf 13356277897)) (node (lf 16040911023) (lf 801715505831755784) (lf 16040911023) (lf 16040911023)) (node (lf 3228009) (lf 7231925408891845099558) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740061028098481635332) (lf 981880387217866798) (lf 1062964968028782640) (lf 9740061028098481635332)) (node (lf 1071961176664260750) (lf 9150512897748741242926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 891817740988891178) (lf 5704933445) (lf 5704933445)) (node (lf 68727329366109) (lf 891789699818504204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720655664502898824) (lf 7600815242275805528080) (lf 909830485801779260) (lf 720655664502898824)) (node (lf 100617327796375) (lf 963883576398102606) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 107764958167108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 7305757411287486660628) (lf 3195139) (lf 3195139))) (node (node (lf 14832607381) (lf 819750793317302296) (lf 14832607381) (lf 14832607381)) (node (lf 1581245) (lf 122604674252808) (lf 1581245) (lf 1581245)) (node (lf 16040911047) (lf 129749620686943) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 882806686598234148) (lf 3522881) (lf 3522881))) (node (node (lf 8486285992611741450374) (lf 9297942731852075089960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436432453) (lf 81370840555540) (lf 5436432453) (lf 5436432453)) (node (lf 140753663541484) (lf 909801899304763400) (lf 140753663541484) (lf 140753663541484)) (node (lf 3252619) (lf 990883183661285414) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 783715955024183312) (lf 8707746001783609655338) (lf 1335431)) (node (lf 31339370061833) (lf 9150512894450206359592) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 107758515421220) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 747674506507878412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624270987) (lf 1135009371618508858) (lf 891810590539431986) (lf 13624270987)) (node (lf 102816619585683) (lf 9298276001523035996206) (lf 102816619585683) (lf 102816619585683)) (node (lf 990909030104334484) (lf 14966128688) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056879) (lf 846758097832935444) (lf 1056879) (lf 1056879))) (node (node (lf 10182981044251920580612) (lf 7084387473004291375120) (lf 945863681672626244) (lf 10182981044251920580612)) (node (lf 8120705081) (lf 981902372954128470) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 108864469893190) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 1062930883168305172) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 1080966172666970136) (lf 1319063) (lf 1319063)) (node (lf 141300197728417) (lf 122604942393356) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726059) (lf 7231790284410349322248) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 111057654333476) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 100066497314840) (lf 990893079265738800) (lf 4630814725)) (node (lf 15772016811) (lf 1116985074618466344) (lf 15772016811) (lf 15772016811)) (node (lf 7584096337) (lf 6980100132) (lf 7584096337) (lf 7584096337)) (node (lf 2039929) (lf 828739301008605196) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 116559172075604) (lf 882806687403638840) (lf 1140973575)) (node (lf 3422855189) (lf 8043744288718243676218) (lf 3422855189) (lf 3422855189)) (node (lf 5839167513) (lf 105015306780722) (lf 5839167513) (lf 5839167513)) (node (lf 2056383) (lf 7231889370199221420052) (lf 2056383) (lf 2056383))) (node (node (lf 3825410069) (lf 7896161305839299887120) (lf 1062960570519355466) (lf 3825410069)) (node (lf 1116998273120780456) (lf 1135043453861691488) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925351) (lf 122609640030288) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 1062940778772611108) (lf 3195179) (lf 3195179))) (node (node (lf 4362346513) (lf 116554675683352) (lf 4362346513) (lf 4362346513)) (node (lf 14295801989) (lf 1004393986301149204) (lf 14295801989) (lf 14295801989)) (node (lf 7584211051) (lf 6936723444023752441864) (lf 7584211051) (lf 7584211051)) (node (lf 3473761) (lf 765703199339659302) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208302727) (lf 92365419511843) (lf 1062958370958917680) (lf 11208302727)) (node (lf 26941189349415) (lf 9297996778346138517550) (lf 26941189349415) (lf 26941189349415)) (node (lf 133604958691475) (lf 1004411579695415334) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980599027) (lf 828739302619283468) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361898505) (lf 864770297587499024) (lf 1062950674377605176) (lf 44531361898505)) (node (lf 30239992635415) (lf 8855419045659984740416) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 990895278490615868) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969249) (lf 8707664924895688933396) (lf 8657969249) (lf 8657969249))) (node (node (lf 10403094669) (lf 9150666003643397701648) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 945860934235734024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1062972121699680338) (lf 7315693605) (lf 7315693605)) (node (lf 3473719) (lf 129749620228132) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952419553314) (lf 1117024657037197336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1622152) (lf 909808494965243924) (lf 1622152) (lf 1622152)) (node (lf 62129856946281) (lf 801715508247674888) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 828753597881057318) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9731907719) (lf 107214061436974) (lf 129749620686896) (lf 9731907719)) (node (lf 26941189333009) (lf 8855392014166615818286) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158341) (lf 105015306240048) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419804) (lf 8707773006888699510796) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87970662170760) (lf 756683908678221840) (lf 103361878294588) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 1080977167783559246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1062972120760156228) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326211) (lf 8117414150532183326740) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853200020) (lf 954858784151683096) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 532543) (lf 105012755988492) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 14966227048) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 1062950674377408548) (lf 3260741) (lf 3260741))) (node (node (lf 26940786663461) (lf 9150404808059149271080) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738821) (lf 105013293514772) (lf 6241738821) (lf 6241738821)) (node (lf 17181843692) (lf 1062924286098735112) (lf 17181843692) (lf 17181843692)) (node (lf 3187075) (lf 945847188192903206) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p29183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c17d42ff87160bfa067c0cf13fd462e1c4918a855f075c15742a983ae0aa2156c1d70559091e0ea824687ab0ecc1ea43f1876a0fc21f9c3b507e511be1db846e8963148c25844b38a4612ca1d1c38707450e861c383a089ef148427b44f38a4213ca278c52109e113d629084f4a2fb0ed48be522b876648aa234c3b708d148ee0e391fca35b148c8d6418583ae06128d8c38b236148e6020808aa46f1ef438fc7fd0e3d09de0f981f90af209da91ac27301a6032c0455233807a0eea3aec7fd0eb948c60e383a4a45f159c1e0522d80be01ac1ee522b80d615fc1ea522981a6033c01443bb87520eea8bcc15922f13c2e23c848f09163c2a913c38d01961cca912c66506b1272626584c7097a2722911c5cb0b92153a3fdc7fd0ff5488602f804301153a06200841b1d01487e788847b223d48760a780b302f5486e291863707a212da90cc5230472483c31b84b686b70e241ad521780be022a3a2c76b0e894856088846ea42715f49075211803a022a907c05f03f111a6290852308d115f62be85790d9948361438a6ca41719941ad446d876e11b2904c57100aa481e2c580770f0b1f6c385c7b70e151d1e3c28746a40b0304133435d87120d72901c3890cca0d728c6c6d10c2e1a0a890c1c5016e03f213cc38d04f13a361c381c707411f2e2ab858a8baf09d42e9c5d70ba6153a269c4a909a51e063c087cb1cde100474647cb8f021f2c1ff8e729b1b155c1dd47cb880a1e0673f8e7b082e39aa3a0c413081e0ff488547378e6e371c0718e3e8e6f03940738d8c8e431b4c341471b880e100c890470f8f6e1e02313c76b0e3508e62bf918c811f11140e086df0a3217141c280c106861ee43df880f0fce1c843a3880d0e1e1f94900826701da03bc2f785f1046615cc029808f005a16542a982390e861d043db87f70dfa1f2c39b80110a66078c096862703361ab40a2865706b948062e28385050e030413251ff819603f28fec37b23f71ba41d251f98dae0e528fbc5190dbe111429451f583920e928f9c0b30d3a018c01447538766149429183d48127024c11b41018ffe1d4a07dc101034203ea8f8c2810516242a8f7c13d1e1d47b606680f8a3d73e5c2ad8f98a3d3045c23842e987060ba28dec37f2379479e1d9806501ae0f528e6c3b30a4a473463151e585da46328f1c02923260a8c17f51e181360fba8efc153029e0fba8eec523232a00a40a681b68cc3203c3a3465f8cc2197c2a751db9eb23f2c1018dc883ef074c0fb51d581360fc28c6c1d3231944ce899911723aa4422899d133080610047435133a266106c73c43a7870e0e9a8ecc6630a221a628ebc1c90201475620484011cd9474e2e282810be147462e281dd04cd46a629280d72351473e04d83f2885b0ecc13c842d239b01ac1ea51cb8cce116c27951c98a220df434d51c7a38e445c20c8e86a38f105c20e8e6ca38b3a0c8a2841b2225470e28c81c3237a14a48e0c7750f831f0c3e051bf839203fa8dec1c3073146ee32e814b069d46e629083890cda1b320c2c611022e0aaa0c1c183033a06128dbc57500ae0f2203ac0750e521c1e40087068cab173c2fd46518caa1ac432851b5843a07628d9c21703b11f7e3fb87dea36318ec09c82fea35f183c33682aca35b18ec09c84b48e331f8438c51ab8b9a17ea3cfc1a1033e09e436083008e67173c13c45ff876a1cca2fcc5f90d6617fa399c5a7014a0fc2085c10d021606da06fc573000e162c3cf873281bb037406f80311eb146a62ec842ca34f0e3413b51638a4a1764218469d82be05a405981b70216458a34dc69b0d5e1a728b1c1d30052057c0b491628e77149421647018e021cea8d2c7390f171edc3c54785901e1f8a37ac6f50f09001e00380010ae607828d1c7850f3f1ffc3e9473d8ffe1cf2001c0070006165411b46fb8df61e7a004c00900021f562b883c68df31be43ea51a18b1614bc30f47878df21e1a39ac8010e6909ce1c682728e7f1cd4400873ea33f1ffc399519d8ae6162a8cdc1bd0a321104039852901e246663df91978fce1c3a8cac133026e00a28c9c135026200a21d2c38707494646331815309e5463e060828301dd463603581f8a3170db40e383a4a3131d8c4078802872f0dfc1cb5187821e0aaa552c07d010600a24ffc6b70d6608f413b430986120c7c183831b13fd0c268c38aa50612285a8c3c30d064627e24c6d185230e0c94186898ca30f4614552830b1361461618f8307063a26528c1c4c9098e12ec4e651818bd2179c875517f833e069c0c0517d829e054c1f9517ba2f6435420d90bca2f7102420190c6a2eb06840d48180a2d70bb419d41d9839607628b4c1d30a820a840fd4f639ec645d48b542b1a2d245ec15882c51ed545ee84582b31f0945d68ba8f8d0566423a8bcc6b70d5e09041ae4f639ec60b2415882c51ee545b68b682c9058a3d828bbc6b70d5e05441ad5175856e0b347b251739ea20b04812516b9ec645aa8b8c10f0052152c1564f63a2e20af41698f62a2e33e0415c9088a2df0a141478908a2db3d3c1699044a2d73dd484282c12175412e82585e70bc64122825d04b0bd244128b4d0871ef20ae485b51678d6e1ad48b2c06322c7019c0db5161850a0a3c48a515f80920f026c3d15f1b0e00b40188e049b0f457c6c980371b0d457e0178035007636228aec1c30729) (ReplayFast.packedGroup 6 0x4c3e13981af06054c3632c8684a6170a1c2f7530985823742983c5ad23e54c1621193038f261efa980c14d024205f297fc29723754bf608782a6a5f704e425b52f98186030453b51f38daa47ca97bc27903ce07bc19e52f5a45209e2979c4c316414bc606b8278a5df18a417452ed83521cea975c32f074e4b8635886b325c14ba611e91a6a5cf0b347d352e5835213d2971c6f90f8d4b860f2827925bf06bc18052dd88aa46b2948c36b2521484e11d874381ae484a37ec6fd0e854b6e37c877ca5b3060c8ba818101f2010c03f814ea5af012491752d58086473401452d380864b468e6808aa59f06a407f524983864922966c10f02494af612092bca5970f3c21752c987960f62963c15104660d72962c7b10f7546f692991bca58701cc07752c1a50a0eea95fc5c30186471a94ac5b70bf14a4694a823b074a06740d09290a57b0a7c01452bb8dde47d295cc1c5101b02dc40652038476480a406c08901ed1d1e2e2880d0e8e17ba0a7c14d029e00a2117c1db045d4ade2d4825aa3f707248fd52b582a60602959c2f705551e463d88790a5631f8c2f752af82a2480a956c14d024205fa955c6d706ca49aa954c6330d994a9e1f292a58b8e108a306c60d0d994a8e0e392a18dde0e9294fc58b253b1be4394529382a24a4a94dc0c10b8a471a32ac6e70b6e195294cc0c1050603b294bc6d50a514a5611d86af0d660d740d49264a3a71efc3f291970f72198414680c10b8a474c3fe821101dd023e143808ea52708ec948d2650d760d72947c0b724c54a2e36b928aa51b1bbc2fe528b872e1a14944c7ed0edd4a1e0669120a50b1cc43c152838cba0f942725281810602d407d527fa3260c0293ec0c5084949ee04485f924f3093c07d52778b6a153a93ac0b5016200a2939d19305f549c6222828f249149be2e19246a4db0a0c060926b872e494c0765269a44617f2933c0cb24cb08ec8d35263811203ea930c14b09c9497e0659120a4bb017c0fb51f3a3e614a292dc15309e9496632c84e4a4af1dac404469f82ba19b427a45f3879610bc36084b68bdb17cc34f85eca4ab1b841cb52538e221dd2928c52308aa4642927c0cb234d49363718396a497032c90c52498dc60e5c8e0d1c10a51491e0618422a48b016c0455243a0a6103c7235241881a39023f5c7770fd548fe294921f8f821fa290cc5cf234d484e2ec91a684cf171c133520581de47142f851f98df61dfa271c65909c547ce34287ed0f7547c68fb919901dd478e1088f5ca3a3071c1d351cd80b601740db47cd83361f328e3c0ed0bde471638987eaa387173421751b38036022a8d0c3cb096d463e06180eea2e3173c13a515d822e184415646878fda1a1a047c389011d363602391f2885b0e3421648178716478a40ac555234109de0e982768baf0e342eb481383a6484a408c1d32431203e785921e901b0a048e8480786fe470a402d1c7238920060eb91708e37102438d47ff806636321e0c3b507811ff61c292048fef0a348f847f386fe47e23f3c5232399024e2cb80928f3f068c3cf47d587561f523e1c6e50d2d1ede2ac91b287330dfc1cc4265870a099211bc1cf046d1ed60df918e8a53146429443c587560f121e4c3ab07910bae1c182ea83c707340f141df839a077a0f0c1cd03c1099e1c2826685cf0e0c17342e587060b921a6c381069909a61c28268853b074414e477986fe45721cac37f07290e4e1bf839287230dfc1c84451875e11421e3c3ab078d11361d7844c889f0ebc22744e58a361392211c51f0845138628d84e08eef1de43bb47698ef21da23b0c7790ec11c4e3bc871283371f0c0cd47958f861e523b5c7c30f691c463e1871080231dac00847518ed61d42398c76b0e611c363b5870c8dfb1edc37e47ad8f6e1eb23d0c7b70f4101663f380588fcb1f9c3f247938fce1e4a3a4c7e70e911d5e3fe87568f4b1ff43d247ed900e20123d8c8070f611d9640387648f93203c3e447af901e1eba3c7c80f0f1d1d8e40787628eb3203c3ac47e18fc21fca3d5c7e10f551e663fb87988e9f1fdc3a747a990021ea23a6c8010e991c963ff87248de71ffc379479b8ffe1e6a356c8130d591f4640b86ac8f9f204435647cd902a1ab23e4c80d0d5918263f686088a671f3429947c78f9214ca392c7c70a651c8e3e885328e071f3c299419b8e4a066a37fc72303350166381805880231bfc00846fd8dfa004237bc6f700211bce3798010a47b012c24d9186869f0e041a7435187020d42271c51b09c512b628e84ac884b147c2124453875e114a917c3b1245d48961c49224a41f074c907515f8762457a905c389241548561db9214a3cb15fc8f251f7838247da8dec6e3237947fe0e491fea3bf0ed48ef51e1876a47828f4c61123d1473e1da91cea35f075c8d751bb870246ea8eac3b523a946de1d591b6a39714848e54733871a1cca8c8c511232109d61c6827484f70e3413d44318a4a10c2277c52109dd461e1d883c087eb0ed41fa43ef876a0fba1f6c3b507d927fe0eb91868857149421544298a4a10a2217c525085d0bf61c582fc86030e2c180430387160c0a1afc38906bd0d661c4835886af0e241ab41f983a607e20fac1d303e907ee0e981fa854f075c15342ab83ae0aaa238c3b708e111ae1db846a83e7074c0f944b98a4612e225bc523096d12d629184b485f7)) (q (ReplayFast.packedGroup 6 0x2f8c39284f50b22475210cc38b070e086419d838b070e2634666421983fa00bc09e82191a2e4e4c65f82bf189134a61e484511a1b1bec3c44bd793aa13f44ed4b65977a4e8c5eb8d1f05ae308a4a7d39b17122f049d1923d09322d944a78d1f2746308c1c4838b05824bf46574be38aaa162c3ec87e10c3e142c2828b30929f1adc0d586bf09e61b1432593a3036212dc5f18d671aae12a468686b70d8a192c1c58387129d2f8e02a86b70d8a192c0fe93a3036212dc1c583870ae234a46b084a907921bd43e9894f071a0e1c2c68a8915b20a145f14d298ae21554321858b0fa61bd43ea83c9083e12a49ce8d2907ca2754692c4c316612d9635b81ab0d7e13cc362864b036212dc5b24d1780aa01dc38286f50ae208641e484a91ac12f069cd86b707161b141c39375044e35046644035977a4e6c5c493a30d7e1b240d981ab006a48f424c84f317812d965ab8b6b16e62d945af86430952343659284fd164132d666284a919952f8e4e68b2515b22c840a086e309fa201a4a7c33b273d1c6626284cd1295134e4a788ed0986256a01acbbd27362e2401a8be2843315543219208806b2ef436486b70d8a0e341c3803526ea022411385fd192a351c6648653027e191c4d8916113bd00d65de93a307160e1c10c8b5716d6134c09f8b53066e04fc5a993a316ae15c401a838b070e07f45a4855903b21ca437c8709a70e162a269c03501522dac0d181ab09a62d7c24a817c89a711cc083811f0e2e1ea45b9864309a5086601a8bbd08e60e241c58219027a32d40fe8d0d00aa01dc38487191a2e349408182a718213506329898c9a4b00d408f4d17806a01dc3848719020a047a686d3a3184532d61c4838b071a0e1c0f981f5003a1504157833718220ad460a4bc1885e35049ce84071a4908669d1838b071a08640fa81fb03fa013c00e8bc1027a156401a80770e0f1c1c63bc72903b12f061c4838b057e0a9c65d421987160e1c2b58bc11a2e31dc0fe8219066e333263bc13d00aa00d403b87050dea0f242548d5727260afc65d4bc18a8200d42ac821d178231dc39781d898ef015401a870b17bb04f403b4bc187120e2c15f82a9195d2e269d183890d9206cc1c5838d230e004c00a80170056012c022804903e607ec0fe853f0a8215ac1238b89085e0fc25c4c38907160abc0d886c517122f741d6809117824e9465a8d1718ee308c6578559039e165c0ec84b70e4e11b439286071a194e961d6838907160abc0d886c516922d3c5b58b510396165c2ac84b703b211b439393a516bd2f061d6838907160abc0d886c517ea2edc5e08bc90ab2072c2cb84b703b211b43938be9274b181c3924cb580aa0e241c582af196a302460881cf020a1bcc09e870500ed32d602a838907160abc0e58cb50dea1bcc1e48107020a32e6253846d197132d639381d9057e156465d4bdd97ba309c15f8cb497132de45c482bf16fd4e6e9cd93a387160e349d0c57f00d607ea9cdc6b727361b1432583df26ea0224113932b273f4e7c32386451af54e7e666864319a54e761c5838d07da0fbc29f801b03f54e6e36481b307160e3421783cd079e07ea9ccc59d239d4e5e2b883c4a72b139c8e7539387120e2c9c8c1170c220aba9c7c59d0b754e363ef85ae980b2bac18c8aa2977b2ef46024c6f80420492629c5530bca163a5decbbd18a60b04637538b87160e1c19d53898ace4dea9c3c63f06754e162b8805507914e0e2b887caa703181c9bfc10908a14df608881248c9f1adc362864e977b0e241c592fd177a0b5c637537b808a461a9bcc38b070e0cda9bbc6b70d8a192a9bac38b071a4dce02f81f2a6171714985537186d21fca9b7c3810cb61f229b6c365025e18a414b830705d21fcc9b5c7590ed94da637081bf051e49aa9b3d28503b13afe01f803b1d7d4d960ea81d304e912e623284b8a6c71bac2fb460d8c1e18329b0c65b0d094d7e77490e105ae3de2974c02924524ba2952c0c525494d7637d8532a6b71ac436085f6a6b31f043b58529030e13929abc15d0cda13ca9aac0c7019200a2929d25307314d4e32d834ea6a318e4181534f8daa13fc294534d89fa0f94219912ea6970ddc1d251678d66459c13c5349866a4d0a6ffd07f1bfe08547dc534784323d729a2c56507754d0e37683a6a6834d0411082131f714d067af821b20fd4cfe99f93411efa08548205341844608747a7533f9b8e379410b8da8965b13342618b2ca67b465425b533b863204a4175c62505d54ce699c90eb0c8a456a99cc6430c8e43b299bc4c509962c2a99ac5bb04b54cce09c84b8a66319648f951398f021c6c885841b22714cbe22a84b0a46f48dc0a147218cb2140c390532d83760da436b831d07294cae995895b086624ea995c441086e2c02994c38902a206da965c0d50b9a4b2a993c15106b94ace35785fca2d345a49595319a6322cea992d3251676257c21d8b04a64b4c94222843d16014c964ad843912754c8e2ec80d7085d4c861eb822ca5df04bc977531f87ae08c298ec16b02154c6e97e8f62a55f1d943b7529586ea4aba926c1c32499498632e9260a51f4a549479316a63310cc5825317a62e256c21f895ea417054490553178882110c59d52b18f924ac298ad19901d9480e0a89202a57f1b7c0e092be83df034c0f78278a627115425a531180a6078a978c5d925e1) (ReplayFast.packedGroup 6 0x4e9e0308752a7071af435a8521270614529d2c53904314e762b3923c99a706940d68cd302f54e6e24c8d7a88e3148c290852507de0fb4010854708e14e4e2908514a70f148429280a50b4e0fd2666cd571af127364e68ccd1a914e0e0bc8694a6ff148429283ef07da005429b9186999b1b1c35a85f5199a10cc21a89d8999b14944db89d1887e26e24e6cd571a62273435a86c30a4a192c4e883e5136e13044dd49d18a4227444e686b50d86192c6665345a5121a02620c2d71881334629185211ae1333626089d4993f043c66649cd993e334435a85230d8635fc326864513994b8e2918521163e14949718af6a6671ea43be52ab8a4214948f08d571756106c6bc49358a461494955894b086624d2955c4410a46149421b8af69b031b7c22291f7243e17c21c9c6e10725327e29186c70d6a327c95589ca993f148c6c0896d0d6a327c146828b11ca26a4988c37723e9360636386b51b024aae2fb85250a4626d429089c71aae4aaa6c0cc9f0a461b1c0da86b5034a272c9888bab1b022dbc113827913020a149a589a8a623149429189b50a42271c971d1e125570f946984d81815206d429181a500da03dc07088e49ac34a2434147078e0e01ea5c3cbab0aae36045c392ab1ac20eec3c1873103b22e0a960c25f03c14aae23984771af62e8a5c3cb871755366629185210c02180c5d1811108e136065be8bb505ae2e0a6bdc5230a4204442354d71876e47a25c3cb83042e2e1a6b3cb9724562e126b0c03f1705355e29085251a8f16741f64cd38a42334a6a0c66d02ba0d7269cc1d3045534ce37586529a3f4b6c2c44d17844608d2269c71909a5340602b81e08ecb1d941a74cf799ee0b041618d9299ef366416b8da699c30d4c17682a699a71a4428a4ccd86e20ab2665c2d31b25331632184ce997b15040fc4cbb8b3a0fc265cc61f0b5a161265ac6430b0932be2d383f2995b154c61b8caba53a0762624c5151887054c27b4c3185da07e2613c57326211cd62b8858a8def1cd437b4c1d85da0aaa60cc63b266530461ea806107c130262b2803f03b12ede2739214976300fc9a24b7f8212181c2294b6b82062dac60a86b707161b141c3864b06752dae5b58c108ac306fc9554103976215845bf9393186230741c4838b071a0a9c97e82a9020600845db86010a8e091c6048c19049e310c2ca8c27075200d40e687030ae630f2613c4810f42114c26c8401239e309a60ccc49176e0b5460c4561976232ac2b08c1c995731245d8cbb10aca158c6804bf588fe0eea5d8cbe917622fd416b8d7a98f700841534c7587160e1c19b8c8097d30e241c592fc97a707fc1008c8097630e241c592fd17a64e4c5d88be908ee00fc1dd87830e621edc5e24c738a8e0aa25d8cbd3007e00d42b9939307120e2c1c682d7054e0aa408180210c02151c1238bb118f635842408c730f6e3292639c3a9006a0734393879b0e4a114c2ca859709b236049cc8d3897a70e241c592fd1a020b5c5e94c378ae2178c2c44c238ae22ffe2f4858897df15c42c44bcd850e0a3c4bd4bc9849e1a5a5dec03f258207625a9c25b04a2167c1234035806a2d4c5de85590aae30725deccf70aca30f25a9c03516a62ef237fc75d0dfd2f0629f85ba855f0e241c5810f055d2e26147828714c52de62ee858896cb16748ea4b5780aa01da5a9cb5116ae2d4c6804b5796a22d5c6088c4905860af45db8b6518312dce25483c896d70adc6244b6582ee05cc61b841916fd2d5e5ab8b6505720afc5b54b71802600740924b6b99c22ffc0bb81731ae210645d84b6596a232fa5abc03f16a24e8c16082cd195632bc65d937903fa076439787290e1e1be41dd861927052d4e60e82c119592d461c4838b071a2d3e15482a70a8200740fd4b4982f2094a082c57100aa00c40824b4387120e343eac5a7014a091a11ac5e50b1104160ec87270e5e1ca437a870b0df20f2403b84c50b1500d65de93a307120e2c1c680350a6a154429b85390ace07d40fd81fd009e006c00e805f048e0abc5a183bd020a347c6bd8cbf1892360463d83ab0ae20744018859503b21c9c37a87250792181c253846d1ac104161c4838b055e0e341238105195e304465d8c73197a0eac2b881cb006216540ec87270dea1c941e48603197104161c4838b055e1adc36281d10c0a192c5a482350c860e241c682470ae204142c58c090faa1f4a5a4c2c118791f562b883ab0dea1c943ea85970b2a107c1f88d3296872dcc5b88b5716d62d245a78b510b2a0eac2b88643039618144ced2e30b15253e94e85888b231654392410587160e1c018920902820b040824235984632bc1608d1e8433005c8c34105867632aa01acbbd274606c41c486b707161b141c6838717122f0425b803503e607d49bc804f0036007429f85410ad6194c12382af061231d46558cc516a608646658cb50c0e041210cc499179a0b0c6694105875611cc1e4878d0f121bec0828bcd09324dfc6654105839e0e241c6802f020a04f4008899d046a260201acbbd17122f0401a847303fa253c5b2821916862dac2c88b7296bf133458f45918ae21554321858b0fa61e6c1618b5127262d7c25481070c06114210cc3ab1712253c0fe84730d7e06ac02a937704322fd45bc8bff0ae21554321858b0fa61bd43ea83c9083e12a45f49393092a2f245f781d10c0a))) (q (q (ReplayFast.packedGroup 6 0x46c6c3844b08f630d2225c05509be156410e813d16ae482438286f5097a0f22002c00503bf148c2928ccc800b112c2a181df0f42137c2cb860105820b5c1668b59000a1c0a2cbc0310ab2345c2cb87dc8c03148c2928d248b2f1cc469845438a461494646922b18a114be3c187310f6d0ea6154835304ed077e29785450a8614fc26f86b50a461b0c292844b0aaa18042cb922b07ae01843258c5d0c86122c5d583a90236077c60382c116b10ea622585230a420eb425191e905862d620efc3a901220eb40ef8c070086043c64381cb007e00a463083bb01321dec67d8c4e8c03148c29086030c0a2d348f48b588b2f309462f844b0a5e150430085970759180661282d70895165e16082cd16b21c0c298c2ed13fd14be9d38c250a5e2d643008703059a112a297d3a70a5e1c0c1598c248a5f4e9c62f822724ba309415f86c7036a469c6858597270e34741fd8d0889bf15cc2b8870109be14c45ac44df8ad615cc2b884df0f4214bc300d3a7170d137e26f821d0e0114c6160844a89bf15c42b984df0a5f1c0c5e1844a89bf15c42b984df08960b5c38044df8ae215cc300844b0e0200c45fa85730ae202440ef83ad16fa14ac29785310c862f1c3ff84df03b21cb43f086771a36126c9c14bc78a564d9a5acc5230a4a2d625e1c2cd0e012e1e62f822700be30c25bec5710ae6112c2b8857308f2121c2478b4d1a36348c1d64b59996648ac62a4b4d8a461494632922b1a211e86291852516b248ac5a647038a461494663922b18ad165e002844b0b2e112c3818c068b2f148c292922b0b2e3092300c005139a15cc2b8870108961804381c2c118a918064e685230a4a48ac2b88597858232ca0efc5230a4a359a002c091139a148c29280050ae615c46b389cd000a15cc2b8844b03be0eb412681730d7a06b41ae92fd05da2f0a002c9cd03be15641d6810f19a202442908b87176a359402393991a7a2df46388205024a05cc0ba84731aea136c1268cd11aca0ebc0e586bd035a31f41ae8597055a180439287030e4e1e840ec800508a52df635e81ad05da09345be92fc970f1ad43618b870c962f1a5f0c227241d2f1e17683ad0d6a4bf48c5833a977f081410e8b4c970f27340ef8559075a043c66886bd0d6a06b45c3804702ea05cc34b824d01662efc1ae880125fa0ab402782dd0a8e14e42dd85dd0b121f4c8cf81e317870b4c62c4b87875a02444e686b50d8614845d18b871b322e1423e82050c962f8a0efc3ad19a202444e68b83189a30d42aa860303bd1c06291852519cd024e0e7825f0125077e29093991856334461a83af0d7a06b4127824d181e0d7460592fd039e165c16e82ed180e15cc105825f0e461c040ef4b87875a02445c38ba6977f085c1028c5096fb05cc1ae4b2189522c822c9c2ed05510eb66018c210a4202445be859317fa4e645f083ad139a2eec2ac81cb177e2f9c5e187c70df22f1c5ffc559042e2ffa5e1c52101222df42c98bfd27322f842cb824d1785164e0488b7d0a4214946238bbb039627342ac8be70b262efc6018c21075a1f1c37c85e31969321e290852501360fd22c9c5930b2a2f849c38bc2988f47845f04c218a461484301860517da35c45e545858fa616123f7c7ef19712e1e5c3939d172516460e785530b2116ae2d585848f974b6c3e546778cee187a5f1c64317c52fd629185250ae615c46924bdb929e0762048c0911aae02449c380a904a902464e6809117b630842ac803717ea311c6788c8702ee1af435a86952725321e397870f08e6126c1dd8ceb081233fa623c09117b630845fa8c910812328a5facc87191600dc4e6855919e21cbc3878c471a46100c6958bf51a79322e4e68473273a00dc2ac8c8b07761e0c3988cf1190f32a41698177190d33c601b87b6991700dc2ac8c8b09be341410b8643253e0762623cd23273a33c44e686b50d86192c682864308f22eae5d589c2984335e46108c469af710845af4c2181222f6c6108403185530869ce8c209af310246154d6f87f635426b5c043242204926adc57300a608440f04d318ab246d2694c55903b1349668e922b18d9348e24b8d7a99f7165c3924ce78ae615c4666cc07245630925edcbe107fa2f9a048c09119f52efe29185250ae615c45df922b17b5024604884070826349a26fc5230a4a15cc2b88c5d2456339a26ec4df09ba1f32225c5230a4a31c49158d22812327346968d75012234c46948ccd139a35d42aa86b50d864e6c6aa864b0c86346c1d685230a42149457d84a91a2a48ac1eb8c6716d2073402982110b161f4c3ed86f30e16112c692807695f7148c290852516420f9457d4d2988e6346c0008005007200b467a8b6927360f5c6aa8d150c0612a46944d319a5a34c46668d49809648ba698c4091add346e29185250ae615c4633922b1a2933ee5f9840717c133362018cf49883043c1564bf98a4214948f04bab9756148c58784c3162d2eae2918b6f899a4cda5afc0570aea0f1a4e6cd7f139a33ec9558d3107fe100c6b58bab02ea31045fc49cd9a9227345d583fd082a33324e6c9cd0d6a148c36185210a4a478469883fb07f235e46b592d7092a4ea43258b5f1ab62dbc1f283d71a3612a497193ab899a2bea9d4c9cd093604f45fc4ccd999a34c25afc9cd0d6a148c36185210c962d7c6928b2096bf148c29084c516bd) (ReplayFast.packedGroup 6 0x4fa61db83b309614bae09c8303235a376e0eb83b70c22153a3cfc32f25d607943cf4cf79bb633da9f3c1d503a6356a9f2c45709614f8e2a793e188ae46b2630cc61043e4cfa8e0c1c30dc6142c8e0831b26e14f7e285836923821fca9eec56707c14f6e643879119194f662198c209b83085c0ff8dc08d0f1b4499683690c2e1a1a9ebd3d71f5207fc7fc53d7842e082c79d4f3d8446082410a8f3ca7ab1b8c0dd850b23824cb29e9c51124b54f46220843714e54f2e3ac93caa79f14a49e6c7bd0f721d749e5c76305ca097c1a653c982720c0a9e3c4cd11ad4f168a582171f594f0e26288faa78301b411653bf83ca08aa9ded2711479376e11182151bb54ebe5d585e9170f2e1c6edd3af1bb63eea5d5cbab24d73eb475382c31ed528c62618a3099ef33dc93553bb80c210aa6edc2c305ae3dba6d9cdb30582376a558c32b06222ac29dcc1c516c54ede51e84cd12e137e66fc8223042e36c29dac129189d4ece26689689bf33ea410a8df8a7631b8c8e08778a75f2e1c75653ad845a079419d8230a753130c58653a7821604ea383c0310e0d4e4e1e585daa71b464c17f9387822a06da343c6870edd45ee8bd8e651cb6100472e5383806231b402a8074a6eb04e4180536ba71a1caa8ccd19901d134062ba8d0098ef05e4380474d8e9a31da9aed0b1057e3ca267bccf71b420afc6ef534b807607629a3c71f0252050a72bc2c11cad4cee91591e704e54cde59d89df2663130c59442078442081c79e5315a62a0c9418688daa62b247418588eca5f74bec192830d13254bee558830b13bd4bde47b843911fd46068c090df0bca4372974ca1d086628f2971c32d135d36f69718de5041636f2971c22304123f7a96dd15d06054b667cb8e3108063e8295fc9711486131451752b392e2289c2648a3ca55734747cb840f1c614a9e22c8028a53f483c4ef8b1b09922cea94dcae508662b2294cc9b115ce4a4e2648ad2a50705741af5271899a290a936c06b03ed368e6d1820b1b6538a60338e289c4f105c713526b99ee36da6c3c6dd0376361a919c93908662562907d20f13b2131c4e0520f899a132c58a5209930e133454a520392b2257c8f4c4cd11d546d646c84cd122146468a585e5229945a62f29116a2cf459c2f485e71e51459e78f85e51e39457e35986c10ca544fe02f805d06053b767d682b71ed51e2e39c878b236d38a617981f89b3338a42f38d989c533ee42f48faa9b5b10242114d998bca3ea26c6cf4904be3cea6c3d33b26d60e526c2c6f5079135fe0178dac9af315cc2c44d6f835e03da6b3c1c9074d357e35986c10c95356e06582729a7b34f418f831d13bd34f65758325135d34c650a8a43065625c2695c617063e42ea692cd251f1e10247134d25883610047144d1d881a10547134d1b9f22106c7154d17833a06a407b473fa25244fc2018e948127097c049873f1ab534460e2817a9a13074c6c6442da3ce10b2682d36525d133ee35d92b299cf034c97b4cd3850e4a6a40bc1bf24d5152e2a5881698b318cc62c46778ab619da666c4ff2661331e0339168997310f495f4cb5837e49b2409d37510252c964e48b248f6f07043db4cb3806e0762654c557246530de2a98c369947034c8b34c8d818a4a9a645c3712525321e0a5928298fb06fc94c4c71838249c25e9c6ef074d04d609a8bd298db00c46984c278422309a25cc633097131ae1b992028ef31b8c3bc4c67819a470a632c521232106b60d68c6a98c706740d480fc98c34cfc10982211b65317e24683ba98bb139c1f94c598a9a152c8ca802907a612da62bc1c525b1315631d92fa98a3071c9a54c0b8a1e302a627c62505d1311e1b88c3184763502615c099012a469a610c52926061092605c455180f054c2794bfd85960b3c6db4bf98d821aec309922297eb069c0cf817c97c701940db4bd383d60c025e3d33f044b087c1129346978715cc0f04bab97560afc16b90aa97573c841608eda970f2e1c85982d71db92e1e16082bf1e552e165e9803496fb18341564b638a4a03340db484783a60ecc2bf865e908b2114423854e918f231c26188ce96b3070c0dd89da964b460c4ed9183097e2c925a6c29705b52bee2d380a50a220fca57acf1b1f4e0b5c8a3480786f247ea3ffc5d10a9d1ede14380c1088a4c548fb47a18dc6201a381c0c3087a170c21247018d661aec34946018dca192a2cbc4fd23ed150e2e18d80897b0c4c18889da88d70b5c1618c1284330a3407741cf95ea2c5421d8944835b06b400283c307b106b60e78c61000a1ad436181ad170a12f4633864b08d6086496b9382897b073c25e8c60835b06940d680a90122046c0be8091023602a40e78c61000a1ad4361854318da334c325846b0431150e0e7840918c1086624a854315f5073e00283ab09be4e1c62781cf17f22e1404882190b2e355c63685530b2a18049bf849518e2319408384a90c064d7422846019aae31b45fc8b85083631722cbcbf9170a024408d81a5035a2fe40be45438952319225ec3f918c511ae3218c7088d3017c11383a985da30c42a083a8889710d450d4219843212342478d0484330864239853908d2159c9bf847b08d508662398219008a48bc9bf848f089511ae6958d3f07f6357a225cd3d1ade361210cc473000a148c290915f08960864235444b88962d8c2418b768897)) (q (ReplayFast.packedGroup 6 0x1d6a455c5ad26c11ec655194488e33262c14189b2829b0da41b38ab8804f1acc6288955180a009c4d6943311d1009ea3b80270b6e22aa013cc0512aa1acc628883128fa02cc05c887f232650a4a3b85c90b9a47542e586bb0b7a1b0438c88ab049e09342da93272446009c0a69281044e018402d93ed281a1ec20a6c0b9016630144aa86b318a220c443f94770b6a464c12786bb049a4c9c01385cd0b96172411681eb05da03640a6471992aa1acc6288c05285251f4a3b84cb12864fac42193e10e3121fe43f882e915717e4a3b47b1a7d222ac5638a6915d22b7456a8ab5070a14143d848ab8506506243fc8a7050621ea418c83110fe0a0c455547f8c4e1f72a3ec6b318a24b3a9f4c6dd27d151ee06180c114e550a6a14895aa8f30cbc118547792aa30143598c51241951d621b8afea8e717a42f3915aa8df0b4479052cf86764b3a5c4cb8928de2b42a38d45505062a72a37c28314fd5196a328924a8db437432190e0a8cb2514142890ca80316642dd49558d663144a008441280251942e689550d761acc05c80b3099a1304263946d0b6e0df434c851312fe0a0c4d3546d838216f4360946f0506030442089b3134a26a4285946ca8df07042de86c11076262c4be89810a16030ca36d33d07865142a35ca6f06ce294aa06c6c90d761b1c0a984f502de06daa00c955180a1b0405c80b3099a1304263881b10322394a0688e2a5030cec94080290546153a0a6c1d3016602e436486c700521a742a7814d0232117ca005469880244c2a33c15106e20d6aa23d447126151963598c5128c9503699e919507a65032a32c955180a50b2a31c367156d51862dc854ea59f08c4115805f259d512e3f6867e95472a8c147944aa7bf10fc4965303925e258c99581c30dc64f7a4aacc050d6625544768c51283d255660286bb0d6625546289161088217242e691d52526517c2db837d0d294a4e0de86d527aa142c5368acb0a521ee43c78c8d15c2054c27a850f252525560de8c050d761acc48a8c5122c224bc2e686e312764cac9ea89630b6e0df48ec869912aa13e464693030a5146668cc8528a8bf2a7c1418aeea8bb0c945e6545b87963152a2cc4c52841515e08b846ea8a7514c497832511bd514e18e831f11d92a8ea298aa2a8ab2bb41438a6ea8932464a24891aa8a70a1c52454518daa3082a27c2bf2121210e4178831244520f642182831079513641982851049512e1418a4ca8930a144835447922e0a144b054458b5a29baa1cd161241a50b62668bcca84350b4a1c890ea41b4834a10542da88a0a1c1418ad6a41b4834147942ca88b29941478a86a84350844ac5439924e0a144a6543385062612a14ca9705062b9aa0fc9b105062622906cae505062a528b0d41f22c22bac1418a9aa2c34584906541fa83e257a5e6d429179a237c14288d8a85b0a1c5345429935e23ac1418986a84726144ec828711d1508648882851255507e8b0892e8fff1b043ff85d4a837506454b84c3151150662669409898a2a12013c6c1284e0bfc0139222a7ff031413453eb8b6a17e29f4c6d115d14e1e36486c702264e1a602c08918094f7612080a6a503089c19d9193060549e617f8227060546fe0509438980b1acc8df8c0524f247d2602d1bf180a16d407d928127fe02c411693dd03a61b049f484b52446119462c53dd845a17349f54c05a37e1664a1085db237e03ec058928107be0ecc1e78231045a074c8b5802927ba17546029400a7e342ac15c8faca4373e1484582c121fd46fe359921b27e246fc0649432a43703ec9ff92810bf21b0499893e9243612dc25a83cb07a6507c2ed854924ea11648c383e0a66f4cdca0c940913b1506626684c516454cc6a11933128325024a145331a846506c998942ca847508ca0c9429098226a41428980a83313342629418a847506ca1684c32845009e01382aca88715dc1ea50fda1fa179487d544188063c3a7b8ceaf05863dc2a1fc0cd08553b7e1608ede980b1aec360845f0c250c4e4c98313135d2ac65588c04a87b019c967543b88b212d2a1cc5a3048d50de0e280b701ed50d601082ac9adf067c6b7542da85a277aa0fc535283d50ce967822ca8630aec844542fa1763b8c1619084a85b26c41428988a8571aec3598694a85327644d682851309509e09a854aa67b4fa499e47b18c461ec29ffc19f27fd50960ea8254a8472a241428ad8a833506454254218af208b294dd29b087e10d4563541f8a6e176a695c3691a554b3e36486bb0d8e1acc967541d8b420fc2a0dcb3b15ce0a1454b541996460a1456a4097812e02540db5417888210cc47b5415852e4bba967c57d03f526f626089bc908b1304422419d833a4b3a953c3b7254d502e0d4835ea5071334a0548a583aa075c452928311294ff60cf93fca827049c1815411899a27c2a07c43914c1503695384b4a817132c56754098982272a9f7c50f27dd501e1828228a61f07540e981d7261d304660883d8a80b118430947b18a3e321c32e87b0a807101c9525401a5ae0f829ffc1af01fd4ff60d780fca7f31aec36082a127f20c0a9fdc45709694fe60d3835ea7ef0f2c25853f583a6075c17e53f386061f3e8ae91ac8f631ec43e74075806201d463653f1865e359a3ffc3cb27c917562ea87fea7db04e49f68c18a7df116c60353ed8c220c0a9f5d22b07bd) (ReplayFast.packedGroup 6 0xb0c711407b8c5e12da03cc07b000201e24f9d49113e624041418a1497132e24a324d619ac23f3410d820f1e5d0fd62ce83f4a92715ec3665491a9220a3c14288f0a92327a414388f4a91f4d94014922900be09e2a46ca1712060a3c5214fdf83fe084c7ef427b83a609eaa45c1bf1b8151260df83969ac34104a248f4e8ecb0da436b8d61265906260c481870ec91c663b8876d0eba1d8c38c82e8a913144c34d54878f9e46c296dc13918aa46b490592daa90b02a412b54838d5e1ae43255481a096411aa3ec6b90c0151ee35d86af0bed51de1a082fca8e31e543a547e98dd617f22f5c3e50b861b4c2d685050cb217ac3f4876b0f2a1394a31c1910845517e2b385baa8530ecca14545784da124aa07c6df0daa2bb28c1c281281d44e68c19138a8ab27d41428a1698bf00bc62f4cc78226331a2aec5650ab94fee31993faa76b0c649da53e58c664f9293ec5c724f94fbe2af8cb2a7a7199c9f753758cc64f4a936c63b26e9482e2bf926c897304cc25c437586ea482a26ec51b09b91a76023869c8e8f0e143a34fcd9f9a08047ae5449840a3f0aa14c5770a9d44ce8998e7f9cfe103420a83fb1cd50ed61da9429081a105472d54299cbe106c85f43b5a1be431c2078e64804717641da80232839507e1fd90bc962f10642058e5e955f19143239080918f2abc58b4845908a231c4264845908a212426288c2908b133442253e988160fe48274dcd9b9a122c2468ed2a21f16841f64e7f9cfe0ff4207910e9cff39cc1fb8e7e8047008c2e94f23a7ae4fa2785ca3f145a13144b7480f901e3c2c24684771e4548fe91f8b14a05b41f481682c31d99124e02f8492a81b069c27953d187fe39e277ec6031df938d672482051c6941269e89048a5d3104c20c905088974ba421f844aa7db09f41458a7ea7d33d6483882051f954f467a882051f894f2e13e8a74a7530ca44ed5393819603da91fd23f13824c6625d89caa47f13249d45183a30609f41458a9496df2dbc5734db98dbe48fc2f74da39b4636e289cd13914254c164b88969050a2592981c9f913ca0a144fe4a31946225cc260896c9463133451847eb8fd63012967c4c3145d4ae625f8a2ca5332c944b58a29099a2892941cdc7208208447e152579bfe487e6e7821d1ebd370692a87eb8fd62c3a6d1cf3d1b82368a8f1c9eb141a0a145134af989862be2872c84b118a130c466485d9072217426188609dd73b94779847f1dd543062ac915a8abb15742ab8fb88af315642af85652249124e2bc81f68907120c249848121c9120e86484832181376630186051bb1373682c848f1d8d36e61018dcd1b723692101c20323c63cba101c21d04063f328dfcdcd043636926dcc21d040a36e26dfd1bf1bd636ac1028dbea37f46fc7c482111e6946fe101821d1fcd460e572828114d144e651e828513e144762e891cf287d3236646912908f24472646c4770916454a621c61128ad2b1601d8d9e90874a649418ac4897b12f4421832b13213016370839896df2b5426289ac958b2b144d64b0f8dc217ba56ed21f0bd92b1626389a6955f2c3c26189c293931fac92a49bd96de27244de89be930708f4058825492c7045c2514955847605441b8835c85431414150493b81964ae243fc3631589210e25e8aae907b14a421f93189063100c86747d18aee4e4a3c0c50b0a511da63b687630e324f2a3b2c765189d168e36486c70b46091c8df809d036d0e061c08625061a0a5c3e887610ed21c6e6278719831e0d3a343d471051e51522e4c78122721c6c20e8419221d0a8636b8365190e495c9b040278d6631444aa85cd0b96172435d945f0b6e16d415080270e32507ca24883d0da21a1c420897b135a153c0e084410a1614a43dc878f191a4a944d583e31886116c2309183134d1a1e3598c512892030ca0f86d1107a1aec2de8283037e20ec4c293d10a9e142c29487b90f1e108c1f183e51306310c22d8461230625fa013c2a112aa517c2da85b70b521acc62885cd0b96172460286bb10861a1ca14883110fe4fb49f48a69158e153c21b80270c2e131455a8ad506ce196c34088090f2a32349528add07c61184621484385422554a2f85b70d6631442e68c050b7a0a0c9e88687285220c49f693e9004e258a40dc7ed26c11a1e150895528be16dc49d42a192aa517c2da85b70d6631442e685cb0b92301435d82a111de237c474881b11b223b447088190a161b440e184330a9e14a43dc878f254a32341f188e718864fbc230918311c50a863598c51180a0a84a06892a85432554a2f85b50b6e16a43598c510b9a301435d945326060a844ae88430d0e132c282894327de2542150cc0512aa17343598c5128be16dca2984cd2605009e4aa85b50d6631442e585c9004e1aec0a8837106b650cc2a782a1259d4be61be825aa52713244a349638c2e51ec141932d06d2296453987750ede196c3ca87ed231a1a042028422927713340dc86b318a225542e68c050d7616f4a14844112c624ec97c92930daa142c1f193050a51517e2fc8954a6074c0ca145293a85211049498962a89325f414189a49bc7397c0708de2a8670754128493b927629dc1418aca92c7517c4b1542da2ba306202bc05703c55036266892ea7db2ba41418a98a5031f5412a4aa386d2518a4aacc050d6631448b0920d0d663144a1647658eca)))) (q (q (q (ReplayFast.packedGroup 6 0xf441e68af092970ec402483df12960a4422e845b08aa2bc41e785d5012a00a2578c51f0a3a146457b494b8a3e146c3ef83cb08aa22ca3efc51d0a32230a350c4d50d4206342408045230e0f5c23984130f5612543ebcc4b0f5b1bd43cd9397089a343a3d5cd13272e52bc66246a189aa14ec0c684810d4248f46a484730932104c2d747998b36167427745af8b5e354a3a8cd7d08991a8626a848108261a84239871d998a11cc3d3879b089a1aac24a8bf105ae30e2355cbeb05ae30ca354c47316ce331424a87a71b062d82350c4d50a760f7c0c68481230e1a8428e85190d520f2c58546a98a3e146457946a187fa005435080e30d5232ec2478bde8d5302a428e85190796252c0e291ec8d43123c5a24569891e2fc229dc4810a3a14642b48d6d090e190c26784d50f4e1e6c2268d5d031a1a8424c853a8d43461c025853a8ad313540c68481247a14ee5fd82d71889135626a840f09aa14ec2408bad0ad211fc226879d0f5248522b4c56907ee34d22b4c40b07c635742aa8d6d1802139c2a38d2117f600f469d453b8902103c205856907ee14ec350824f0d5230e41698cde8d5316749ca8cd905a630ca350c555194e00fc01e8bb9187115a61fb853b174a15a45d0847f0b5f11343ce87a9198915a62aa84e7091634ec578803d092e2dea29dc5551ac630a226accfd09aa2e446448d73183d135666b84808523147c28d851d0a322c7c1e58afc831b15a42b385f9031909a62e6936283331baca4a418d987e12042b487ab0bc6147c28e8519031a2c8c7118afe831b12042a885370ad230fc5c687ab0ace06342f1853d0a7610441fd8c8f1936026c02493950a3a146459183d719b906362f185f90f32328410b86ab0d5206340cb81990d42147428c86430b1e1f4c3ed87dd0fae467c3d687310ea21f7c66284d505ae076400082cd05a60b0430e81430b5e1c7438f852d0b2a19843ac877105d20e540f1826905211e662f1851908220fec61c8c29239e4e542878c3308f22c52223c51f0a32039c11184470f32163a650c51f0a32039ca538c6c8f572e342b38551188a32842f482170c8648542c787ab0fb148566628487091e35b40ba8bfa998b147428c8cc4971b159c90a841508222e045d282d305ae2e340bb8b7aa42b31145d68d73194147e616b8b7a9897147428c87a7198916162b893970c861bd42c24c3f8ad230fc5d48567082a35da61fc569187e159c6bb8481082235a40ba82d717ed15a62408c4b0ad233e460f8cd7172232246b9c51f0a3217a467880e5294d335e6b9824f19ad35ce1698c1e99bb46542594c4b8902312c66e8d729b071e6c2264d738aa2102c61c8d63807e34ee28e85190916190c69d83ba99bb103c66e84810aa22e046b18ca7007a2ee60ba8bb89ac733745c0853718664e541fb8c289a774ccc2674cdd890214e429b8551007e15a4653840f07ee0b4c16b8d3b19b3093c66c939519b934ee5d08b7b1a062e62625cc4b09012c2603083d895e3147c28d851d15e24b245844d21892e4852681c497176d312e2a88c3f007e329c2058c4a994f11fc6534c4b881e0fdc6254ca7877647e42264c4b8a6e2ea46b48d2f272a3562600cd6d175a34d49ca8d5c889b146c28e860308992ece07a8b6296eb026c014477f813200a2240d4a91802146c28e8b751a0600f4207840b081a0fdc5d98d731b0634ec2ce93951ac6041c240844f0df61dfc1dd856518952dd66908b75295230046538d632597147428c813d08f61344a568d7d8f361e9a653cca70a6e159c6c1841508220fec5d98d73272a34ea653cd7d0762329ca588bb30092461c24a8d7308220fe46c18d3b0b3a4e648ea809b08ba115496554b1882a0ff42098d831a7635cc2ce849518ba00548c34d219afa0ec4a548c01008a52c48c38d211ac612546b9841308220fe45d98d831a76026c2ce939923aa117422a8ca72597147428c8b2311864b2aa58cd7d2952300429b85671b06105420883fb176635cc69d93951ac634861eb8d2108f64e5c68694aca95f1eac3c44095812a026c39d53978a3e14749cb54ad8a361474083844e994f17a465354ab822200a2965d2cb005152a6a5494ab1a7552a6a548d0307f60fe4a5754aba9622ecca548d0300960ec428e8519013652b4a598d730822360c6a48cbb07960f3c09094aaa96752c40ba8bb2a96352a46818415082652be6c1939d1ae552b6a548d0300960ec428e8519013605d40af8d730822360c2b38d492732167465d81210932319427985bb0d724b2c25894ab918600a23ccc7990fad52a6a54840f176552a620581751ae5529e22387990e55529637483a2a94700740f582a6a7631cc463652778dbe14a23f1c1c3276119ce2d892768bdf1b7c22285190e9619843a487c10fc61ab48fb86730bdd45962e787e8995f02946574f67a2ca07ea76ccf6705ae0b0476c4e539c5a0b0472954a18c6e12da7b3cea105863d9aa4fc60d0551034e06981f8a93b33c410b872b0e9e0a423a6c74d0521526e090812324514abe18382970ef24abc1a64267818a099a3fec5c703ba1ff2a4cc62d0c56153aa30c5b328c1525e95d82492495494e0df9252a5b718ec96d53f382724fcaa4ac62f0c9552463179465879646840d7842ea4a7494c077429985320ba27e6c28f1809388e1e583de8d271b943494e059c0a) (ReplayFast.packedGroup 6 0x1c6e82c8e4d081e41d238cc719081e106c8a64719a252105488c47178e2e103c20d91488e2f449420a91148e2b1b0424983008def16741f946f3a74e06da355c6ab1cb6397c1fb8e5c8d571aac85f83fd21791aae20788308d53114ca1246839db2426415f8f108c13103c20d8faa86530ca497145f593be0c9c57545dfa2920ff489d44d1a6aa03f2229c5490a7a16ea13dc1d504f5113e8d68238878b3154905926c83c31bdc0f042d9808604920e5c1bb037e23a20c9cc3b139a15640c981cb1a8a17a464e41cb839633d426f85890fa61f7437a873103b231b4000803b16d22fcc1eb939b1a2a2dcc6aa41cb8396148429291e11a8a0fdc69641cb974e024416b8d74832f12a49c24193939a085c64e4189887e49da0a4c60308a5051e2b3938e828b156410e8c6d253a1cd202cc30d052e189432d86d10c2e1c642fa81890eaa1fe440187f3169a0b6432486830d02046c01d81cb0912154c27c81970ece46ec1a7834d0322063c0c98145028e05242ca8c4f07021d7c3b085df0ada199c10e8205078a047c38a87170f52142c26886a90e4a1bcc30484a900b10f1626684c50d520f143c487870df6113c3e346a99152071c350c37702fd0f161e287a30e46113e2278608878b1d14008823700b2171c1e2466780762f6a0cbc6170cb61b4414b830d0bea200c34086830c4a1fe432485530eaa2d3416c803b0eba0b9c9da8c4f040a15cc0cb812d0702177c244811f28fe16220c4c30d052e06222fac7590ec61c6a2d7c19f074d135e31784b0895b071405b81808257133c26b812b095916166c58d91058236222b4c1c9101914761f080411cfd056e0ad85688a3701045ba45178c5e1bb432944ed86ee4a82240d1b1188646b2230c1c90741116e19883a287cf14ec2a783e709e911360ae866d06b50fae31791a087b70f649bd83de879f23fc2218a3c876f0f2c30c4291888624ca0c6c6b30d625192086c10d09020f3c2fa83cf07d60a4428e8519031a0edc1e58b0b0a1e12721dbc3cf07b106361e783eb0522063428b851d0a320edc22683db08c2230c585845d08b61754214842f07d213b427381a103664b54252444d876e0f3c1f58291021a063428e851907960f344618b0b08b6153c1f38584879f0fac148818d0a3a14641d886a1089a146c1e583cf11862c2c22e845b077e00a42ea83e901a21cea28dc3b10a3a146423088c31616117422d83bf092a1754333842f07d21e62230c46108aa22fc28d444d87d6063408682910d42120422683b10a3a14641ef8b6d1ab24b2c1e583cf079a2fdc4618b0b0a76126c02585af09e60fa42b4444d8a3e147428c83d7264634646ac844d0f3a1e1c3d483c5236e133c2b58c690c8a49741138cce8d4312040c6810d0d5513be025918687d7147c28c818d021a0a4428e8af7116a22dc35086a907d613bc57984810d57121c2478d69247a2fda277c455077e16841e8853b16da356427792cb09362fda1f5c6a90d42147c28c88b7116a147457b8291021a06341f58af308aa0efc2d083d307a214ec5b68d5925962fdc91e84f3014615a60ab802887d71aa4350851f0a3222dc45a851d15ee0a44086818d09020f7c23c83d307a23564231846109ce153c1f580290096121c2b446a987c21a86148810d031a1a8467c8585081a103c6bb8b6517511a8628f8519116e22d428e8af707ae01148c385a188aa4f9499784b30d7218dc0d391950a9e0fac27b451b8baa10a421783e7035e52842a742918a3e146c28e85190b422c7c57e82910c3312cc25881af0d8210ba2fac48b19f1168628c851b1192147c57e851d163e0edc0c682910b422c443ff8429085e06bc066809f234225441f986b1088616742fa8b2e8b43146428d851f15fa0a449918a8d0a3a2c7c62a8aad031a12042398619165e110c4a8943f019a10bc36085a1223a12dc1f98d6f287a00540449187146a07742458c5a8c33147c28d851915fa147458f85cd292218645984667885210ac35d92e48b5f13bc27886bb25d9161669783f719f114ee333866b0a9d13562e6873a888f033421743c181460fca086c481021a10342f18555031a111c1fd84d5082214ec2c28ce51a0e12541e0804507bd14ee2aa85851a2513562238481021a103435085af0a7613522d7c4870fad111e240810d081a111c35085af08221352350c51d0a3233bc32184790ea2133a2d7c4470a770634240853b091e11e491e8bea8a7712040c68cc50f4e1e6c226923d0d5513566a984790b5d111e08683fb090210342088415088e33a46798b9109ce4e542a38d2117aa0b5c60f4447821a105420883fb0902111c5d28b99092a139c6218b8105822e2a223c10d0822120432185e30aaa0634024918707ae125435484471935043624084d50a761a8408692d71a9247e45c0410d89020634239810d09f248f438e410d890211cc086818d07ae1eac02283b1198a1e9c37a87ad272e12645ca8bd9058632c40eb81170c221f7c578845527320fe468347df8baa10a4217809b0f330354014410d88e60ec40c68481198a1e9c3cd844d129612845d087ad00960a443cc8b45079e0f2c1e687df0a9e199c8e584ef021a028c0144b4595e2475427784f10d72069c25a494b890211cc66287a70dea4e5c1d8818d0932252c5d28b7b172a0b0c5c583f903ae18445cc859d0a9e)) (q (ReplayFast.packedGroup 6 0x2e561eb8f951f5210347dc44eb87ae13ac9eb8b6d081a2e2a5c8c1d5014a00a25c6c11105b12e2e5c5820b042e3cfa5c5cfb903fe400a5c0c3fb22192dee20a8e3696eb18c418144eb87ae13ac5b6848b16ea082c0ff8fba96eb3d0410b900496e7190c7f84b69a7da298c1408ad096c31bac6af85fc89a3043c02181d700c20ecc045816b02e61342275c3d716da4f5c0fe80610766103c20583f716d22d9c2ce8b610aca00fc10b81ff0776400401a8e390ef64e54020809b239e1e6c7ff84d909d62dfc7ed81d70052044c5d9808a96c30f5c5b68b6116d207f40308041250e022a5b6cb6d1e6e082c7ca4b6d842e07fc7f64b69a7ae103c1fb8b6716ca2d8410b81ff1c712d9e5b3821703fe3fca5b3cf9f04163ce23c2c5470f092d869eb840f1c3e2d361058e2e968b0ecc1e893e28fef1fdc5a68b4496b3068413c4b4d84fe09f44964b4592260a245354b1f886e286a578d1e912b12b763ef84cd28ea2562556c0cd018e0fc2232c3b307a204cc25a84650a9d274686e840f1cc5269e9e388fe93372654799820b1ef9265610b8fde931f3df43218f809297173c013493b84b6026412945ef8bde269a499c6b10d8217f2464c5b704a522fe2e69442916f1b94a3e8694915741d42459050915334cc36087e8909f033426a484d8c5e12d22f5c4350bd51fbe221930a8f4718ec9e4479da0620afc76946838d063e623c2c23f0bad113e227922a875f0ebc20d84152121187e2ff82548b57005404545518f0a162a274c5a509d20fca1e4ccaf0e860fba1d7c79d109a1054204841d214e3b6c850923d0936154429c90ab21522edc852800f895215c41d5864308f2180c1d7800f001a0f243c486f50f0e1f843e987c70b56187a3cec415083a102442690a90aa6429c76d90a1213648f424d83d70a7242ac6eb8f6b043a190c9f7872d0e521f8437c858f0b5a205423c8bb721490ebe30185710ab612a432184510f3a1e6c37c87ee80230ebc02a84a900221e8c228484d823610545d547b389ce11ba3cfc2c105a60b5c76b47018e020afc168908e8e033c1415c8ee08dff04a437f93b4869f50b48d842e7843a4e0a0c7c18f120a0a3c50c418f85160a34498418b8e021e7c0c5834f13be063c8fd89b124ce268406591a704f20a2c4b9823305cd1e7e1a789df031e23b414788b68f270a5c842470186fa063a1cac52325510d3e32a818f831e26c492f88ed051225cc0c5839503420d3a1cac18f1362497c476828912e60a3c4ef8b5913c6276c36a8793035e035c4dd843b0f3e1c0429487c50eee0e540f288a88e0306a4427884d09f214240be949b13850e561b4818b109e213413a82330476268432d8395255e265418092e10c6a18e4380479fa4be23b44ed80d7137610ec05d818f13620a244b98b5913c61b54054850b0a5246643e2806d0eee22a49b881e5280d1e4e0c5834f84f2469c932823305ce26820c7c18f24be23b20c7c9e3069e4a444d0865b031613b41bb8e8d13be0c14146836712e61e7c4ca8297031d0d3e4f189db09da277c172c50b23ed063e3de87b90eba1d8c1a7834d031e08cc17281db04e91c0633985f68317062c4ed437b8a7216ea0c5c18b13c61c04285837a8e0322ac35983610e0231444d8437b8b9e277c2ec89bb08721b7c359837b0a521f143bb879309ca26c23c9c18b13c622ac2e789df0d7649541b28955134113963598c5086f7070c91889b0831722ac2e789df0bb226ec21c85bd06f622fc0c585a91b7207040e188ed23f626c20c5c8bf06f6173c4ef85d9137610e436f86b30b7a47644ea814b18d626820a5c3e50cba052c64384e50f66062c3c98422917f0dec35d86b309f21a5a1bdc8ab06c20dec38089b0916f48ec4d848ab8d6631444d885cf13be0a3c476828b127625ca380c9db0bb226ec2e789df087216f45ac92491b8216a42e789df0b5a278c27c870085cf276c0ed81e505ce26521cac39511da4bc44dd843b06c60c143f1850b0caa278a351c6e70bed0e56913924b0196276c0ed81e50466265417389b103922f4ca4b822701ed0b9e14b836316b21b8c8c292af072a1a8c3b8875d05cd13b60e384ec91530e3c4c693709063129462e84a2901b04e431d91b1060607941a048039562277a078c043295503ae075818b01e11fe624484871da51f7e3ef89d9086a26da3efc43313a11f5e244848f1f6d1eb631a87ab86820c02272c529258a13923d4c6ef07451e661bc94a48ecf0b0c7b047618da622aa13bc05f04ed1d7e3778d668eb3173c94645ef8bde270c3aac6ed18a11d462228add23ed17be0e38377254248ec4e285ef11c647d405b86af07421d44197898f00b2266c0a89177264e05ec12189ff0a724cd23a8c1c706ee4a844e085ef11c61d444bf923b12d60a044e0896b0b06271430b90808ea3071c1bb83a123ea1acc05b92a1138248ec4e280cb27264a4413c86171336089c1b3896b0b06441a2f7c1c706ee4a844e0923b138a17bc948899b0ea225ac146861706ce41323a8c79f131e01661b380588bdf26fc62886af038e0ddc1d092a1138248ec4e2897f070a17141438751065e185c4c7904d0c4a0d9c2f7899b258e48023a8c1c706ee4a844e0897f050e17144df923b138a25ac2c1850b1b01116e376845a8e3b0cc431886528907120c77547198e323a5473a840d1d11) (ReplayFast.packedGroup 6 0x4574014837112750266011822b03ca2aa45c08bb300420f2c32885f901320f241f8815708c619ac279850f253d02665c08bb30266008c11581e52746022404383cb0a46194404c8ba50bf20f5c03083b312362c141b0825b04a6053c13581b70d3a05bc9078459093d2ece1d980610046021c5d280290456079449d823d06c2095428d891b155330fc8c0491b804608ac0ed808917020f2c32880990bf20f5c58292fb15522ecc48d88eb1b0e24b2554c9b91552361c5644b05960a200c4af8bb3886e42fc86f89838802433a011cb810796008c22782392362045c905806122ba260c11d923904a9260e5d28061076602144c1802880472e04328809900c213ac001926d002e022c2fc83092302008a5c0c65101322e9403083b317021b04a2185d9004e482c2758003002e00846344b818ca202645d28061076630ec27580030456005c0108c451912313c1c5927f170204c42bd829f022a0f549788bb3250132266228c3b045613ac04c85f913e64bc4643c5ff04e9311661d80030042005c11584eb0ca202645d285f900c20ecc62283d50af631a693f8c4f8bf2312e1849181257d3116978873b019a27ca61dcc3b07ae31146258c4f1efe3ddc62dc40d1ef1313e10b90c521ba10348754c4b87ae4d0411082131f2a10347d44c458ca228c261dc6510bf230ec0f28c3f23024cda61fc6510132263261dc0890ca202642fc8bf0987313245914c33a2a210348a04c2b91d60a244d74c2991ae25a41478970983f11645cc4ba583a600940014b998266213256ec62f2875179e5e68579899248322aec0a504a904e62bc855d23d50266328813903fa02641eb806d0bce2b745d28b9898030ddc7464ba58aba1e642fc929f266e11cc1e58ba5177a3de43238fa8974b257c5a08b0501862e945fdc37704b52e9659d86d513be06e4054850b23312e662fc90bf1f2244542bc864713be163c09f87dd1e121cc467882c51cda05cc8784add87ae026409c81fd0bce17e499b83cb15ba4c922f3c5f91b3215e41d0803f03b21cbc38783bb090a2c9424683cb22ce00e499284cb0fbd00e61d080390bca2e640ba9142807345248a2817500710e861d085e922d10e8688a85e7224904e604c8061174a08e409c839f8dda1c7209cc239013217e403081390c76022c5fd9336827301842bf8753047202641c3813907460e9c0cf82ff0116005c020825528ae0d4c5be4139847202642fc8b9117f60e7c09c9336873f02645c8804117f6095411c82ff07420e7c12d43a1874208e42fc835322ba46b499b4bfb808636645fd918081330e1c1d98085011207246b386b10d661ad43768c0103a6482c11c80cb23fe493c615938d0131300604485f909d6000c5fb8d99230228c409984b502222fee165916697ef0224011d3bd00452fce4d9836713312fc68b0945917992fae9068bdf979a130ca104bdb8616293a5e9d48d17a60a34145892e97a7257c1448aea944f25145e98a2697b32f6477a848b1e092f66246848f21e52f5697885fe97a70a245684bb9851a0a3c5064bb7a09643f25d6d2cf14792ea651789ed050a283a518ca311e152e9e4fa828712052e960018b95802e022a5c8c06101152e060128021002e49ca297c48d09163cb2011c08912e1000e0018b81081a008c5c085e90006155c2758061076614bc79f85730b121f4c3ed919f0e1e103c71880991e96097c00383f708160eec7d08fb508ee146c04d8faf0a923172297c0231702000c2ab84eb007e14bc1dd848b200e15cc6558bfe9703008c001855709d62e047d5803f26ce155c01c83bb091a121478f817522892e062ab84eb07ae17945c08f3b0ae616243e9873d233e002c7a480991a352e062f28557007e076439787290e1e1be41dd8589091615cc7fe477f8af618bc1ea40398aae3a1c01c83bb09164532001c02307ae000c7f791170ae61dfc80f80991ce63e5c5bdcbff253a33c23bfc02307ae000c7f78573222e13ac12f8f970af22ffc3e987dd233e1cc400381d88133075403083b300821dfa001c00307ae02640ea8f9116f616561fd8f8e813313ac01185e5000602642a985730b121f4c39e919f00160f5c7a3400b84be16545e1800b046d2dee1eb8f9100c20ecc28d8d1c81330f5c79b4003804617942a984eb07ae000c0ec87290df2163c2c4857316e5000e01d83b300c20f5c275802316f601042f2855317023fac78485731722162401487d301321cf480d825f00052e0601d83b300c20f5c275802316f601045c08eb7172202cc0144b9183aa2e425c0c3d70ae62ffc3e9919f000e0fec12f8b8103aa3afc5c8c17304a52e0602080610766146c014809920312dee2a98b7b19e2076471b8e6d005615cc5ff87d3233e001c1fd825f1cd62e4471d4b7b8bca154c39486f90b1215cc5bd8fea80470f5c38b83d7172a15e42758061076601045d2802900462ef40ea85f9222a44945d385e727ce1d0c41984371171008e0ea85f9175209d49f38023222a44942f3883308822332011c54d0a7a008c5c04ba98a9a2e9c5c08ba9081a122c8a54ba988e611dc24291510f6645525d3c1d50bf244547f69125203a179c12f8880974b026c5c08ba122292e065d28b8107ee44ea5d2d46922912e865c091248e2f1c5c7488b998e2e2e647424b81881a2e024e8c9d121892e6638b840d1ce1))) (q (q (ReplayFast.packedGroup 6 0x1ba497880610f3216e42d98379074a068413c86c10aee510c975833c895f291c52084cd12e90fd6158818b07ea12bc24f91ad0f46184494882ac8a6b2d641d244af80c20ac40458043002e4a4415393ae87eb062c97885dd000601841ea83c58a6a2f02158c18b078a0fd419c82b103160f1497884eb095e15ea158c18b0bba0f1497884eb000601841d9808527ce356c065823d049a092c13c802927fa1b04a2184b5093e045c225833f05610f160c584eb28aa17ac1a085dd031613ac98283c5098a2ea22f5c5dd031613ac982945507ae0c2419f84cb28da17a48628f7d0b5715945de457b8bba2f4c184946c895f110c97b43f580c20d041fa446d87a2113e31d92ea87eb4bc4936944307aa09e42bd92de8317000c1eb80610766074c9d1857f0fce482c11c87532442062c32a83f50b7216cca3088470c6a18045e9891b24561764366869d13790fd6905818b0caa1f9c91080030afe08e40e986e90e3a113c9d783f4889f1ba41768379074510b69de897087eb4a7c99b83b3235a12bc9fd9460831701843f39221000616ac2bf875307ae0fd40c5920b0eb2173c2bf85b1101a20c4216418ba4160fd42e785fd0dd617743f3818b00050fd603087e70116010491080030b56482c12e82390b520f0c236844f2456112431d84af15524c4c1fa85eb071e4a448ae91b106624ebc901879113a62cd42668b2e8f231e4457f8abb160e0704220836719991e4621b83e522623e74a4e8e788bd717ac4028791125a2b2450a8adf086e0f9457691308f2323dc1448a37143a1e4452248f792c224e44a987918f224cb22f5c18f160a17ac145828f265a23f447b87918eea196428283e50ed613822f5c79111ea24a449183e5086a17ac576c2171f391e461468a0b14221c0c32c850507ca1e442704aa988da01843f3808b002e4884576844f24162aa49d7915d188646bc4aa4b0598520a3414588de9553289c40292b309922aa2576c46d2456113c11c920b252245748d88331253e1f9c91093ae88db01843f3808b002e488400185ab24160f5c1e585d901ae46a4932859d0b7614e441882ad08da203c9d78b15128a11045d5480d847246b490585cf0bfa1bac2bf880c95bb4f0c46b4adb92c20a2457645ab80c21f9c2d5492585162492554c95913730a24572495b8ba6153c2cf91a6831715fc9058239253e1d644dc818b12b626f2406c5b50b6220324dcc84305124a644adc5b50b62246e8d6880d9bb620320c5c18b2526256a04cc4c70131201661589708fcf01842bf87532746074c1d980850112482c11c80cb0e251e5e57489b309862b6a389c14f038a06dc07e80af23251a7634684a48ccf18c42cac6e50ca514762cc859f249d055e4b78a3f0996289204cc96b099a28a2015d1a9089d008e13682548007026492f8099004600ac001815700c2022c01580030bd20f5c020871682af089c9788039887e110c21a89368007008c04c802b00060184021808b044e4bc42fc9233088251d2001c061000607f401583d700721474045403989d607f45d28061076600e4915844f0bfe095428d846323c100e6275857f00462f8401585f9079600e4220894d02ae130c6154157866223ac262931680732c8c4ac828915ca0cc44ec84c51675000e01580230bf2000c113890108820f3a001c02b01320f5c09c8003004200e407481571f2e0fdc7d04157881a165201cc02101d244cc01c8157081a0fec2088f07221605e416890ee82af055c1fb8bbd091a3c5a0abcfef0cce3c3a01cc039174103a6978941d190d00e62068bbd091a3ca2015c09904ba008c5d283d7027200ac0fe8227000600e40ab869d0e2644540748f1c8e271c4c7f58f090ccf15cc3334713807e2ef40ec87290df2162424685731d711a767538f3b1f223ea4246803d0ae6347c1dd415780420f5c03083b301e204e40ab8f911f56346c0ba84171f4d055e0ab87d30fba467c39881d9000200fc7f58bc32229055e0ab8feb1af244520abcbbd08ee30cc6bc8ff4807304e46cc83a102ae2ef401f848503b24a1401c402b80c22e54335809900460f5c030800303b615fc8f287e701164884015869d0e261c5c31f926b0272085c0ab81d9253a163a389c25b07360d0234ece29071a095413581b704b6059c402466b80c248e20abc1391b320e848b380e9891a2ef204cc0e91b320f5c1d0803f00460264001802109d62e9409c806107662ef40ec8477091a121439791670e1e03c401c85e9186503a6011809909d617e40748a3d0bf2008c04c84eb01d225c49678023013213ac2fc80e902ae000c099866b14862b74959466b8c7e0cf2074c0230bf20f5c1e1806d011219ac34e89cb130e2f3447583cb01820cd44dc942313be171c21d81c10db61094610879709f21c4c07480a910091a763358089004602640018021002e2e942fc80610d3a0e1c19a81c712360ecc1e580d923b9246e59484cd16451a762fc80890cd6008c04c80032842483409984cd0992458456e8b888cd7022401185f9094e19ac19a8bea8cd7129c2fc933682af008c04c80030bf2127c0ab8089065e0ccc5f841578046026400184eb0bf2055a24fc7a3022e46b20abc9710262055c08b91ad17590f262618a3c82af0c0c3d18631257d0266113920a80472e9403083b31702008c043822b01324e848d891ad022e) (ReplayFast.packedGroup 6 0x210426188a290770a5c0398dd6903f0bec34c883b103e20ba41dc2fb0d32111421e88b4903f10e441343599fc243ac1028f7e84f7075c0ea835706b206a435d827a8d3b0d94a24469981ae176413d468583aa2d22331c5a928490bee43d82fb09f21a1434e850b09fa221443b86e70b6e198c34c469d85f60df4285888485f72144436868505f621bc439836106fa221436b883b10d6207c05b94250b521a7440587770ef221ea435c83b0cb60bec43786d710d61dbc3f6869d231a16a444186eb10f61f8c21d91ab10e121ce428886d0d0a0bec43781d50b5e207c0df887b0dc6110429487bb0fda094c2d485b70d3a2212342c8810d0a2324436887310760bec437836310f610fc3f14875a2063e1c160908c90e721ec342837d188a21cc27c84fd10ee198c92887c310ea13044414c458a0e21ea464c1d703aa0dcc91246858d0a20ee17d886f063a20ea342c88510a221b432d82fb10de0d9444086e10d0a23243b787ed0d52093c0b980b7103e16b414786811ebe289e16b8ed09193221417d886f26e206fc40f80b70d511a1617d886f03aa1a1446493708d0b16b4428886d0cb60bec43783650dc21dbc3f686850a1621ea464c1bf103e02dc128486b85f621bc996883a90a3075c0ea8371146d16be05b943285fb075446442fb85f621ac6228851144e21b40eb8377052e423a17dc83b03ae074c3d1887505f60cc4262888285f7075c0e982fd05f61ac42d7485190a23116513886d06ce48ec442445388a6094a428ca2710da075c00f80192476221430b88831652207c6228331066a21ac41d808b10a20a5c03983771ba531160eb83771ec52ca63769310944f075c0ea8b2882bb057451346dd8dba494a61fc6510c620cda61dc29f06bd1c562e78714986715cc2ac82050b1530ae3fc8ecc985321942d68868984318b42c04bf7888247025e1cbc327d241941fb90529787418c83783ff20a12ee66ec8ddf0c0e37f2582c48b08f2446a23ac487090a11d488f4a2783ae0754336835e93e72084412883710464db441549258fee27ca47cca271772249447c4805960a20125e0c1c1088a334a5dec3350f312ece28387a0975b1bac3254ba98b76094a5d2c6bb0d2d0e8e1b683a297431ae434b473f8e7e3a0488884091ce928362198a0c972b468c39a4b81835e10c25acc6e91acd2d360e280b727252ca61b68a3696471e543b5843507ca518c92c4affa8961eea576cd7d08a12b7e12d825506d6091a564c6ed24611d6e3f6875a957708540ff8dba955318c417e4a3782a20d5a2bac6ed0745015e2ba80568c9b1934515c6b90d2928761038d60941b13f49ed43b382ee128a1d8c3b107660f6247ec36d11f91e7e6008c510dda0cf2380c79f0e0108660dc80730431274e36c80c3087a170c14685832409266e0e39348932b3edc15f90ae9273071c9a149299ca63a3a0a5c4fd0295248e2e684289237035c8b148fda2ee48c247bc43f0b5a36e242ec23925e1211e69292d8907343847d682c521fd206e7cc90c905963c42406c28f14251f9e3f382d30e011f9e3f38eb1057a3a6a3f3c2bb05aa3dca399c68d0d121b3232ac655147905660ac93dc8d3b0d949b04683819a03f2103c995040e266a275c4eb03fe2d32275ce39042e387a1fac50b0a0e28aa0c5ced90d0503164328851050a2162001c0c516c203140c584eb00060fd4372869d0fce16e42d9930522722034329833708da1cca406c3b30c5e2174a4c47e787ea031400180610766201c04585b90b660064a4c86008d3b03141fa818b00c24bc43bf860087eb0184062818b07ea1344001808b0082010c6af82750d3a09e23c8c1a90eb306840bd44d18196357c13c43f5831613ac1fa879113e644e498281bd010a02dc94391210fce134427c8369063a112c3f144d1831613ac4f9808522724c140de80b7250e44843f393fd18c60714036818102fa046c268875906064cb418e9303268e1dc23f3c0bb038a0f0c1d98a1513d2216450585c526aa10e4a2884f90a124c04506479193ee29141428a188eb303140c584eb22724c14317873389862ea238ec35b16a5195647f828713e10fd63aa80c4856316642cd86cc818b0314158818b09d62fdc32a40c5800616dc062818b09d6219c43084cd1071031632a818b07ea4ff42758003018a1ccc4b783b31462132c1e8871d14491cce062865503160fd49fe84eb00060ecc518809907a21c769fd8672818b19540c5922709d60f0c51f8973148e27d40de86d50a16031450f83cb1461031606285c727b11956158818b09d6000c1e1842d0caa2e4400c8003031613ac15883f5008610b44d3871d0e660a0c27693b28e670ecc2668a31013225941e887330ce606bc9fd471d89da284c14189f10e6645c434ec1a90342092c0bd4655947e240c0e085a908821a743ac865522e2285c52386e30a1608ec2948a090f760d9440d469d920611040e089f5050603042db8a17148e4a3436a850b0b7a17346108a1e8cd7216440e828310a10fd633580f322410ac60c5800305620fd434e8d5b049a47fa34ec2b107ea072434e83a50d5e11840428003016e0ecc12881d5049a318c07e809d26aa2d4c1ad829f06791a761bb82b08bd727d4266896487eb0fd40c584eb174e062c27585dd8af6269c14394108af7259414388d687eb0ac40c5800307ea)) (q (ReplayFast.packedGroup 6 0x464a429c3b1232921261d88aa480530ec4014454f8762153a422c5050b8616b436986591646202433f483b86ce4bfa40fcc63014d202e7028e328ffb40bc16090808fcf0b047e847678ece3d322a6c7a30a8b153429e85490a8a21123e6c377024d1e4e01a8c3d041e30523a4c62f1a651d1e0eb81d316e91a7636b869c85c7121c58240c585c6031214cc3610fcd04b609682988e0709fc3fe46ff80da2f1a255c54d0955114e2a684528d5b055461d41cb8386072a34cc1bf1f99198e371940e821b04345f24629821a350a2dec10d185916be0868b9c8aeb04346a54561821a353a2a5c3b104ba037c91444dd85021d1a255c635284d01d610e807488a718d42a542039e7a080a17ec3111b0d0b7e3a1933a84c7142c458414b86fa049e17e85af024e48ec0a5826181be0984141828711590986a2680de8297075412985a904a2052c06f81d320123f1413182611066209416f8dc1069310fc41742df838620ba130c261038206fc453426183a6052c7e281d52012114c64280a904c20b7c36f86e1114d0b7e45686e31199098606f826109ba0d24131834702960e1416f8561115a223c25588cc8ac3110c8e344dd83aa094c0eb81d5024e48942d788230296037c2d485b7113648ec2e282870886522c44a414b8b5e052a1a2c4411765052e17e8127247615841b1814b0ac2075c0ea8127244a037c411889b11320a0c0df85c5088a0d14602831f060e13720a5c56103ae0754093922501be097449285751046226c44c81bf0b8a052c2228345180915d61b1856183aa037c41288ad2866094c05485a9114e1b7c5e044e5914e210443584cd115e18bc30042e381be09f414088ac83371d2c3a4819b05c61ab217ec2fd024d12ae28c80df070a075c0e986e3249a1dd43b6819b09561f2226ec88709ea22721a2c7730fca1dd438880df03aa2c3c1a28c7c8847195c32c865b11490b861b182e086eb142c26e42e1860e1e4a093c2e1024e34e41ba94330152214444f8363084a23421bac36928661b5c18281d504a616a427284230cb61a04405877706ea1fca211d433016e214405480df1046108c65a44e588a6037c0eb81d303aa45cc1608f4504be3cd21bac1bf037602dc40c42e1824e0dd417084e510a2225227ac1d703a61582272c37503ae074c272888909ea15861998aa889eb0dd445880df03a607544578617209a3fa412f901689cb0a5c229c0df03ae074c0ea900f204a097c7ea4383821a336a170c375116221441b38894824f0dd41c18127116222541b3837510b2074c17084531e6a085c7f3445381be075412f81ff1e890b861ba845310b1049e2d782e1024d114e0e99048824f0e0c1ba80df070a09740eb81d303aa21a442a84530dae16bc335881d1f8a32148049025018206fc34e8263068e1dd43b6819b26de049c17186210606214a211c4231131137606f8899105e03042b042e183a60b846d144ab8c42504a229c86906ca2152212c6e301be02dc41b84411969108e05b844110450e0e0eb81d5146d0bee0eb81d305f50e0626688cc86eb0754276845286bf0cd42ba434b838e4ad21a2c5a929090bee1988aa885c3007c00c808a84f702a4331414b86360d8c42a412f895620aa06fc2fb0696037c9f3881f06ea10ec436883281bf0d2c41d82fb01be1a640eb81d303aa4f9c9b2917104e6207436085bd0d7620cc05d81a9034206bc987835f025e4d2440c84cd106904be36f88250386208c4108519025e052c1be883713e60c1c3f184ff0a1220a4989882c82970e0c0eb81d303aa422c80a82e11fc904be4128823104e07541b083652866094c41b8b6526ea052c41640df825e20ec17d93650d66037c628885881bf0bec1a5812f26ca1b0498781d503a609cc0d080df11124d2441f84cd1121037e17d883b069604bc0eb93650d7607540e9827303520d7c13d8895052e3f647b58841099a42a42ac85730b16037c655427b89ca4d92097c34b0382146417d869903a6075413d812f051e0d14926838126ca09cc36085bd01764c3c3e6888a868b0bec1a5827b025e0a3c0eb81d520560d14805412f8dc61a640ea837510da04bc1b0836511aa50cc129936516ca16f49ba814b119504be06181c103a607549b282730d8216f435d81a9035e4c3c447812f0622212a097c6e306fe1de43f1877509f21e54212842307860f8c25b84f5118a232c314812f09b909ee17d834b04f6075c0e981d526ca45c413986bb2816226a1bac69903a607548b888b884f7070434c81d7051e09ec924924d0702225c0ae88b309fe0dd445d43818eea1e54388828f231e1c0c03683c307bd09ee34c81d506c209ec44b943304a602a42d48cb886970bec34c88b51076218443688cd0b86147c0eb81d303aa4f9c9b28273105e207c36086b30d7602ec0d481a1261e0d7c446889907061f3445383a526920d8442488cf03721b641c0829720220d2c37f47cd8706075c0e981d5051e1b840df902b20163f2c170c34705bf0d2416f82e10f9921b60e981d522e120ee17d81d303aa45c417d869927ce21b441d881f106610ec45c483b83ae0bec9b286bb03aa074c13981a906be1b0498793e703fa006491a91db10760a344118821052e2aec7b5483b83ae20cc44d888f1076212a436c2fb27ce07f40e981d500322334417828d103e48d48ed486b914e) (ReplayFast.packedGroup 6 0x1ad42388d270ace104c2dd8bc917351b4e9d887dc8d0b1b1c35a85fc80ab014c02a80048cd7290430b8a3e8c6715542ac8c4c88e311c420884051a4d11c669b83f91a990fbe29f85210a4a11c48f083ef0c66006c9bf87530cd610745cb8bb51746156c00789cc8cd713e45d7809102361282319c63319fe10745c94633882e10645d7462b8c5a18ac360867326c517c628587a08a9b13f40c44545970a1e4a28fcf7105ae3b7a272ce1b05ae38c21c8c01523650dd602092d08673142c3f1415782ae25fc2668a8082af131c26489888133055c04c8a29099225ca17dc283051227c2133c44f04c3482c62a420d840626ec26089b48407130c9d5412f89323522016c633026612ca00fc5c51189006617d851f06ea00b409785cd024e007c00c85fb01160e44272826704062074071824f0671080e1018127041a098429ec37706810e461ba812706ee0e4217dc51f06ea04bc0eb81d30d621bbc1c8947705f5147e0168425025d0e4606f825d0cd50dd6097802d084a0dd2130c0df03ae074c29e826104be3ccc7f182c11fa50e0620e905686eb0e04016812f1a720dd419d438183ae074c2a643758dde0dd21a4c441068d0c2e36985ad0fdd098e63687270e52467c37c8c2705ba1c22130c1d703aa40347a182c12025052ea4a86af181504be131812f106a2064266882e825f098c41980df03ae074c40c812f15522084185853d04c20a0428f881c825f098c40c883301be075c0e9812f103a0a0410181dd10421e8c41584c3105d04be19a8263106609841a4814b025d098e0e981d704c60e441c0854d11210e061c0826303ae074c3e685f10a8a1e8c19d454584c615122f8c53d063e0c94420438184c6037c14388d30702212a1c8c7cd072113960eb8423a05641d41608f5887230b741318261131a0cec29e433983ae0c1e7108e3d0582393217dc339061214f2101c1d703a6080a131c26304c2037c060801f03a6006417d806d011608ac18283070722212c42086e124a50e4618381d3003e0064131826105f6022c115830500da037c060812706c206e407791970ee60e44272812e860f00b42218d5f2922439217dc267024e075c17d8f611e9a0b0c74c817302ee38847ad841d1ebe0c1c20c8f52860f049c2a4837d28bd0bee17d879d02e63934071907485f70b0416b8ec102e638f4071902a84cf075c13d4263824e0de417d80df03ae074c131827f04ce108a131c51f01be2194143830704c514f60eb90451e9e0b04811451f866a34e2212c5cd0fd10dd62e685fc84c7207406f88650b8a049c1b08c2929160ddc42c412f83a608ac19a812706c214f42a48851025e16ec35480a902e61a1428f826306ea1092097c8cd105e04bc453451f83ae40b228cc1c101d913d636f85f08847037c4478821111a20fc44985c503722312183c865103a1114430427b9b4a4c246e2426783ba080e7e087e71e5d00b6101802d086e110445a4203904e00b4219882e83371154259412f81be030414385c5024e0d84097415d9da63b041608e98825f522c13d9368805b049c1bb8307024e0d8406f802d104e20bc412851f0b8e1b8c92692490eea1db427c8795254a49f41f1814b106e142427f8829105a054c0ae84f110461154097936e805b049c016819b04060df44684203824e080c1be88ba8407037c09383610dc632d492687750f2a500c924419b824e0df4458402d833600b4101888903a6075c3d1886a8407049c1b08346805b049c1b080df03a6229c45a86d7196a51243ba876d0e221e5433087b524fa099c016820303a6075c44687a31186218402b84f50e72233c3858385898a2d5a0cdc12706c2037c0cd88a7116a1b5ca2487750eda1c4433087b50e0601b443081d30459066e093836103360d1e28592488337049c450819b06e222520cdc0df0b8e108c36a81c10a3203041c281d703a607543b4885903ba1c0c7df8fc1068e066a3b4c6d5038219bc3b482630a511da60e987bf232e4f048c74307824e0d8406f81d30f9a0c1c14189bd114e0dc41be81c1112a22c432d86d50ed2222414b822b060a21040948263279d1da60eb81d30f4613d445184c1115d0c1e09380df03ae074c417882504fa0dc41be881d104620dc32d830710421e8c27a882b098220d2183c12706c2037c18382970ed21de2335c9bd0cd609f441249bd81be097413f866a918f26f459288c680d301a45f143938da6185c18f868125120e4a552c50b031128de87b8405220127ce7c682c31ec9256e06a80288f8751f43e148f7817202cc42948d5888a07048f846338962315431982aa9197171c9ff48c98da616b498648c58a1623da45cc37d03051e2e0258111093204922c7c78b00ad16362f480e700f21c343ee852b8b1e14ac2c648b3805e2f72456c577292522968d28d0087630ec44ad471387621c4a44fc3b128c122761d892f48f0b0ec43c240f1876203c228dc3b10a350f9e1d883e68a770ec429d45a1876216820adc3b102b5226e1d8926891330ec4a4748978762526a0a7c3b1029d222e1d89498910f0ec493f4673876219ca442c3b125791ffe1d887fe8bab0ec42ea488387622fe2440c3b118ad21ee1d88d0490ef0ec49aa45d38762174a439c3b125a921c61d8927490df0ec491145d78762175a436c3b11a1121a61d891dc8cbf0ec432f48558762))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc28a49cd943e4d3451c49c7962e436c2078e60937b173c24949b59c7e40ec2079034933f38d4710496d9ea64164160902692d70fec73e494187a600a249acfab1c5610247ce48e5a75226b2469c969063e25ca468d1652741233e7a8904d05ae3b12466d2bb0675230e5988b0115824f6c54b48bb8d6a103c1fb8e42916b00f474c484992660bfa401c0f510911cce4018733059a3c82186c30d064a2f6a186c30d131122ce51880991163116425944b998b2119425c48af92d2130c50748ad930a506454b46db8db61b4459e484981e6042c42448a7932627844ef8059133d055e0ab8a7d114726142658a969143222c325489587ee39ea186c30d12ed224e08984689123222c5d6488f89922592446c15714f9222630b8ae690d3036443448218e1206b200dc01b104121ce1888a0090db000c1ec43ad82160eb2016c185005920ae24e88c69043004c4104395872a18dc2a74093812620aa435c203134921661e8858090572b3456784c30bdd024e04984c9097e2b5227dcaa110562b9a1ffc3ff09f613fc4a44851837a237a425c0e100f1210629d9404907f510478b44019c1e386c2008e128e1318e431a854e89a7134c3844837887e110491948359cc6190c733483385823942417c0e501ce161208cc1190a9520b6345868f035920ae18c89ac9053212443b80a6904f345c68848258bfe44ca34ac6e50d2907e60fc814f104721540d24821803a226240ec1a9034205fa40cc16f02ca0692409c70f18bd200e3998ea68fdf42ec16b8ee2854b0a942a746cb8d9643fa3f3c217042a37aa3e6c6431f191ed60e480fc8f3b0bb49d04793859e3e323c6c08904611d9e08780288e1b1c343b3478980b64eea3bcc2cb059e3d823b4c15b09e51d4e0d181b301f904ee089813a8e670b2c1678fac86272ac418988028e27244413e892a8e1b0b5c3ce4703a6ae1f52379c85309651b3614189ec8d970b5c77d44e589ca3a52234c46905551b1e13f828914c91a7e8ae869f1ae11b0e16882d31da51af63f886f90a551ad6720905107fa413a342c131023103e643b80f88c671c044f98e9e8c4f130426689c68c1b0d4c8ae406780ce018c0d2460b8352477c8be85d1085d15f608b8611183915a62aa919c8aa312d40998124814302840d24069829e0692002c00500d1152600292d086eb00141ba4525800a22b2291c005293d0ac600282b089bf001439944db800a1c4a25dc0050de511c60028b7c812f001404b446b800a3d9a234c0050c191146002931c87df001499443ad800a21ca1d4c00525a5089600291cc83bf00142be41b7800a204a0dac00510d9042e002810a835b001436641a5800a06da0c9c305044a31848df411f84fa09fc4934093935a12ec4d440918122024c51284c31445024e26492b8812325ac4b684bb12dd01de2a0860b060649e492e40558c864caa007c555001d00be39486f917dd00160498005035a01dc0278055189a2d2c0ef8bbb005e04f44e684df0c660844321920680ef06b400280930122015604981ad032600c44e683ad09be18cc10e8055027a01dc38687dd08a22de43814091989a30945a581df17761d4c2b589cd0c660844321855108e100163b48091000a06941f7817308d5001604981b5023e0ea4002419396ee0b5c5a34005800a064c35a85230d8627343258197118e2ddc5aa82d709362d1a228c46917cd0ea61e183b907b9047e0488005032605dc3c68627036a024c1d48c0316ee041c23d813d005e047a1d4c2d7075906d63b48091000a064c6268549186a12a423c81b50f121bec228810702ee2eea0dac09316961da461a8197139906b635e809081270244002819302ee0eb435a86c30c961b1c0da81ad012615a494683a908d1024e36386b5012617f404483a98a4a1f7c98b84c51269024e04983a9036a1b1c13c86c70d6a148c2fe9331192d06b635a86c30c9606b42918a3088d3354416b8c2e8753024434286cb036a11a20d6c09301221a1436581b503fa136c0d6805f075111c62388b4b00aa22ca048c779189a338c1688c03000a064c048817517691de63bc8c1b05ae2f440028193012205d45c74779800a064c16982d5177602440ba8b828ed300140c984491a460692342c68519aa1da466182d3182d1da63428cd5000a064c60b82d702ee2f3a39ccbcd023a2e22384c8e911ca130447646bd800a05dc0c946858d0a00140c986bd189a0b240bb8c1a8d7b1a140028193059a0b140bb8ce28d0b1a1462682cf17751a1616582cd1805181625485211a1a4e02290c4a9236d06962908523034a35c41f78bec8a93180c3028c3519a2304a26dc9cd04160814607447183b62efc1088b4a88d702445d143ff928214244ab43ef9aca0b5c61a41a58126300c5dd82c11795024e2358cc1057e3132002c3ef034a0fe41ff8ced08e20fbc0d2840707f2273426d8005173e342c1eb89cd16ba325c126809318f1136e1f781a507f2273435a86c31aa2192c32184db1a7e4e6c66883ad058632da26dc5230a42136c590447188e20fbe29085251aae0fbc1f641a5834a33ac2058d26834b1a140da86b5034a1af429f85370a8e15242388d2708262e6c3848527049e0e9464883b12272022490647098d0a2d6c69389cd0a4614941ef83c324560014108822d08951c0e292813d0fbd1af634284f90d7a) (ReplayFast.packedGroup 6 0x41f2302cfcb20b640ac302906c9193221482a420d8872083244dc8a9113522ee55790410c86411244ec89d115322a4140828d122922a654d827f12bd227644e8281051a46d244ecaf104fe482244dcba71485224e2ea842e83df07bc43d48898e86482a442cfc7040a3d4a440c70913550dee2a3837a90d7005c90844658dd611921d4c161075118d603e8019135618d431c867326b505ee0cf817a8b1b088c2c6481f818e207a1d8c46f076106de35881b6909f06c444940778c2201da424c50511911e169b2889c8a6f14dc3c245d788de175a36dc59d15591b6636c86da906310f4937446fa7ce00621f9c4e7092a14dc1f980210a7211ba0f0c0870102022400c8028839b07340f047e98b3a20c23d6c28b230511b62368c548ebf075c44246ef824e22022e5cec31e9e0dd616b904484cf2d84133416582de0592133c07d04ce0104045805f00c201742fc84ed0b6a16c400c8375067e1c243d683a686eb01f41c882670082022c02f805d003224cc377416582ca0dd21d3c5b500fa0064339886f0b01099e5b085f90b6201f42da83a70ebe0cf494685cd0b9e172c4de82670f5728c42698f23086f10dc220932b136e131457b475f86820e9a3a0c2d714723b3a1d3c07d07220e9c022808b00ba017c454893300fa0064377ca1d166112ae255903a874f17e42da807d003222a43a086ef0f520e9c125819f034248641ec928d1136018490585cd288628749fd80988e8301f42fc85b107221d041f886b587b2000c201c8bb0d6a418c2018e448e8322a41ec89b507960c8c518471585a20b4c77946838d0610344c14683a1aa0fdc86f42a5805205560aa82a4822b0454592453b9d8e3d4c15f902688a741647a982d71d8d0bfe399935e80fb2d8403e420385a60af47b641f3882e41ba079c2ff27ea215205ac53b09ed01f622980b1016a03cc03e81f30d06049c95d885504051a0e558845381f603cc03e845303e513ee0148877103d114e9fe893305fe0c0c4de928d06810fe61e0912f1d06100c88943c187f21d02101c341109107c612a80f5048d06760ce8e4b248239120cec19d20a2106c839419d882a103c82b411589f6102c20890c681eb09541a9825a81e717e45b081f3071607c405881d7016a21542da85b10e1201f412792bb06820c04079824d2496482c0ce8193069e28c2079c1d701ea03cc02f8115034907c60f885cd0fd201f40f8868318ce03ec03081c927fa16d40f981d70b621c241a08301241615fc3a1823d0ce6021422941f18782194410183c10b6a07cc0eb85b10e1201f49fe80fb06021c5402f8251010a22143af887b019607c415183b08ebf497412385412869080e07d824b24960f043af85b503e6075c2d887090b6e01f49fe8cfb060249749058541040514ee4728327065a2b9a27bca13147e0cac4b744679ef216ac85f42038b52318c1b89121069e45746208aad09ee080c1918733134227ca101ca3104063de481d82a1842e4372101c46709560a84219886b040609f44be42a1911209f415044aba0720ff471f42a194b229cc54682a11531119e86b83fd1ccd0f060f983c10b6a075c2d8870917590f060f982ef05da16d40eb85b10e1201f43d586ef23ae1ed444d808513d901f60f984ab24c649ec09383c1109e01f42fc93eb016a02c442a85b127321c2418181ed03d619cc29d887108ce184a03ec12700fa17e21e0c1f324c602d4058927b024e215425580890bf24fac49985b100fa0c0c0f6867307be12e4915407d8b6a16c438480b1016a0cbc199916b045a03d4079807d078122264448ae8910f131459344ab83e617e42d885b524c602d4058824f0956049c339870903da221a4d5d3f5110d045608a887093430c7c18e89a113aa276c4c48a0d137526664d58999135a25ec50689a495a70c9456948cd863e0c744e144fba1be42fc20b90da848b09142a744bd938e2c142098e5a83e707cc466878c86bb12f427d42a5824e0a941ae4b319462026499e84b507a64a9a592d0e72186103486d4b23822a06920ceccfb03392c862b88b7a83e702dc0f980fa959b031c12341f3919a1d7c566830903e527e650b89f91406016450c41f3959a233403f893327fa497c0f98a1d136a0f5c25b8a30962f36f494149b587b2000c4da4b0fa06a103c71f4b05938e430a57fce6107fa4342505ca0b136521ce4398974959b2334454419d833a0d72560cb19157a0d945674abb8dae4d143f94aa99532292c54b805914b1192636886170c910a9612182a506b5288e9d0822c91a3214c25a48cd91a22aa446648d19446022411688d107bd2aa65548ab1849e17e2554c0fb0112288a553c5b70dce11966af85f6804b00942324a2396c20cf244ac6d515fe14a23a0ca230e8222521cac39503591c3608d870c95434e1c15341b783a61ae438481b69117222c3004a8180ce07da51cc2051d651b2e3658f84946717fc1ae43e7879a0f9a1cbd345072d077e0ed81f5006a077a514c7a324163062130c2610f451a0636b868125124cb2511d1130e8239ba50fc1a7014e21521e0c38b10aa00a40d281150605056e0ad83c09417286418a8aa6915f22bc5094a01946625d42618a4093e7282c2198a1287f3104c1fc840b1cd5064e0c9933e93db0a8c43b432386420c6c19189b0916304cc45848598a9e18de31b88588767)) (q (ReplayFast.packedGroup 6 0x2160ce8107010a1ed406386ad0c3d041e03f8f59020e40ec1ec80610596022c0218eca820f067403f8f59003616741c8808507e20ea48288ecb091a2ec43be86f90b3a0fc483883d90796041c31f8331186608e47e541078fd2231a07ec391103e0fc2042c86d010a006c0ce859d155a071407e408590d60e4403f90511c8a006c0ce92e90dee167483784d91eb23174836880108ee0b645d88ecb0ef6041c3cd81490e3501fe00d826700fe02140228375076a0884133807f010a0f5c0228375076a09dc991844722721b043598493087e194c1038717a4e225c213bc267003601fc04283d7008a0dd41da87530bfe112c94d87ad040e0a2c065924f04ee1b043598c550ca64cda1dac08b00be081c1e74375810a01fc133871706ea0ed4356844b06421f7a1dac3d7076a27ca1bace3f1e9e104c20a903f20864e741ba8ec28e2f0214022807f04ce022c02f8a1d079d0ed6223915f036d08868ff846116b21e240a38254810b21b4042807f003606742ce8aad0f6a2c3c32881b6810b01fc13380850e8e000c40f9323079e1e643bc83b504421c5a3bcc3c524ba2ac23a3c07f04ce2c3c57b874704360f3a3a3ce21081e3d4a2bdc57b12e11ad62d382548d5340d42468ec28c3f32ec00d453f88822c5226dc2550b4e2b7a042c01b0bfe0e4430f407f80361eac03f8387010a1ad402283d700360e4404588250d5102163d5807f06620e1c00d8267010a318c9fe91ff03921ed49b98b63018e112c65d8aaf033902163d5807f0662006c1338391079e1aa442e937307b2000c4cf840f119101fe3d5801b04ce0cdc318877900fe0f5c042853f019a168a042c601028d01fe19b87ab0ef24ff43a3808500fe0e2c40380cd09b5201e19b87ab0ef24ff43a3808500fe0e2c00d8267100e031c26d48078bfe507465d924f0f5a06723bcc391066e1eac00d8267079e1aa44038d6b103e1de4408482580b6168a40fc00326462492408caf702ba0bb4442840f133d201e400877987ae01146af87789003006c1338801033a000c412480187221fa402189d48f57006c1a083870d6a0d0419e801b04ce0e4435483a910021eaca2d88c690030f5c62a85dc8f57099c00d83910fd206742ee800318a90ea60218b9107511e261b587d48ef3491421746b5a7fa318c0e48b630f6a031c35446ad819a1ed21d4c3870086022c0e3805b075210bc35992308d5317fc30fccbb04a9168e6af842e8a7f187c00d451d9cda101c88443cf879e110421f890089f71de474c82cd1da513ae16b8f5489a30b547b043fd857a0b4c7b5432398660a862ac8caa848b2c047ae41b78646234c062c31d064a285a00dc1b700362ca406292f90542099c00d86b5018a095412d925f27fa06dc1eb807b287e0ff492e853f22420dc456640c5803606dc59486b50ace0a840db8267018a0914255c6e50b662282122c267003606dc35a83d7054209149fe84d100f650fc1fed13909d61eb44578a0127aa4c12150c89d036e1d540db82a1187e1802150c2450d6a01141eb81b70036099c354807f0ace16ec2cf84fb103e166c9fe943f0ca20cdc31883030d5a2004150844b164d0a864cf8f2307fa2c947ab82051f91091635a85670036099c28e85ba841b3d5c81482c120d506de255820d008a06dc001801b27fa099c03f82450f6a031c15084eb1166509401444eba7ae2d9c1fe84ea8543159c2d1859f06ee0942122d43f27fa03144cb82a1077a528445893fb0052091427d44ab836e000c00d943f0955168e40385ba89574ff400184ab04ce0a848ff87b5100e4974063853f078a2b7a255cc5510210a861a08a31266e0c8c145929b05423de2106c86d036f06dc00d840307ae50fc9fe8267041a315425b833d0d6212ac6b38308836f100c1eb801b27fa099c44e85670a3a06dc2dd84b7100e28c41a08323095500e608789628037168c022808b0f1200e402282670036357c3aa89828037099c00d80450116017c3d5401b808a022c02e8003096e1b0400d45a390da00e22d0c42b08524c8c0d081af0b4500e644e826708060f5c022808b00be1e2402e80190ace168431f89a10072461c8388e4520b63d648318fcb080e30cc83787d3092a1bd4290906c8e8308143a08fd08b43159c00c820d230e315425985a1067a125450e88bb139a28fa593cf591d960b5c83a4b019d9e0b5c840415d8e1a057257cc41507f639ea44ecaf9160222747254b01882a0fec7214af99c8a418c2049072913b0ff483444339c8a101c83140398fbe00e4919843328e917762698443266d147629f851d24b910ce2198af880370114045801b113622742ee420d94624cdc7918b25041a10d42c18b00964b39241fe906696131a949454997a53e210c145809890430e2c4104825924a209412a430f864e0c3c4cb4825a6462092582c6c113052bde82a8e49081e41c22eec5dd276d2ac65b684eb081e3c8a557cb8b16da106c2754a398b4e091c2268cae941b16e4445485d90ba4c8a3d6d13908964a6c3d68433279521ce4398a0a8beb34c419485f493e71f7c94d8327089527b699185fe93ab2c2404549bd937a4c644ec49bd897e30e2472c28d11c926de5b491e2936b0b0481749a18c5e01ec99e93fd072111be36086bb0c261752062c46f0189260e1c8886b11322492472c28b12551fe63fc8c2b091e) (ReplayFast.packedGroup 6 0x26ae05980b9005126a61768b4e93470bb414c49a186c6295241bc98500e627c221bc837086d267e44f865f0c25266671085ab1c81265e0f2822c9173144c45c49919322490c8374991a5d239042058e44908707ec19981f6823306bc08c446b845a0ccc23545e78bce05720abc843253e0a140ab4983845a0d022f3c5e71711258e6af827492b737e47ac9071043a372241fcd5f0a96469a412c5ab1eb111d643a812510aa043c1814211907e11d415e88251e6208447b747cd8f9a3e224a7cbf306c60da44d1493f86ce0d8c3cb46118c22127249bcf090b563a9a21bc437126e10d4919493d92ba110c59e48d3899a266236cc6d90daa1b7c5a048c981a2256a459d1130b563e9a457c4eb18820ff2452c6b3174922863588ba0907f36fc23a883e9133169425a43fd87fa486a443c7a310bb21748d6488585a20b4c7884875802a31ba053c0a710a521ce5b98fec8c1f4bf44ff860f264d21b642a8302876b1aec1da447585720b4c6ef821d21650b8e23a82e28a3b14741b48363158511de8d688c685c70b8c8918477229d21766218d4122b9080e1018874907f36dc7dd82111e8120966db82bd1b4d207e6218c3122b9204675682d51f751b2e251818505310ff61fe93f08407080c7db82b9215d169635c86c10d8a0e52275c6cb09d63eb416a8ea688ff16948ea432b8a1613f4571832b16710b3e85f847f21b10ade32286471d250ad615a82cf056e3b5a15acf05056a423a403c3091901200648288f51a56240a050c09d01410c7e4e1831f0bdd1fbe8708e67081e43223f4ca1306d229021cbc6d7072d1ed616990c88f6722945af47ad8a1622523cdc1af143d0c96192879b13590c96192831d15cd1eae15e82d51da91e6e18f89da8f1304840af80050051117622e8c068efb280c1b38a188ef7273c4ee84c113c51de605c80b313551d063a088d68d9b1b3450747539bce0b5c6cd474795ba240a3a0c9690506259239bca17050627d238dc12110f51b6e141903a8d6b115c25146ada5ce451a354d417163e23fa34fd36b03b11a0e34190c7283e42fa2e5d0d30c86435a187ca0b061e21ca2c7c5cb210d15768b6855d0b1e413233ec7371bc640ea31ec573129d18de57f90da8c6b06b4292863c805700ac1ef463380e606e44e9461f862e2642304c887167d17660dd8c048ba70b4c85b45cba1c20b047bc45a78fde3dd22c7c2cd1ea115768b690328a930aac0c28b988a8f4d5c0c2844c897b12f44e390be8a731754214451d956a0d9c57444fb8952163a275c2d328dd10de221947487f324fc47184c5128d0f0621b84d2840f0f041fc82070a390a4621a829089b711e42478ea88873136c21c895d087a2c0a21cc439088a24f226fc2c1212d136674a8e571c610ea61d48f9289272b2c5368ae127b62ae2248d119058242421d4d1230582424a1c0c93f1286130c47143018b6628320c4c1bd246e062214cc2990c65041e955810685772c344e084c516350ac62e984de84cf1764a2142458de20ac2103c41927a105ee4d484c1136105c60d3817a82cb05c40b381a481170cdc328401b8926006c3aa82068037081c328801b040e022c9bb83a881170cdc00d80410116081c02e82bb071618c4181826700360104045805b00ba081c0b282e1048a357c4c14245840e006c020808b00c2017403d82bb0602233c12280908603081c00d80410116018402e807b00b612846af94830d3e4574217860b14650b860b6816303490aee00d804100be02dc045402b8056482a103c4930576081c133801b0082022c02f839100320f5c62886b1267a0b82103c01b0082022c02d805f0722006415d83d709220e0499e8267124a09cc12683410602081c625449180360104045805f068206dc50e903b04ce0f3a170ca310bba3c8a15dc01b016e124419e8c0109220cf40db82bb00360104045805f00b621ac133892504e608ec1268249054e28748c089fd142a0b8450342bb836e006c248833d20821364819903500360104045805f1f86018481b8c8107523b0c3548ca90ef61bd4290903d030a0aea26cd035049e410c20b8179207d12464368491092702dc00d42bb8576408a248c49100360104045801907222154435849309b1136e4b08b3d08762c1a122c2450e8213462688e9889b3016c02081c7247613b462883ef0d621acc89f8899055a151c29c82471751124e1bb849187160d040db903500360104045805f07520594761903f092228742d58f4e888f00a4200c11316450fc633e8fb6876b18dc32f43a98082057c0b485488603006c020808b00be01741c883010c6a2c121c0c01b00821b04499898286eb042c09242f383a60bcc03442c39abe21ea13bc401107e102420d8f06847326f491f42219d4a3e8c1618f68838b085c2d5419b98ba151c3d941499d9213ac83040fd89f6172a042c0851c820e048294085810a105c20c8e4a810b41ec20d8e4680ff106c703401b803605242ae801b029201fc35a93fd18c61d4c9dc83f080ff006c0a4808504ce01fc1c8804504aa169c045805f01fa03a426d407f829201fc839808507ae41c482d8e45008a006c20e906f20ea003c836849507e6461a0a4c085003601142b3918707ae01fc0a486db224105261c8808b0dee32ec02e805f00b6066c2178f231abe28c2042c86d0109041e7c886091c55))) (q (q (ReplayFast.packedGroup 6 0x167c2cd837b071200940258567230e056c2dd859f033e0604097939d08060f5c1fcc38107f1100e012856702b616ec2cf804b230e067c116415b803200942b385b311164e744528181025e0cec20182dd045a07f401283d702b610dc7e5905b09f641b215dc87b03f506060c0824b004a04bc0258567230e00641be85bb078a109c29b82ba884f076c1138035084e10c6090816102d620fc2354427867646b40f28bf087134c9c6204181804a159c0c085bb0032012c8c3859f033e14dc09782bb85764c8426b8bea85772f3419d9161235a51620cfc1db006a094409081b483030064012804b0ace461c2d9888b273a2294097833b235a100c0c0810f0f0a4cc20c0c38b114200641818389034e067c15d818088070cec8b581ed1142267a1fcc3f90c090e26452838887f341d4837847d20d90e5608886f2871322842c0899e870300641bd938f0a7210da16cc687241a2f343f181bd199a47cc32d8ab284e724f421f844112c1099e464842e847b3bd416b90f2831b021c04089ff021e31040f0875f01660942012c02507b103c682a85ab1eb902262488f9080730e24153402587c201941f080f10b321aec35986c11abe009401c87d080c3021c0f0823d04e500e600d822712aa31449f9833a804b03c42cc8d5f07c2006c04381fd0aee1b240308267004e109c2018025057600e2012c02501e20f8400d8d5f00c2099c044832f031903c61f0806501e10a46358889881e30f8400d80f106660cd4113802506f60a4416c8381094606140ae8bab17d6524421b43818bce0614155880f17322e24593823908860e0216cc27504f2092c1268790852300941bd83c501e2520c9bb83e10036021c199822713fe0a4415d82d908e6006c199833500da0c141ca896d060e103c04a439582362f343d88687241a04a433181bd02861c7c3de84c32842524421b878085b31e1460f89c285230f8400d8087066a089c00c806126fa21d416c814f1732270c14882e3180e2e2437b8bc2852305dc0ba871c81e30f8400d8291065e03c41ca83770d950e561ca829087a7176c2698287266d0e5601283e100360cbc1bd89ff072a10dc1e585dc872b0ddc1fe40f187c2006c148832f01e200940c6c18d06f6231c1e5843709d62eac1b582a8831b0e1c1f0801b010e006443a8c51038e0634463429181e20f8400d81fd01120a44a1c8039964e11cc00c806108a605742d5840f07ee00e4710851b1ead0a46078808906760e2c1f0801b010e50e414882bb803202cc3c44291804a1bc419d89910806125c8d681770c6a0942044c33b07c2006c043822703fa0aec1488b89164e0e54126824f110e02221cacb8913322c9c207845285770cec00c84750c76231a078c3e10036021c113802504ea09e43c2824b049a0e5401c83d3067614d4358879104ea08f400c806101e2234415d43d384f206bc24f935113850e561f0801b044e09e413a824d049608f40438025072a14d4358879100320184078855105750e561f0801b044e021c3c2833b093e0aee1e289c2854b232428d842a82b70204043806500320e542d985b9085210bc152815b0342027c9cc8c650a2203c40bf4025804a0f62152c22704a210c4332824103c205542c08639067500961f0802500ca0064180409583fa2092012c3e100ca0092044c3f908860aea032c0890035009604a8025049e1a444c8402580ca0f8404a801b0b7216cc00c94290aee0f840308227010e009412683d30fa2109c5038bc2804b15dc1288025084e100a012c6c104ce08f40128c5880cb006404a8395054a0e1c0d98c95086e1cec5a1825100ca0d021cac5b30b720de4345868f089d0a961f0801b07c216e42d98095076a00640308087054a01941ca8b6517850ed6113801a812b0f8400182270b6616e404380890032025412583790d161a3c1da844e812b0f840018089010e089c2d985b9097209341da8275012a0e1ca1c43b58aee0f4c0134095849a0f8400180890032089c2d985b904ea025423683b50dd20cea04ad23b266101961f080890032021c11385b30b720f3404a889f0cbe07840aa923b00c912e61f0800301120064043822700c216cc2dc825109724e2c15244b98d82009ca14823d0972099a152c251003216cc2dc82a50bfe081c1cac6890d1a0e542928c10854b09441e692f10cbe0a9439d80d1119205545a9482b873a1bc2410c341067608b417a81e5004e20b2343c687288d0f4e13a827305be1b040124291937a37320e7c291039d06361e9818d10d11e260b4878890330ddc25645db915a506c4c089888b431f542d04427884e176a152c1270faa0294152444f90420cea218d2f104a22d4c4f9843080cb006419d838b0e12113c42a830322ba0a8c0148065103220aa503c513118d27f6823907505a63d624f9cbd50fa910c604e843093b7368c17689da84e32d3c2918271154122261e784371112368a4edccf702b9152e3528db884e7152c139426d84da21ea4eac94312ba140c4a84751851a1d424e9c32f1445273e6d18a30939b38b474581c51cdd0ed61da8394930313042668980938f0a3413f8a949387479c13c49bd979a132c8b0491b8e8632bc48d466d806600f46c946358faa02945a1837b195e28e433691b905e218d238dc22d06664e82223c1230e3507560ed803503aa09ac0f3823d088d) (ReplayFast.packedGroup 6 0x4e0e892a3014e09340e88013013a16c42da80d300320d0415880b3017206d4440860f1ec5029e04e801b013a034c0db8341032619f4400409d802607440698019013a05640c183bf0166029c1eb81e11266063419d82b0831b215493c82a30319029e116823122d60cec0f681eb014e19ca0c6c67303da0e9a0c1c09d002605640c1849502e2074449984b50f22034c0c683d723860f04275418d813a004c0ac8183092a05c40e889330419056600982cf013a004c24d81d119f624cc24c81fd01a60484603917f22ea12d412883d703c2470c6a3815904be089c19d82dd0782063487a90f909f63f920c6c18d228e0b4c7d3425f87820e22128c013013a12640e88933093645fc106c4b519f616c42da80d300320f7c118822d067645ac915861305e5063628e894f127e13f42618abe813b07441ec80130032027425284a30a1e0c0435a820c813b07441f0808119f624cc1ec80130b6216d400c8427016602741e883cb168a302c3398d4708ae4fec30981af02b24bf204ec013003207441f08081084e034c04e40a584be176a04ec3d907c202040598251014a027426a83d50a8206341e083fc860335c414c42cf816604840da82ce841b0f4433941b5824206d20efc0e51399029e05c80b3029e00a422f86848133142c27e89568027026406980a7068207442da85b1067a006c1f0918700264a341ed85cf041a22fa053c1d10132034c0ef82272546029a0efc1d10b6a02641ed81df04db4a342e789d283bf034c04c83e1045a35248b58298814f16c42da833b08da231a04cc0d3014e006c0c98098814f08c404380a683a30514069c019092e0c0400c8651290600940088567066a116c376837b078a034c00d826d03be074224bc5b50b622242248cd9d1e02087474f41d183a20f3c1fe447d89fa142c589447b8a0e14042868b3284170b143da400b8416002a190c41115f1031619080c488bb143c22e41d783ae1d9a23ac01900fa21920fcc1d303f1020e041882887270da41c9446b86d21a02233c5bf0b821c92227c45710b1029e15892cd1ec5028e0d381af014d027e118822b010207840ed80a3013e00d40d282f7097510c63589230884f048c0908028861b0c3497d828726290c6651f89fb063225ba201c22707c10cae22093de831f063c7e842cf83c208b215ac2bd1e990ab60f2926c84c7119c16790e0828b098c0a2829904c6009415a85670b76167c2cd932700220dec1e2859304da4574156832f235a21ac4e742af850e247a0dac1db006a06d2131c2b1056a0dec7b18c41021e27fc1578e8d0aba0cac120826303c208c2195c251264e06d435c877885b3076c11542c989fa275a163c32b17ad0ac616c82b1058e1e4c74f42c785920b1c75842d98b4e1c547c082d51d390ad615a923b00210ad615a82d918d64c6c9df801b03260f3c1c443ff836e4efc4c642b585b231ac7b182b522ba31943a1891b049a0f2c45c88c687f31ac42d243cd864a1104a2942d98f320b621c4c38910720b241668f848763006c0c943899072174c7bc42f58c8a191c8a542f38e12153c2ea81ed079a160216cd4390ab90ad621b82fe85232344429829085630b2c16282cd1e090aae15a942e84db0aac0aa82a884c708ec492426190ba46c2122d45d22c1084620082a6841b11b462a879d04c105160088019004a159c02584ef06ee048491d81470b760dec2cd859f028a4c9c21b8377115d07461088dbe82cf136c7d8847b1d6104c616b8da4823326547934011804a00ac098824b03a200440b38119041a12841b8915d1755059e0a38567086e0e048d483d70e36222208cc011164e13e40e8837b004a159ca00801102620d8412585a9060a08341df849506e2143c0b382d90bae469c2c98118841b0dec917801706e20ab45d54131804a159c0e885bb0b3e166c1bd820d0056004499382990552164c156833310d604c2106c0250ace07442dd859f0b360dec0158011264e083401285670b76167c1bd80110032249406989a30bad083619982a90531074601285670056006425540d38b760f141bd853701a60ec20cfd1470c86450a0a2c8c90baa1cea015c02b068104c66d183cf164d00ae19d802b002200942b3822d07ae04c40a2418f9d660b5c797415b85ae3d620a2c38b0702056c1788baa82630cec012802b045a0f5c62a8131028a0044a1c818f02ba0dcc348915d0941063e2ee89fc8057076c01a8227002200942b3833b05da0bd4015815a826305140088019004a159c1c6833b03ca08b429b80610b761c240988303022e0a8c15884a0828b05141a04181831e2b6c5224145804a159c8c38045045a076c01a833b05ea05140adc2450b7505168b581db006a00942b39187008a0044015c15d10420a62008c02502b600441a083370c6218040a3801b0242126402585670b76167c41f89250056368c1e7814482b735240124145a0e2372483a8fcb1eb215cc2b18262825f079c136408d83ce21ea033c3ff13a900460ad824b049e0604012812f0096159c8c3939d06fa051c1e2837b002208b41eb8c9f07f1004629881db006a089c2398019024205840b5843100ce0cec01491ad05e6023406883d5028a40c483c8f6120c237440e88607021200c40084145841a0c1c0a289b51eb9051632184071b963d6c0a2905c82b700942b3815b0b76)) (q (ReplayFast.packedGroup 6 0xffe09388f702e10fb649d81e087d3004403283e5860600421e8c37d07a2004405b83e5273a1bba1f2c3d1002202dc1be879111724e24a1b43dba66e134c2ed87b709fa189c9798bd687a30df412d837d0d3605d4a4483c52392049c30088c711ee12d46218298879b50ac351439988ee0cea076c0ed0a3204c204fd33d013e25020e5c1cb07310f163588a2a847b221411e43c18abe1a7a1d8c1fd07610ece4c786470c8a3eea091c38b26ee0cea088c07d0021042e3e787a281ff0f9441840c98fd61dd438887951b5a03b2063d263003603ea057c377024607241c380c7021602bc09240c7824e048c0e480c70192032c43b81d702220e94376833d145228c207bc01b01fd02be093801b024607240578121067a21dc37680f702e60e92091c047009601f40128bfa815f048409181c9070e21dc07b815f015e208a0ccc07d0766066448143b380fa269a0ccc07d0766066447d43b388ca01f42538746875306b4178852281b3016c06c43a7a9061a4a1c0c427118d0dee78e914b061b0b5c7d44303816e03ea11ec23d1f050c062f2829283c715cc0f142f59b160ebc6ee42f3893e231a16fcbb729010b3e3328694858f147c85a8fbd057e3cb2151cdfb1b620b046eb4277a682410c87582171efd09b6012825484c709447dc855b1f7509462ac85550aa63ef20f8c1f11b5d09368ad8243858242c2103cdb31c0107c66ea82c11be907b67d99157058242b20f5c0f518e607c2034c1cb00d104c60e58131037224aa0efca3d0b5a29020eec24304a5074600885f8828b09dc39f82d7108d029e48e80a7122904c60e580691359034e2059056814f077448140a3a6fa0b8a04fc02108b22342016cc55005902666cb81311ba101de27f8b3480d307044284039807211a202ac47d163214145884013888217c2008c01306fa015432881d100aa0cd45b0801080ab004c12781d103fa01a404c931f00ee027c02a85670701027e7ac8e4520ea40ec82d8563006e19140ec87290df21cd4838407783a201a404c931f00aa159c1c0801300d2026402a8147013e0ddc03b409f8026093c72f90cf080e18dc9ce82fe813302640348013049e26440bb80fc813301a402a8013049e092c04c8273086e4c5c3a186170fde0c34a2d83d2813301541bd806903a207f4009824f06ee01dc9af8263097a340c355407787fe0912034c24d00ab074400c85b500d208c41158087126633ec04f83db0afe19cc02a92cd26fa184a02ac01303a216d404f83db00d208c40439187049e01dc04c935f118e0f2c3f7805513a1027e00c801303a201a4069837719f608c4043808101460f5c9ce878b0ed20dc40b58121013e0c941e682f5058e1ab204fc01303a224cc25880690462134c1bb80870b6a093c05392fd013e4efc49186370bb60f0436d8250814f0064441858f04ce0f02051c019002607442d8806901a60ddc2398231010e08ac2da81fd049e092c1ec857f0ce60dc40bb93d3093a028c05382df09a626442ed83a90601028e1e593fb07da028a069c01303a201a403b89330462093c1258371028a0f5c06984b7096212545fa414588e608ac2d885b503fa128c05383c481a7134c17f80fd08820f045b78743014b0a0c2ed4099879a1cca03bd28d129603f2034c1d10b6216d40098069044e01dc236809586ee0cea034c01303a224cc03485b5003208b403b83db080615fc1e58d490ce609b4127801922d6210428a8bab03d62e1c99580990c86046203bc8c700d307442da8013049e092c00c893319f60bcc19d81ed00da021c113917100d21734437894b27f24f849e9910f00ee05141e08433014901de0f682f30676004c12581d1044e45c400c85b500d221bc043824f0b9a4f4c887879b00ee077c1034069802607440f6822705e60cec2d885b5003202541b88068812b113c8d6406980260bcc0e885fd0d9e092c0f6822722e2021c040806d06760e2c67d8933060a093c00c809507ae0e9c9e98145059e01dc18184a1054605ac03488c901760f0403680a50132176c0698250814b41bc81080a51fed0b3e0d7879b085e351a0a2d3d306760e2c182801909f205dc24a861305de0a8c0b288c907822c9c2ed84d30506124c4698144812b02548ae849d03bf004c28783b2812b004c17981d1049607b41139171010e0cec499847303fa093c00c92790f362154167809503be02642ed83a91321077e45984d303be264204ac47303fa0fa418083c1012a176c26983a985060942180c8b30752103c49442cf83a207b4009824f05e6092c113917108e607f40bb830109a6176c2208b6f05060b3c4cc4301844e07f404a89370bb60c046c643c59756062c2d5840f101507b6179833b03a2006411682ed03da19cc9f08013126633ec12783e10c261e2c0f584d2860316aca2742f386ee004a167c40f0a75025604a905084a32dbc285879683a3006c167801306e20df41bb81d10326093c2d481b70cfa0942167c1d10ca1097e13f8a6c84a3241447988d7120623d430b865b08d507460e8824d80260ddc008420d9bf63a24070907483d705744178baa83a3006424b853d002505560108155048d0636368867e83070da454c415989862a2a0a2c5db01822dbc46182830db9034e14192528027034c00985b70289029e9c881ed1bb5027608f890e813302644a8850512b9) (ReplayFast.packedGroup 6 0xf9601a8a80864b00d419243ab806a10020b2c03502c90b8601a82e083f300d40fc4005806a00121c6c0350a450e1e01a8470812f00d404b429f806a1142112c035044906b601a81ac834b00d40d240b7a6261154a0640af86ee02dc230801b015e209a123c2cd01b503260df828f0b86030c0648698814f32ac2c3408d814e006a00ac015004202320edc01104a502360468784836718bc98940f3802e0a7c07941a38bf210da091c48b091a036a088c1fd0036368a004cf011df6002424883e91e06178c6ce8e9f01b6190c369852a8013048c77a83d71df60fa478181231dea011474f81111dee002461b81fd040a485c75a40098ae20eac1f48f0302463bd43e980091d7a16441fd84111df23bfc0cd8efd01b500263e986f51d3e002410b8ec4801315c474f83e91e063b1402783fb03460022005c73d233e002a0d1c41f0bfe3be20aac1270a9e091c334815482470fa4781840d1df504461f48f03016e383420a8efa81ef25242d68944806b048c01a81db0d921adc1c6838701ee04441168065241a1014a1c40f782461b240d986b703460e341c380f707c9101635b838d070e52545ef4123994a303409182d71789048e6528c0d17d2048a1f9c64305410f9649280110bed0f6e464842a81c7392c0719072878f03840738e86875b01f44b841cd8ae607321c5ca6f143209fc49843858db214a21bdd135229a1024744430d869e105420e914b061a3c748a18fa905a605dc87d435d85820eba186c41506190d3e1a78e2e83370fcc24a9187002a005c0cd434f9d260d3c16b8e18869f3a14208834f1d150a96087804b0249068615281a0869f3a4c16981771cd10a9615283fb069e05d41bd434f854a10141a784091d160d748ab817305a628da1aec2a5080a455c15284051e4a0b5c1a7c2a5080a0d3c7d943578a261444621434f854a10247178175054a3ab42048e2f1f760b540bc8f88854b44c40d08411226e05d478a83fb1f3e0fec16b913c8343068420a896a8343068474240a7814e200a098c333003501a60348130808301041524325808e1e22184c71b046109c65a882708593196427f84e0822304442fd42b38676265c1a0422f81de471427a414185ae449a033c1cf08721424281806715fa10f459740db81b63cb4159822f1e21036e0e882b3004a3bcc1648f111d62159400880db00ca36840a0870685933ac476982171e550ace1648e1d1e560acc6d08eb107ae01947898f2100223cb41fd8f19061210445a48f26861315c42ff8ed3083e085c5ff8cad05b31f4c37a800885933c841598da10556105479642b39da60acc0738f2085673cac1598f2d0bca088c0e882c91d6231b439486f915e214aa164c06d06050ace03683e4845f10347904105843a04120d8c1fd003506a6159802e83431024898417d835206840be41ab94b2297426689788207142c16440b182ea1a6a053c175015202c40818b6b014e3294091c2c118fd029e0b980a7016202a40818202814f0e1c1c680a70d6e1afc34b80b7241a142c34340b18246011c0d5803503b606c41c586c5070e006c9bb833f06122c5c9cf80b110ce2cc20d5c123014e1afc35b838b071a0e1c4928ca502ea05cc64c8c830d2e19ec1878c7482474ddc9c5864f024606ac0d886c5118e0f5c25b41ab8246029c0d886bf03561b140548499093612d4279838b071a0e1c032939f07b64c5c1ae8cc8824708bc01a40a7870e029c09182d90069029e9bc85450d6e01f401a838b0d8a0e341c3864b273e029c39b8806864713f42828a4085cf05443078356854300dc102832281cb0dc497e40d991ca256203ac735070a4e12017cf73005e3f7485590b3040a15cc06c8ddf006201d206cc0d9055642d206ccf7301ca00dc72c803b1dc200fc84c800100f200640178fdd216615cc1028559215632fc2f185890fa61bd48cf800704ba0f5c84f8d7b078e428c20f809b01b2182c0b483ac81cb00bc7ee90b30ae63dcc1028075215501e6032830280eb40c4027c2a117fd00be81890b3005e1794027402f805e013e85a83c5009d00be0278f73206242cc10b8075213e00bc6ef90ab01ca32b472c803b1dc20ed40b98f6280eb01d402790312156039c1eb8dde80eb426420690aa809f013c84c80751bbe0194855840d069d01d67b990312166085c027909918121ca437c872f0e16071403680790606004485a85e5099614aa027cf73206242cc10b81d1064a377c63682e700ea0c0c397872b0e52427c027870b0e9e1be42bf8079215604f42f48ee1052614ac262825d129a07ec3c591ac864b0c940e890b32062019411390ab211219442f4864712bd0c960e88f73206242cc10b84331bbe0194192890088673dcc81890b3042e31b4173872b213e1d3c90590ab04ba17a414941d180fa07421e2c0db002100be2ac821d005e31b21e1c559005e4d2a1a7c01121690c962f490aa855b139c65742ab80ca0042130c8cf0d86134212bc26107d20f441be94890d3647241e28595118e0ab412b8127017202cc0ba88d1030a0aac3d594311de50c7e936920b069d0ab624088c684c31e641f4837d04c22634372864c84c30fa41be94890cce1e641be81b7064a0c7c46384c70992516c13082ad24da315494789bb131208cc0ed83c3119651c493e431f863e23345694257a2f62bec12b442f896a)))) (q (q (q (ReplayFast.packedGroup 6 0xc040ed4355808e05cc96683fc85f3011c9be8399118e05cc02384310aa1019e033820285c300841ca42df84a605cc12a42d98386070449741e78052079c3c242b5856a45ca064c435019108060188400826f00fc17040f3804203ca065c9db032503161008358809f085c027409d8d8e027201cc03905f20d5200fc01f147d02be5848dc0803f04dc0158a470196007c50b8973018a17c200fc0cb03a2290c0158a47015e240c0e082d9003e27d2065c1d1019602bc44d82d98056291c9488a0906ce196c0e88a43026e25cc0de82858a164c1a065ca43142e2f4c14280cb13e904de09b8441120504de03e843f148504ce36a8780819b019406685f3026604dc228429b80ca0f9a06ec81701d6064405f80bd01ba0d449a9823705361bf2158c0fb0b550aae0278c2308420b6207dc48d01cd020e07d8c630105023e04791f6854b183424e4267962a0a3c56742598086012c1f0418f8a5e3c3c247912882b706a42c74121849e063a03dc07b0556056c00d893b024207820adc15b055601942fc843709d5056e03d83d704b2168c155815b103a143c1678d5f195e10a212cc2ab0bf2049c022807b07ae0ef412c932300ca0f4c2ee80c684b318643ff845904cd056e03d83bd07ae019402281270932056c15288c904ce224c2e893d3195e473c12c42a5824201ea0adc42907b6043c237407b82b6352403d865105be17e494f415b856201ee1da815b07ae0194022922f05be17e400d833500f62e3426b823880f700242fc82df04c2357c39c8279035e01ec11c415b87ae056c01688c682b701141eb812705322e345b888750de60e02063d075018e056c76540c7a0e2031c3219074818f031c0b989fc818f118c1529075273a41bc2d4846108be3d6483885591926031c7ac8e45006e11846949070818f1cb439487e10df22054295858b0cea19c406342a5884641c483a864320e6118c230845f1eb215641528499093641b483786030cee1fc437c873520b611941eb8dc888cb41c483a864308be41cc23182a5093641bc24c906d0c0619dc3fa873118da3d62152c2a508c7118422f8f590b564142230c1fd0036256a22fc8ab20ea121c23c906f20da066c9ce81751139031e2b6856f018d043608686430f95115e00d83de88a321c46b7444f81360044341416182c205ac0d2443d807e19b201ec03d007635fa1c3c2d71b850c8e20a834e80bb0c8c02e8a3a86ab06b41aa838681ef09cc07b85ad0a7d0fd61fa8a410a1a2892207c2d51d5d103616882d301b506a616681a888172bb4267437b82f64cdc14784d286034c8c2d0420da29a3a2401b914b278a34a42f2872b0e9e0dec38c840b041a0c0412e825504b60dc43ea440b9d1200dc8a58d290e521be48a6855f07ae2fbc89540a7842e156405343f792ea16b44b8422f838208ba10fce151e12106c78f40e79dd23b0c10f80e71dc9087e74e840f1c160ee4761840d1de20aac6cd821f0b560fdc2058ee71dda16749ca848281cf3ba477785e901ce366c02283d700ca006421e8ef10bf20fec20884151dce3bb4705819b013619443799336887b039c1558d9a81cf0fa42fc8ee901ce3bbc11185e901b619443218a430f1a257a0cbcb95032d10ee10a80e70e0d0ad616982b4843f085410f8e9c887310e41238752887336a45fe8d92841308246c981ff1b290f9e8e583e107be0ef41f342fb85f61c4c47f42bf821e338212cc01104b1009e915806b057d008e011802680bb142c51a405b80ba016a219c86d066d107e12d825506e205dc3ea85c8878f105c2068fa685c300c4562404d81720132071c3c701c5016e02d82e0848f0b2c123425f8e6e0a2412f4209842a082474b4405a2d6260a178c2f105f208a2002c0050efd0246088809082f72dbc0bd84c3099a2b62063c0c725610f36063936e8707031c3e441f383e622d47a941f3807e00ec76340d383e641cc069907a83e707cc828841120a507ce20681f28057095c1be802b06af0fa412d402b86fa00ac34d948906a60e0c91d833b05320d5c23b402b86a601e4015807900221b9c1e68c770bed00ae91d802a86a70fa41a9438387d20df4058825a83f309ac0fc424f82ba0bb407e40b182e602c2086c5570775031e2b080c70b5e16f416b810d05a605cc1c140c78ac2031c2ba841d0c5216f416b82d3021a05dc1c140c7849e031c008424f8b7a158412782d307050bee17d8a1304fe29a211ac553022208d2200c21503b10ea67bb841b1efd0dd615393a505510b3e5a4825484d326dc92f88f881bf0b3c446807906ea2e245538a7d1506223406f82cf00f20dd45c4862b1a660dd45318079060a0da4008826906710dd63aa888c859f25fc1678375063a298a1bac88d0dda0b3c18291d0859f01e44868a7d08820b3c531837524762a0a1baca7d059e298c03c890d12fe06e444686d50a1614a43de87bf0e3e465c1ba89eb00e6466c261918f01de02a453d8a71032a0fac0a18377023605c21bac99b111909a64468079121a111421d8a7f04d229c2167c07914fa223400882cf15060d4e1be88b6859f01e44868349111a0d844d0836915060fa41674025804a096a065c0cb003650da15fc02908c61da210dc3530751083e15f802e8403083c100821b2005083e7dc820f1e7d00d601a8374814300d405043a9806a0ea2108c0350421) (ReplayFast.packedGroup 6 0x67e0b9804e82d30fa48a58fa905be09240b482c1215105a67d4914b22923a149f7872d0fc21e2c8a084790c06075c0b4849b083a067a0ebc2c10cee42a48a1849b02d102268a582cd21b9002e6cc80c6800f09640eb400383a2031c1578089222a001c7368003222a154c14d40038006031c7c881fd04ba33c4a4e872b0e520e3c3a786f9052635e42c4852b01c23fac2b5863f1be207945f08313217d001e044825d222a031c1f4911707420b4400181fd1f22002c1138feb0ae608d43e987dd233e1cc40038d288017002c12490f11f22022411d9115018e0fa41d0800303fa445c2a9825d1be200c4100874d0e521be42c4838f03fa14b455183c08017445406383e90742000c16891170016094a001c3d9018e000c06682231be10b467c890bf059a4462044cf91011243c416882c5217d0b4604490f11f220c0c1688f0886070fa404482e3806a096a044c3e905c644cc12a87d501ea0222171c3e9222e0b8c187800b8806092480d8f91222a154c0fe80c71fd6002c393934b06050c3e7c890bf05960c0e0b98f0885c70f64063920b02220b8a17cc3e907d90b8e06682af87d20e8214dc3e9222d09e61b4897484cf048c750848f1f3108de7208e710bca39ca117d39117320a9a0c7c18f14a60abc0c78ab6844b048c0c542198432332c06d421985a20b546db421387523892102c9ed00cd080e2e280c1088a08ba01ec03d1d4104ae49280c680c7018c0b040dd805626fc3aa8acf1286099c1018abd16322b0445e88c10c7e035434e87730fca1dbc3f6876d0ec61dd438887710f4a196c37081bf088621242d6830b0bda0e5c6e0861b0c2a1a9c2df85c108ce037429987c70e461c143d387d3015a02ac37d87870e8a08dc1a8834d03222dfc077821900ea04aa101c0d512861d5456786e104ce26fc18e81cb0eda198410180df240208cc3b987e5252a0c2c58c420381aa1d545678943137e0c7490980c915e503564e08b1501aa1d5494f40d595a2035403c853f128903569ea80d482fb0cd428b40d580562c72068c0d502fa034421341db9d1220cc7154117822e12820e7c111003d072606185c3045d03369598a3d0e2e1d5450a80cd079e28f40e48a4527aa25c20e4c37d0a261f0c21640cd819a28541bb80cd142a07241d683a5147a1bb404940cd947a0eb426680cd003d0716265801e819b28f40e786e3075a06ec23a81c5145e0fa4066807d0fc614a41b087c5116e1ddc9968a44839f0c741d640cd819a112a0e2c3c9075906b627c83612491063e8b78a5b050624820b4c2592599013e7d6820d018d00ee7de804f007643b2027c2470086420c109804f225216ac239937d1919013e01d90ed229a420c162816900f500ee0328019031e00ec8038227008900ee1eb912d22b6057c8a682050076036c8418c230fa61bd43c581ac8077456c1eb912d0ae2453401d804e831f456c89481cf031e07120e7d12922b607142398b8d191907160e29082809f013c84141ad8a42454a0d2d3390ca2007a0b4c3050ca251cc2fc83771a79057e2af90c082b70d3c74841538c5e4fda04bc58f02b63b7203ec02b00bb0fd403e84f900ba054c0e386a1012e053601a81731d19025e1bb834a80fb13e403e80970a1601740a68a130dae1fa40af86570d4a496c60583e3146205a421286a882d3284c47f81a528921dd43ca8425248e286a0afc0970a161fa403e814d14261b5c1bf88ff039e05a40ed81a528921dd43b687110f2a0e0c31081ad13e231f420392a502bd06b637585cf290606b20edc09700fa142c02e81690fd2284c36b837f11fe06fc00f84f70fe61db41c186250c4627ec96e8a2c839f142c3f48a1300fa23fc0df86a90822109433584f7157505a604b850b0fd201f402e814d142623fc0df81690cd613dc55d85a928f6302c51841698a1605a20d2d16505f505a60b4916513e105a62e3815f884a286a0a6ca130dae23fc0df886310be0f3c0ef8a3d051e1fa4a248dc10ee61a942df85c10fca0e4c1cb85ed0163185430d899c812f017427c807d012e02c41bb8127838e054c1a5803502fd02c66008097812e29144ba8a411402133496e801f066e1d2204bc905095e2864500845525ba18bc18793f70192288203ec3f500ba01f45208975099a28040a5801e80fb01741fa84f90a16054c40c806500fa28f44b781df10c2054c509809703760a6c2258a1b0b8637045a69138812f0d84256404590d60e44022805f0051024e266801e81234bfc8c48848811b487c11182171b69019e3818cae808f053443f8aee806b00d400d804707bd00d60b9816902ea00d4956812702be019c11289aa80cf00d40da822c808f00d40b9812701660c9201ac2f9006a05cc564403580ce0be402392cd02e6049c0b4808d0c5a00d404b84570afe10ca01ac1af0069023617c8173024e011c04688f726fa2132046c16902be019c04683e50121023617c8d5f02d2057c033801b011a479c1ef408d834a38a413c406790ea05cc0938067011a0c0a033c2f9008e4df40928b9902e605a401a833303a24b340ba815f060a01a41aa8067039e080c06b82390126149c5c48c0515562c2c3b8875d290650541ad8abc80cf0d5417c804726fa05cc0b4803503a24b340ba815f05c64b5c05881db2906301c03380d706b30c241ef41db87ae520c1ad8c0700ce)) (q (ReplayFast.packedGroup 6 0x54065805d09da00541b882fb005600441a883990576130402c809d25b60d52065c01106820a2412f838b14a6016c02c8a49098a0c7c04e408b80220d0200ac01500bb0ddc1f2401580560dc400884ed085a0d04045805d0cb6004400f861700fa1d944fc831f098a0052045ca1913ee0a0c149405d9406279c1418380802b1b341ca401196c200443aa83e48023004400d83e080231944045833100222d8406680a716c20334328808b06620fd46af84c904d2130c06983bf183e07ba008c65101160cc45b083f50262005406c81110afe032c0888b610022017206cc65101160cc45b0801507ea315402e408b8eaa022a02ec4c300b9034e507828f0729007615382a9003a32f2059c21104de0e32053c80d05cd017602e81eb05160c3a02ec289051a2b5a02dc22304fe25ea02ac03509d500f621e81370079009e21984cd086100160e8837700b600ac0bc8035000a0f941248743030210a457a850b00ba005606c842713710016015800510560014359837700b600ac1b083e9060a0ccc0348371002a063c21a83db014e0f040d1843f06561104a48936d061d005601a8179000a092435986af02c605b46518275044e07a43a18429016602e401583df07aa009c00a8054814f063c21a83c907b6196c094829700d20f042858339026647cc9e681ce800b029c002835900b600141bb80a70792115c1ec83c10166078460f84c307a50016053824912c605b4124874302c6089c1ef80050c95029e053837122ba0ddc02d833b235a0dea02ac05515e9029e0158179006a0fa41638bab04e60ea420880a680b70fa4020817901a501060bc80350ff200ac1f4811900b60f5c06381d10852010401c80f7022e057208cc119045a0dc412483e908be1d0c0d180c688bf00d44d4815c8233046422f83cf018d117e01a837701960cda08ccb610a7901861138060814f185c08c4079a8e6464200ac0790029006600c80a6825701e4095445980f2480a04fc019013d063e03c818e88af01e42bc437b80f20dea06ec07901b90b6603c82d885c30064170404580f20064022444f80f2113a07bc07901ed114600c89aa804f0064013444b80f2177217dc07905f5068e03c81a2871701e41c5429180320a420c0c0790301036603c80d881db01e407641cb80f2072a034c07900d110de03c9438813b01e404e432b80f20caa122c079048910d603c868680830064020443380f215ea218c0790ca909ce03c827287f300641fc442d80f21d02214c079086d109e03c88e4884b006446843cf80f20f3a211c0791151106603c889a880f01e4269411f80f2047a201c07915e1100603c8bd287fb01e43fb43f580f220121f6c0190a350f9e00c8896829f00640a743e580f224921edc0790f610f6603c8b8887a701e4a1043c980f22f321e0c07924190eb603c9160875301e498b43a580f2238a1d0c07911d50e6603c890880530064014439580f223ea1c9c07911e10e4603c88f4870701e448f438180f223ca1bfc07911b90d5603c890686a301e448b434f80f2242a1a6c07912210d2e03c88e0864b01e4477431380f2251a187c07912990c0e03c892c85cf01e447f42d180f2235a164c07912850b0e03c88d8857701e448a42af80f223a2151c07911b50a6e03c88ec852701e4482425180f22462125c07912c108d603c8912844701e446f41eb80f2249a0f3c0791255078e03c892e83b701e44a941d780f2239a00cc0790031049e287812683a70f8c16441cfa88a29aa02ac47b00a9005600c8c1f1abe00540f381e1033f0efc1f04199917619440e741699b5605a41f48dec82d337a420a8d8f1bde0b346f08def05ae00d4004415f87d20662091c12307d23e2a091d2b71f0a048c0ba87cd01f201ec6d58009027a16347a841239f0a10447c340f981f2048c87d83e9220a10440ba9100828f04f40044123a1f60c8c1f4910481f3002488382d71f1103960e091bd231d038609185aa81a31d6c0c640a781a21cea04bc56302bd02560f58255048231ea046c23b06e2054464582e70eb102267158fab083a3e9a041c54b112901ae4e485ec80cb3ed4716841b1f25013e244848701b500e67af8a27210500de3bd8b2d0c1100b60468dfe80473ed471884191f2d0046714878b109900060018461000200441f48173009e190c1869148802300441ef857f00d6012c00883e9005a1e2c01b817703a605cc0b5930101f2008c1618842804715fc035801f0bf2031c015882b004600e415181db01c2134c8d682ba806f2dc4092829f07be00dc23b8094806f15fc5cc91e7108500b600886510462007a008c011005a4e748a38173005607447448147080e44d2016c19f00230ed400880891f5100461da8651003e031c00885a90bf24c7c032809701ca00b40f28c0117e100461da8651003e074c01b8fab012e043c0b9802b03a2051c1258083002100de2aa83b5059a00dc65981731cbd00de2aa87290df21cd41eb90ca8003118400180011ff23ff4321878b1fea11e43c58ff50c060fa47fd8ff902ee3fdc06386770bca1af2000c1d70f1600047d2860308f20fa47d581690c8609442b980c71b32161c0bb87d91f4e1f8433b400182d2075c32183e904a2031c00085e502e60a8474340018ae6161c05387d3000200dc8cf81e325820b7416080e52022092472841d787d2) (ReplayFast.packedGroup 6 0xd2c0c388090ed64d6427183e3080e11241e593f709661b045c0421f855e00ac192850b04a216b414d8617098e0e941f4850f22b1084e1b4834683b700ac19240bb838e094494883ef058602ec26e41d384a20b0c2e28275055e01a446241b38cb6032a0d7c01503a1069e0db87a0816f18bc9898455016e069c8bf93f708fd014e04d8052834f11540d981a709e105e61f583b7079606bc22481d3085505d61bc8130817f16b405f4145802202920a0c3e902890196032841d1c4d011e0f581e300562bbc57382d9154a1efc3f2830b14da1eec3f6850b188e2ae40238760827f03f408f83b30ca2026c1f48d99042204fc12f8ea6823f091c04dc11f013601b400181b10561047e036800307d2316c7bf409b803601b4001809b03fa16ac0368003023e0fa41dc8213082e05d47bd411f813601b400183e91efe006c0fe85aa813701b400183e90136122c24290ed21d201b400181750836399a083c1db0546047c4bb40cd8c7e0c64196861e80bf17a4066405582823c32005c05500be0fa4005405580aa0fa47d58175078d015600080550711017e7d68ea71f52017c321806d09d600140018651027e084202fc3e91d4e3eb47d582d500be0ee416b84171f4e3e140bc810680bf3c7c1dc821f082e3c6c0bc84ea80a3014402f42cf805609cc0634085814a02120e8c5ad001901de0e880768257074409542c983a211620c7c1d1031d0ae60e8837a81ab074406a402583a200920abc1d102ad09ce0e88272856f074445342b583a20fda136c1d104d90ab60e88384830307440c041df83a2077a155c1d1086d0aa60e8832a848b0744122429383a210d2146c1d10fbd0a2e0e885f4850b07441e7428383a20ca2140c1d1080503de0e880f684ff07441fa423983a208e213ec1d1107909de0e8933684eb07441e4426f83a20f02134c1d10759097e0e883a884a307441d0424b83a229aa124c1d1130d08d60e88a74842307444ef420383a227620fcc1d1150d07de0e8830e83df074418141eb83a22baa0f4c1d115c907860e889ca83b707444c941cf83a22a6a0dac1d1049506960e882348347074452d41a183a22a520cec1d1149905b60e889ae82c707444f0415f83a22cda0adc1d1165504560e88b06821b074454e40fb83a2076a077c1d1151d029605f80ef01c6029471080e31c9a0b5c703804b09364b3418340ef81c602947238411018d038e06280e281cf0b5c02040e383a2031c45d80e681bb105470340cd8bc60032062c005006a098205fc3e90019010607e8261008241641f4800d08360014726404184c203f41f4800d00823934052c415018d022e07a801d85da007201fc1d1011626ca01cc1d113ba16b44ec403383a234f2016c2b9005d00360168dcf0066415c00683d720bd0036019905720fe420c32180390ae200fc239849b093241ec83b8603001a149c063400d8952102c267800d1b0a1e9a01fc1d12106031c01f907b090e149c06a8443059100fe0168dcf210600e40218177259a0ad2019d0831ebe00fc0168dcf091600cc7e7801b03fa41fc2b9810c80673d7c0168dcf076a0b34821402d80da00b401c8033006a08c40d240339c9600cc83d8413018d00ce01981d10072420c83f86430936031c44e80e3033641dc23c80d5062610fc06e4033a0ae3d7c2b280a51da2317c3c187311ebe1594019806d24ae0762052d0831ebe0b3482180350339026e07d800280bf02fc077405982f6029420340458342177c0ad4017802e009a001c04500a640d41f48683218a3ddc10b83e9218e17940e880cd0456017c00184151cb60fb400190c7082a396c22785e5022a0b3c0ba84e9195e0ab422e848301a901160298045018a057c31f801b02c6016404d81d107a20f5c0f0844b04e622c42d6929e82c70fec2e54059882a01620afc1d101cf19441d440c5a1c23de417f80010ba5020616b80e6808b014c1f48081008a03140d2408183fa014c1f490df21d6057c86a8f7f07ae0204866857102c6410c0e8918116f60f0c73280e707da06d400b823882c7014c1f483d7219a3dfc7f083e921d6156406c865126720b5c39a80e70fa61bd48db8521094e438c24c88c682bf0fa487590df02be07f47bf855920864c7c86685710555057e02983e904ee0fa486f83d7219a10840228fe10f66097400a904280a7064c6f282311b8e004400f86431bcd0146028805305d505767cd82c1213905561e5932e826f0dc4226413187d222da095c01125860332048c3670121049641b834c814f109c053411f850e080a08cc3e917f5045e0e8812a802f005c17040f78022100206cc03b1c05034e0fc81f6804300840aa40cb887e0a12059c3e90345027612a80b30129022e2d689ae80ef2d0403b8b3a80b30adc41a402784b2049200ac01509da004420c8059004e0a0413f8402802b022c02c801504fe0a1c02ec1d10199005600a801100ba027400f84230f52078a04ec09d02be009a04ec059002a0a0404e87a9080502760e883fc80bb01641c7827d02be0f9202dc2c3099a0aea02cc1d100b2016c4e3834c80b7016c02c828d130e0044266841880b7004420c84cd0585016600885eb13e10056008801500ba13b40158371013a09f413f838b0706078c02c825125b6005404e827d00ba13b4008827f03c6047c262805a813b0dc4015805d09da))) (q (q (ReplayFast.packedGroup 6 0x2c406f836107d203340778c7109f2142426483a7131503be05880df09920242058c0ef016203de1b880ca816303bc035c63f06c203341c78013153209bc1a6887d10f216b40df844300d6370435285bf0b8202c41cb40ef87d2144c1d340cd819a00ac08640cd8492068406684c901bd03361b4805b002602ec066819d06661942066c05b0cde032c1b88249034a06fc18887f30eea1f0426181f908824a5c9a784f9016e03ba065c0bf0106032c5378363019602fc1498a6f021a0d44043924d0eea1f044c581590992037c2cb814b1525032e041865b017e03340d2834f020a0d9406540cd817e0704066824b088204cc3e28777265a0922066c1c10106196c05f80cd28d6032a066c365051e0d22054c333290d021e04380a8818701cc4c240bf817e030c0158a988187030c039c073005602a2061c013133602ea05fc66f002602ec0e380c318024d2405f40c3838e004c05d934900b502fe00980bb065e2aa2041c1ab0106297c00980bb177a063c52981a3073203ec52c40838732296405f8a53031e020a05fca5912f2004c05d84c302fa295a054c05b153d021e02d811480e7016c015811480b7016c00980bb038201cc0e78445010e26246008c5106ee0c1419786b1149e132406f812715224d3c3de87b90eba1d8c3c7883b14ba23f414a818525de03fc54493f714ed021e039826914da020e1b4834880e7020c05f8072810701cc17287bd0f721fec04185e10daa004c05d84cd098e190415580df079a25e42ed836d231645e4358809f077e0964043804c8107004c05d84cd05563004182832f0c9218944bb4073899a0922009c1fd0026005404180cd02ea01cc08681171532262c36f893906ee0c1419884c314a22a2c09484c901be049c54984fd0312466c46a811b0152030c0b883eb14f101ce03982490b5a0fa40fe8015001901ce0fe8015019a0fa4041807303a206e400980150342110409987bd0f7e24e41bb871f232e0c14095918f0986065411a81f902860fac08d83fe819b07f40668015059d03361f480cd039e07f40d7408381220d3408280cd057607f4009817506a20d340d28015087e16b44628aa50a16020c35386a50f7a032c3ae839f06aa04a418a80f6819b03340fe810701221334092410783fa00540668151078a00342d6802b022d033631f81fd020e054c2c185db28b6033419e8052820f054c2c181fd002a041c266843f012207244be4107930a0d343198a72819b07f4066832d062e041a0a9c249099a06820a8c1a500e6092208bc35100e6262a082c1c1037a0242009c03f01760c6c0828117034200fc00a83450025045e00a83e9001a16b40158273022d0456266898a81f7111407d4105802a06941f4800d0b5a00ac1a840bb93e2259444780df012604141bb893912ca049c05d4105802a0fa4006803f07260174222810481770fa41c9805d088a005405d803f001a041607d85ad13ed03ee1f48131035a0e9a05dc9ef072606e405d89e701f605d44fb40fb8cba011c02e40bb93de01741c98445037202ec4fb8659269e13fc3de875d017627dc376839300ba11140dc801506da0e8c22d830513ca04a446285ad01961a9c44a80f7857a0ba2072c49b040a0c8205ac3e9188200d407a408f859a43ca03bd15b020a44b2034c40d1021004e06a808f00ba00fc37180130502024416480f7064e0d4c0e581b50eea1dac2f880b302a605e422a80fa8027023c02e803f051201a405a828b00ee095c009816280ef00fc19f92dd28b600ac081828d0f4101a601f805d0512023c37181c3099a0c9c03981cb00a61dd43e08069067e4b74a2d802b00ee09f2034c03f00ba0a24193807306a611043d085f101ca13f408a806902bd023e02e803f04ee00441a9808f016a130c193801302b502d61a98bf702c5023e04884c303ed00fe01f808f05521182034c62f02a9011e1b380ca807f00fc1a98ae902a207a201fc16d011e011c2c1803f016a05ec048827f134a01a42a1417b811e05b4023803f099a02d60f389ad0c662b1a01fc047011e00fc0f380b5135a01cc262805315aa516c19f403f808e1334023816d011e160c0488069007e1d42034c50b005626ca01fc03f02f6516c19f8256808f01a40b6818d011e03dc0f189b100e6011c5708ae70dbe078c2cb84fd0f72474c46a87af14da06440618acb23520f8c92c926115de31ac55c416d83d607bc0478283030e05b20c6c18d055207a20c6c2a90886079a0c3c0730682014a0a8c011017d023e509807d005628640478a110cb201741c88445038205442d686171129023e50c805d072247dc3df87e5011e0d8418589e918621df2047c18d07d201741c881c104a6023c0c38a02811f215c42d839100ba08ec4f4807d011d06361b88a0300ba0e440e08187805606cc50c4151872225a40dc805d142600ac50c81511406196c3be80ca82a3007c0a88a1906e604c20a8c3e901ee074402e40bb86de04c2048c251055e02440158325031a088c03483690176311c0d9837e817700ac192818d03a502460ed82510b5a0abc128843f03ae061c6af8659055e13fc10f8187073e0a8c37682510dbe02441bf815106da0e8c19a948305a20d6c42780ba843f0abc111806906d247ca0c6c755030f094415786df053600ac19286170b5a10fc285821f03ae196442287ad031a) (ReplayFast.packedGroup 6 0x8c42a081f5002a0662003c00f021e011c177800702c20f9c0134007801e0fa4003801502e605dc0424047807e001e0078177000e043c05a8611004d001e007816b00060bc41f48229026a0bdc00380a105bd010e1768028802f005c01fc0030077064c00f4017800608c2007c017000a003a00bc00f002e03840fe803f042a00e401d403f87d20034073807e8077000c04c81ff070e082200bc00f07d204e400b845304021cbc385821500aa00ec2be84a3101e035411b85e523de212a01dc01708a60854001822d003d005e0018d9f05ae37ca007c00f0006038421c821501f9003e12380811035000e00b803b0006003c01a8f628007003c0d8806d002e010c96683e908e616ac001807b058a096c01a80528007005c01d8035001e01b4001820b011d00ee1f4800f04b5005e00781b1081a01ec11e8bd90b55003e01f800f008e01b40d48053000a00fc00783b90002005c191803f001e011c1f482430075005e007803f077200041eb878b07d2017c12a805101ca005c11c405180a200fc1dc800f00020f5c02383e900761364590815c80a300fc1dc800f0002011c1f4800d082a0c1a023c3e907720f5c0b9800101ea095418080b2801f011c1f4800f058e011406d82c106ba0014704404585ae083a007c047007e00141eb83e9036201bc028805d044e03d412a915d13e6011403980db0c8601c429587dd0e624fbc70b800f1c2101ce1f481b100da0b5c1e180d9041a105473b407187d2139475d82a11e5101be1f4800d01ce0374063405180f20b5c8b34047807e01b41dc8247000500fe0d8803f0086011c2d5847302ee028a023c3e9008e00fc037807102720ed4039800503620144439807d058239d48938cb30bca18f203ec02f0c864252039c4df0075014602882c11cea449c1508ff080e3003401a896d08360c1a037c04700da06a4029403f808e06c401f404787d2011c02192cd02e605dc1528254808f06c40708047000a047a023c04707d201ba023c07107d206c4036805305963c3c707855f19661ca437c8f0d008e314a038c1b100da01c402192cd08e616ac82c82cd00a60ed401a8fc701e20fcc720407187d200342af81b103e60764397870f00b501be07a826d028227cc113803880b707cc2298dcd0775014684a8e4f05423f5a023c6471e1900fe11285ab031500e61f4808a8053044400fc01f0052024c3aa803e803f00fc3aa803f06ee011c0158029003e071451280510072281402d8c01003648c43598ce706ce111c035c14702d1016e26292db145901463cf803e80730fa494880150071011e015803f148200a43aa8092807f0a14014803f037600ac02e807d008e077c52087e9014e02ba023c03f063a1e849ea818080530144014805d12de0414948802b12ce25d432d804680a301ac02d836102620142035c27f007e0174048896f088a01f40d3405b84fe00fc02e809112de111403e924880a309fc01f8279012206fc4ba805d056a01f422180ae8073077c0064029805600a400a805d12de041400985c5118a25d2014c01300560fa4014820306ee094c600838f06be084426385ef065e130415b81e10482314447e86b1030a027c12c842e8053024406083e90b8a110c143800d007216b4082899b18020ddc4f18253098e08cc4e28265024e1d2c08187c10559004e028801300520df4043402986a6014407b801380a2004c05d806b00b60d7c1ab805100d600a44bd8029069e070433780cb00b6004c05d806f0c620ccc09a80f308a101be0378a6700520d3c1258445269e1ee43c7805b0992037c33780cb01fe2984261948314ca519c1e593e50a9101be26480df0cde032c287854680d700a4035802b14dd01ae00980bb06be01cc028c06b00a2037c0148a69002602ec1af88a280d700a4534836b017d01460148a69017e068400980bb06d626141af80a900a20cbc525806b23fa2a6430b88fd024e0a5454685ad276a196428280d080d700a40e38a6880a300a46008a68805301441c7802900e609ba028c02900d601cc06680a9069a0c742ec87750e221dc43ae81bb088601bc05680ab00e2020c52580510161020e014806b00e60d34066831d019202dc539407180520da4041406f805201ac039834d019a0c740648a7308860e3c2ec87750e221dc407580ed00e201bc05e80b7067602c412b8182816f00a403580730152516ca0440b1871e00a4035807310fa02a43fd875d063a004c19d8a4b04ae189409682fd1532073432440a980e62a5a041c02b010e2a62035c0c3005301ac09880291532020c01480cd01620a3c0df836924aa1dbc3f688491519020e0148013017602a405881bf00d604c41f480cd0a1e261454c80b7063a0da42d68a8521720ccc525854726da020a014c0cd01620a3c0df806b0262032c22280ef0d321e843ba84f90f8200a42a380cd0be21534549402981de01ac09880cb002602ec0548631066604d432980f3013645e40cf802881df02c4066844500d604c4147831d0426262a054c0cd0162037c05480ef0a120da463840ef80d604c405480df0992262a054c98501be0334058806b0262004c05d831d023a12fc34c87710ede1d5c3f68a99150a0da430e82db0e420a545468137010602a414b8a4a81630d340e1806b02620d440668091265a1dd43e08aa480d702c41a9806a8163)) (q (ReplayFast.packedGroup 6 0xc1f4837705c5000e001813f000608c400183b1003d000e000800506ee000c3aa8007002a0cbc0e3921d18a21ac41ab82990172061421288c6800f0ddc1304005800600043aa8c510d661abc0e3837700ca0fa4129805500560d5c14c80b908a201ec0a783ab02fe00ec8ea8c4880070024000800700060cbc00286ca80130fa400f8111000e006c001800107ba48b42bf800504a624ec02681c701a5001e1f480030002096c1b58255000e0ed44f99132800f0f84001c3e900020efc0018005127631443aa86b1013e024c071802f00d2179413b400387d20004052800704b60e741cd836b013a0cbc00e4001801219440018001006a0fa401180248007002432880030002024400583e900ce0352005c001018a0032001c009001600041f480110666128c3658005030a000a005c0010015003602883e9007e0032005c04707d2128c3868261000a03d48ae400180121944000878b00120fa4052800b004e2e640338238801700240008d5f290600d424d878b07d209540448c07016632bc00c40018002194400440018012051419983e90016096c00983b507ae0be4000800f07d2094c00483bd016601b41808d5f03ba3084010401387d2002c12d809300120514116801301c600bc03482990bca15f400b4013801205141f4800b04b6012404980a5045a0fa412d825303fa002431f8085043201a414c857d094205bc03c8077005a01aa007c00f00ce03540478185058e2eac02783fb00ea066c0388030801f018c0238041018e123c02f80d480170014004814500160ccc1f4800701ea0dd2005c009028a0fa400583b5000a095419994831abe001c10d8083007a01b403980b300c1002e0048145045a0fa4002825506660dc4003857d00de528c11784a100b204ec0b24007800e2eaa004c009001601fc1f4800d0012018c01985e3018d002e0048305001606dc01c898c801708ac014400987d2002c00483410676003c046808700720bcc009400987d20024171800507d2002401b802382ee008a01bc0090676003c3c591ad05710026007803700120d0419d83e1076a0be424f82b880130fa449d83d101260ef41298009005d000e0c5800308360b1a01bc00f06760dc401b83b502160ae201bc0810115005e04780d480130efc0048017092a0ae404080550521002603e803700aa0022007c04506820cec05283e9001a014409c800f006a00fe20d803e801f018c0fe82dd049e0484021822d0c8615a43e987db233e1c3c02b805b07ae0522005c05301360114025805d0dfe08c400740018002002a00ac25d0029018600089348027018400940938002048a048c00104cd02260008088811f00040b3408d84ba055a045c2b30025021e9d680128043097401040858002098a041c25d0129020612e82aa80ff0974122407d84ba0a4a03dc81f002501e60ea801280ef0974184407580020882039c0e9002501c600087d680df09745a7406da5e2004a035c25d04e9019e0008d9880cb339c009406380023d7202ec0011ef90166135801280ab08fc009405180023d4a025c0011efd011e0008e98808b00047a7404380023d8201fc0011c4100f606780128077035c009403983ca004a018c0011d55008e0008065004500be000840f1f7900b6000813d1d52065c7514017800219e41f8400987f2027a003c003082a0b1a001c80b0003000400f8009000e000c10a8217040d00260048007000609ec10e802c8013007c000c0030462000400b800901f1005e00283e90002005c003824c802f005c0bb8001000e07b401782c1083a3a4a017c007075e3952016c0070ff9005e00283e900020c34003935c8003000400b83e9005a053412d40178002001408c4001802e00d4000802d800e1c0200bc3570003001400b83e900020964001822d005e107a000c005002e1e2c0258003045a15641f481fd000e00b416080011ba216145dc80d91bfa33c42f281090e4e1ca412a802f02021be42048df70faa0d0c14e82dd27422fbc0f84001802e00b4160878b00960ee4001822d07d209540178001007205dc0184039800608b42ac83e900ee4e8418491ad00b100c60338321041900060038000805b0fa400b80310096000c116802f005900c6003800305e900be1f4825504d60a7c097402d83fa0fa400b802d18da1ca437c872f0e161c9c37a8031000e00bc00185590c8601d4134852b061217940ae402d800e0ee4000c00d060e1054000401787d200140038045058e036c16083af1c11002600382d30059001e00b80030076005c003800901c6007600a9291003a00a2004c009002f001c0018231045a51e41f4803d0072005a01ec357000e000c1189479045a00e61ce839b06d609c2003c007007e010c19b4009807200a2003c007000608c41f48009002f00d404b80e3000610340b4806b087613aa004c357000f000c1188007000a0022003c007000608c411682ed0096043c15f8051107e1012004c007000608c4116857d05da0fa404a825501ea09ac153811302ca12841ba4007802e001c004803d000610343f382608013007c00b83e9000e07f4004803d806a0092004c139000600f4206823d03b205a400488130e5d003e2f2805c800f011c007800725fa05cc046405193fe150497e81fb198e018a023c047000e0fa40028094808f003c00389ff0006) (ReplayFast.packedGroup 0 0x8c010002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29183 : (runProg 6 (evenMask 217) (s29183,get4 s29183 0) p29183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7392 u116 116),(R u1 Z3 1)⟩,⟨Z972,Z5246,Z972,Z972⟩,⟨(R u38 Z1930 38),(R Z6167 u122 122),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2912,(R (R Z6882 u116 116) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z177 100),Z4358,(R (R (R Z7565 u88 88) u116 116) u122 122),(R u100 Z177 100)⟩,⟨Z1189,Z5492,Z1189,Z1189⟩,⟨Z2145,(R Z6354 u88 88),Z2145,Z2145⟩,⟨Z3199,(R Z7015 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4781,(R Z7727 u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨Z1392,(R Z5833 u112 112),Z1392,Z1392⟩,⟨(R u38 Z2353 38),(R Z6566 u122 122),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3328,(R Z7125 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z721 78),(R Z4960 u76 76),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6710 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3639,(R (R Z7237 u82 82) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3998,(R Z7470 u104 104),(R u65 Z28 65)⟩,⟨Z988,Z5291,Z988,Z988⟩,⟨Z1978,(R Z6196 u82 82),Z1978,Z1978⟩,⟨Z3018,(R (R Z6903 u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),Z4522,(R Z7605 u104 104),(R u65 Z237 65)⟩,⟨Z1274,(R Z5604 u112 112),Z1274,Z1274⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6395 u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3235 63),(R Z7043 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u78 Z492 78),Z4846,Z7764,(R u78 Z492 78)⟩,⟨(R u26 Z1408 26),Z5855,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6599 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,(R (R Z7157 u104 104) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R Z5000 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z6079,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6747 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3704,(R Z7270 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4078 u76 76),(R (R Z7509 u88 88) u116 116),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R Z5309 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z2045 38),(R (R Z6224 u82 82) u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u44 Z3079 44),(R Z6949 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4659 u112 112),Z7646,(R u15 Z308 15)⟩,⟨(R u26 Z1297 26),(R Z5703 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2248 44),(R Z6448 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3257 127),(R Z7082 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4884,(R (R Z7820 u104 104) u116 116),(R u44 Z585 44)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5872,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6638 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,(R (R Z7187 u82 82) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z767 15),(R Z5039 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1763 u102 102),Z6110,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6776 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3762,(R Z7307 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4238 u112 112),(R (R Z7538 u88 88) u122 122),(R u65 Z118 65)⟩,⟨Z1141,Z5456,Z1141,Z1141⟩,⟨Z2121,Z6264,Z2121,Z2121⟩,⟨(R u127 Z3152 127),Z6978,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z365,(R Z4743 u76 76),(R (R Z7672 u104 104) u122 122),Z365⟩,⟨Z1356,Z5745,Z1356,Z1356⟩,⟨Z2316,(R Z6530 u122 122),Z2316,Z2316⟩,⟨(R u63 Z3273 63),(R Z7106 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4902,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1500,Z6007,Z1500,Z1500⟩,⟨(R u49 Z2549 49),(R Z6670 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,(R (R (R Z7214 u82 82) u88 88) u122 122),Z3579,Z3579⟩⟩,⟨⟨Z940,(R Z5055 u76 76),Z940,Z940⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6140,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2866,Z6818,Z2866,Z2866⟩,⟨Z3823,Z7341,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z7400 u88 88),(R u1 Z7 1)⟩,⟨Z976,Z5256,Z976,Z976⟩,⟨(R u38 Z1934 38),(R Z6174 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2935,Z6888,Z2935,Z2935⟩⟩,⟨⟨(R u100 Z186 100),Z4426,(R Z7577 u122 122),(R u100 Z186 100)⟩,⟨Z1199,Z5497,Z1199,Z1199⟩,⟨(R u44 Z2149 44),(R Z6363 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3211,(R (R Z7021 u104 104) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),Z4801,(R Z7741 u104 104),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),Z5838,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2360,Z6572,Z2360,Z2360⟩,⟨Z3355,(R Z7130 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z727 15),(R Z4964 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6050,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6714 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3647,(R (R Z7245 u82 82) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4022,(R Z7493 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5296,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),(R Z6203 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6909 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4539 u112 112),(R (R Z7615 u104 104) u116 116),Z247⟩,⟨(R Z1283 u90 90),Z5629,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2191 44),(R (R Z6400 u88 88) u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3242 63),(R Z7047 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4854,(R Z7768 u122 122),(R u15 Z518 15)⟩,⟨Z1412,Z5860,Z1412,Z1412⟩,⟨Z2478,Z6606,Z2478,Z2478⟩,⟨Z3489,(R Z7170 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R Z5006 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6091 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z6752 u82 82),Z2753,Z2753⟩,⟨Z3726,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4106 u76 76) u112 112),(R (R Z7519 u88 88) u116 116),(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),Z5432,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R (R Z6230 u82 82) u122 122),Z2083,Z2083⟩,⟨Z3093,(R (R Z6956 u88 88) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z331 79),(R Z4694 u112 112),(R Z7651 u122 122),(R u79 Z331 79)⟩,⟨(R u26 Z1301 26),Z5729,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2255 44),(R Z6466 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3261 127),(R Z7086 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4888,(R (R Z7830 u104 104) u116 116),(R u15 Z632 15)⟩,⟨Z1465,(R Z5962 u82 82),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3540,(R (R Z7195 u82 82) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5043 u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1789 u36 36),Z6118,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),(R (R Z6799 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3767,(R Z7312 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,(R Z7544 u88 88),(R u65 Z129 65)⟩,⟨Z1155,(R Z5460 u112 112),Z1155,Z1155⟩,⟨Z2130,(R Z6283 u116 116),Z2130,Z2130⟩,⟨(R u127 Z3163 127),(R Z6989 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z375,(R (R Z4747 u76 76) u112 112),(R Z7684 u122 122),Z375⟩,⟨Z1364,(R Z5749 u112 112),Z1364,Z1364⟩,⟨Z2329,Z6539,Z2329,Z2329⟩,⟨(R u127 Z3294 127),(R Z7111 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4926 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u26 Z1513 26),Z6016,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z6691 u116 116),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3596,(R Z7219 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z950,Z5211,Z950,Z950⟩,⟨Z1912,Z6146,Z1912,Z1912⟩,⟨Z2878,(R Z6832 u104 104),Z2878,Z2878⟩,⟨Z3831,(R Z7352 u122 122),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7416 u104 104),(R u1 Z18 1)⟩,⟨Z980,Z5263,Z980,Z980⟩,⟨(R u38 Z1938 38),(R Z6182 u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2958 113),Z6892,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4462,(R Z7590 u104 104),(R u1 Z201 1)⟩,⟨(R Z1204 u22 22),Z5501,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2154,(R Z6372 u88 88),Z2154,Z2154⟩,⟨Z3223,(R Z7034 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z441 65),(R Z4809 u112 112),(R Z7747 u122 122),(R u65 Z441 65)⟩,⟨Z1400,(R Z5843 u112 112),Z1400,Z1400⟩,⟨(R u78 Z2384 78),Z6580,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3397,(R Z7136 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4987 u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1627,Z6063,Z1627,Z1627⟩,⟨Z2700,(R Z6730 u122 122),Z2700,Z2700⟩,⟨Z3682,(R (R Z7250 u82 82) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4036 u112 112),(R (R Z7500 u88 88) u122 122),(R u1 Z38 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5301,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2029,(R Z6210 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R Z6915 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4550,(R Z7630 u116 116),(R u86 Z276 86)⟩,⟨(R u26 Z1289 26),Z5650,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2236 u108 108),Z6415,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4858,(R (R Z7800 u104 104) u116 116),(R u79 Z550 79)⟩,⟨Z1427,(R Z5864 u112 112),Z1427,Z1427⟩,⟨(R u49 Z2516 49),(R Z6620 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3496,(R Z7175 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),(R Z5010 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6098 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2783 86),(R (R Z6757 u82 82) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3735,(R (R Z7282 u82 82) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4194,(R (R Z7524 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5442,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2107,(R Z6240 u88 88),Z2107,Z2107⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6964 u104 104),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4718 u112 112),Z7663,(R u79 Z341 79)⟩,⟨(R u26 Z1305 26),Z5735,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6484 u116 116),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3265 63),(R Z7093 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4894 u112 112),(R Z7840 u116 116),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1471,Z5978,Z1471,Z1471⟩,⟨Z2541,(R (R Z6652 u104 104) u122 122),Z2541,Z2541⟩,⟨Z3551,(R (R Z7204 u82 82) u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5047 u76 76) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),Z6128,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2846 127),(R (R Z6805 u88 88) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3774,(R (R Z7319 u88 88) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z152,Z4338,(R (R (R Z7549 u88 88) u104 104) u116 116),Z152⟩,⟨Z1174,Z5481,Z1174,Z1174⟩,⟨Z2135,(R Z6292 u122 122),Z2135,Z2135⟩,⟨Z3183,(R Z6998 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z379,Z4769,(R Z7690 u104 104),Z379⟩,⟨Z1371,Z5818,Z1371,Z1371⟩,⟨Z2343,Z6548,Z2343,Z2343⟩,⟨(R Z3316 u112 112),Z7116,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4934 u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6022,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u49 Z2597 49),(R Z6698 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R Z7225 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z961,(R Z5218 u112 112),Z961,Z961⟩,⟨(R Z1920 u102 102),Z6155,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2884,(R Z6841 u104 104),Z2884,Z2884⟩,⟨Z3843,(R Z7361 u122 122),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3974 u76 76),Z7445,(R u65 Z22 65)⟩,⟨Z984,Z5267,Z984,Z984⟩,⟨(R u38 Z1942 38),(R Z6190 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2981 26),(R Z6898 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4498 u112 112),(R Z7596 u122 122),(R u65 Z226 65)⟩,⟨(R u26 Z1238 26),(R Z5505 u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2171,(R Z6386 u88 88),Z2171,Z2171⟩,⟨Z3227,(R (R Z7039 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z455,Z4827,(R (R Z7753 u104 104) u122 122),Z455⟩,⟨Z1404,(R Z5849 u112 112),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6591 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,(R Z7151 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z739 15),(R Z4991 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1631,Z6071,Z1631,Z1631⟩,⟨(R u113 Z2727 113),Z6735,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3691,(R (R Z7256 u82 82) u122 122),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4054 u76 76),(R Z7504 u88 88),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),Z5305,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2038,(R Z6219 u82 82),Z2038,Z2038⟩,⟨(R u127 Z3062 127),(R Z6929 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4638,Z7641,(R u86 (R u78 Z290 78) 86)⟩,⟨(R u26 Z1293 26),Z5661,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z7061 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4880,Z7813,(R u79 Z557 79)⟩,⟨(R Z1442 u90 90),Z5868,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6626 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,(R Z7180 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z763 15),(R Z5033 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1712,(R Z6103 u82 82),Z1712,Z1712⟩,⟨(R u86 Z2797 86),(R Z6765 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3758,(R (R Z7290 u82 82) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z113,Z4210,(R (R Z7530 u88 88) u122 122),Z113⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5450 u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2113,Z6252,Z2113,Z2113⟩,⟨(R u63 Z3127 63),(R Z6970 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,(R Z4736 u76 76),(R Z7667 u104 104),Z349⟩,⟨(R u26 Z1310 26),Z5741,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2295,Z6503,Z2295,Z2295⟩,⟨(R u63 Z3269 63),Z7097,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4898 u112 112),(R Z7851 u122 122),(R u79 Z658 79)⟩,⟨Z1495,Z5996,Z1495,Z1495⟩,⟨(R u49 Z2545 49),(R Z6663 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3572,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5051 u76 76) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6135,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),Z6812,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3797,(R Z7325 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4353 u112 112),(R (R Z7556 u88 88) u122 122),(R Z166 u36 36)⟩,⟨(R Z1180 u88 88),Z5487,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2139 44),(R Z6324 u104 104),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3195,(R Z7009 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z401 u104 104),Z4777,(R Z7712 u104 104),(R Z401 u104 104)⟩,⟨Z1382,Z5825,Z1382,Z1382⟩,⟨Z2348,(R Z6559 u116 116),Z2348,Z2348⟩,⟨Z3320,Z7120,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z717 78),(R Z4954 u76 76),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u86 Z1541 86),Z6030,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),(R Z6704 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,(R (R Z7231 u82 82) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z967,Z5236,Z967,Z967⟩,⟨(R u38 Z1926 38),(R Z6160 u116 116),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6866 u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3858,(R (R Z7380 u104 104) u116 116),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7395 u116 116),(R u1 Z4 1)⟩,⟨Z973,Z5247,Z973,Z973⟩,⟨(R u38 Z1931 38),(R Z6168 u122 122),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2920 49),(R Z6883 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z179,Z4362,(R (R Z7566 u88 88) u122 122),Z179⟩,⟨Z1190,Z5493,Z1190,Z1190⟩,⟨Z2146,(R Z6358 u88 88),Z2146,Z2146⟩,⟨Z3200,(R Z7018 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z406,Z4782,(R Z7729 u122 122),Z406⟩,⟨Z1393,(R Z5834 u112 112),Z1393,Z1393⟩,⟨Z2354,(R Z6567 u122 122),Z2354,Z2354⟩,⟨Z3345,Z7126,Z3345,Z3345⟩⟩,⟨⟨(R u78 Z722 78),(R Z4961 u76 76),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z6711 u122 122),Z2665,Z2665⟩,⟨Z3641,(R Z7238 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,(R Z7489 u88 88),(R u65 Z29 65)⟩,⟨Z989,Z5292,Z989,Z989⟩,⟨Z2001,(R Z6198 u82 82),Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R Z6904 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4530,(R Z7611 u122 122),(R u65 Z238 65)⟩,⟨Z1277,Z5605,Z1277,Z1277⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6396 u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3237 63),(R Z7044 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4851,(R Z7765 u122 122),(R u78 Z503 78)⟩,⟨(R u26 Z1409 26),(R Z5857 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6600 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R Z7162 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),(R Z5001 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z6080,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),(R Z6748 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,(R (R Z7271 u82 82) u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4080 u76 76),(R Z7510 u88 88),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),Z5310,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2046 38),(R Z6226 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u44 Z3085 44),(R Z6951 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4678 u112 112),Z7648,(R u15 Z309 15)⟩,⟨(R u26 Z1298 26),(R Z5704 u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2249 44),Z6452,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3258 127),(R Z7083 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z586,(R Z4885 u112 112),(R (R Z7827 u104 104) u116 116),Z586⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6639 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R Z7190 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z768 15),(R Z5040 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6778 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,(R Z7308 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4239 u112 112),(R (R Z7539 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1142,Z5457,Z1142,Z1142⟩,⟨Z2122,(R Z6268 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3153 127),(R Z6979 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z366,(R Z4744 u76 76),Z7676,Z366⟩,⟨Z1357,Z5746,Z1357,Z1357⟩,⟨Z2318,(R Z6532 u122 122),Z2318,Z2318⟩,⟨(R u63 Z3274 63),Z7107,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u78 Z705 78),Z4903,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u26 Z1501 26),Z6008,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2550 49),(R Z6671 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,(R Z7215 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z941,(R Z5056 u76 76),Z941,Z941⟩,⟨Z1871,(R Z6142 u104 104),Z1871,Z1871⟩,⟨Z2871,(R Z6822 u104 104),Z2871,Z2871⟩,⟨Z3826,(R Z7342 u122 122),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R (R Z7404 u88 88) u104 104),(R u1 Z8 1)⟩,⟨Z977,Z5260,Z977,Z977⟩,⟨(R u38 Z1935 38),(R Z6176 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2952 113),Z6889,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4438,(R Z7581 u104 104),(R Z188 u76 76)⟩,⟨Z1200,Z5498,Z1200,Z1200⟩,⟨(R u44 Z2150 44),(R Z6364 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3212,(R Z7031 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z434 65),Z4802,Z7744,(R u65 Z434 65)⟩,⟨(R u26 Z1397 26),(R Z5839 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u38 Z2362 38),(R Z6576 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),(R Z4965 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6051,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),Z6718,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3649,(R Z7246 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4026,(R (R Z7494 u88 88) u104 104),Z35⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5297,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2025 u104 104),(R Z6204 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4540 u112 112),(R (R Z7617 u104 104) u122 122),(R u38 Z251 38)⟩,⟨(R Z1285 u90 90),(R Z5634 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2197 44),Z6402,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3244 63),(R Z7049 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4855 u112 112),(R (R Z7781 u104 104) u122 122),(R u15 Z519 15)⟩,⟨Z1413,Z5861,Z1413,Z1413⟩,⟨(R u49 Z2509 49),Z6608,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3491,(R (R Z7171 u116 116) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z749 79),(R Z5007 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6092 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,(R Z6753 u82 82),Z2755,Z2755⟩,⟨Z3729,(R (R Z7276 u82 82) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4110 u76 76),(R Z7520 u88 88),(R u65 Z70 65)⟩,⟨(R u86 Z1111 86),(R Z5439 u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2096,(R (R Z6231 u82 82) u122 122),Z2096,Z2096⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6957 u88 88),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4698,(R Z7653 u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1302 26),Z5730,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2258 44),Z6470,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3262 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4890 u112 112),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u15 Z634 15)⟩,⟨Z1467,(R Z5964 u82 82),Z1467,Z1467⟩,⟨(R u113 Z2537 113),(R Z6647 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,(R Z7200 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1796 100),Z6120,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2837 127),(R Z6802 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3769,(R (R Z7313 u88 88) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4318,(R (R Z7545 u88 88) u122 122),(R u65 Z130 65)⟩,⟨Z1167,Z5461,Z1167,Z1167⟩,⟨Z2131,(R Z6284 u116 116),Z2131,Z2131⟩,⟨(R u127 Z3164 127),Z6993,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z376,(R Z4748 u76 76),(R Z7685 u116 116),Z376⟩,⟨Z1366,Z5750,Z1366,Z1366⟩,⟨Z2330,Z6540,Z2330,Z2330⟩,⟨(R u127 Z3295 127),Z7112,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4930 u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u86 Z1528 86),(R Z6018 u116 116),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2594,(R Z6692 u116 116),Z2594,Z2594⟩,⟨Z3613,(R (R Z7220 u82 82) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z951,Z5215,Z951,Z951⟩,⟨Z1917,Z6147,Z1917,Z1917⟩,⟨Z2880,(R Z6836 u116 116),Z2880,Z2880⟩,⟨Z3832,(R Z7355 u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R Z7433 u122 122),(R u65 Z19 65)⟩,⟨Z981,(R Z5264 u112 112),Z981,Z981⟩,⟨(R u38 Z1939 38),(R Z6184 u82 82),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2961 u122 122),Z6893,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4466,Z7593,(R u1 Z213 1)⟩,⟨(R Z1205 u22 22),Z5502,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2156,(R (R Z6373 u88 88) u104 104),Z2156,Z2156⟩,⟨(R Z3224 u122 122),(R (R Z7035 u116 116) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4810,(R Z7750 u104 104),(R u65 Z446 65)⟩,⟨Z1401,Z5846,Z1401,Z1401⟩,⟨(R u78 Z2393 78),Z6587,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3399,(R Z7144 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),(R Z4988 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1628,Z6064,Z1628,Z1628⟩,⟨(R u49 Z2706 49),(R Z6731 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,(R Z7253 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4038,(R Z7501 u88 88),(R u1 Z39 1)⟩,⟨Z1023,Z5302,Z1023,Z1023⟩,⟨(R u38 Z2032 38),(R Z6211 u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3056 127),(R (R Z6916 u82 82) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4630,(R (R Z7631 u116 116) u122 122),(R u86 (R u78 Z281 78) 86)⟩,⟨(R u26 Z1290 26),Z5658,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2237 u108 108),Z6416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7054 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4876,(R Z7801 u104 104),(R u79 Z551 79)⟩,⟨Z1429,(R Z5865 u112 112),Z1429,Z1429⟩,⟨(R u49 Z2524 49),Z6622,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7176 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),(R Z5011 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6099 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2788 86),(R (R Z6761 u82 82) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3738,(R (R Z7287 u82 82) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R Z7527 u88 88),(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5443,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2108,Z6242,Z2108,Z2108⟩,⟨(R (R Z3122 u108 108) u116 116),Z6967,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4722,(R Z7664 u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1306 26),Z5736,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6490 u122 122),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3266 63),(R (R Z7094 u88 88) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4895,(R Z7842 u122 122),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1478,Z5982,Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6659,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R (R Z7205 u82 82) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1800 100),Z6130,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),Z6807,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,Z7320,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z158,Z4342,(R (R Z7550 u88 88) u104 104),Z158⟩,⟨(R Z1176 u88 88),(R Z5484 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨Z3185,Z6999,Z3185,Z3185⟩⟩,⟨⟨Z380,Z4772,(R Z7696 u122 122),Z380⟩,⟨Z1375,(R Z5819 u112 112),Z1375,Z1375⟩,⟨Z2344,Z6555,Z2344,Z2344⟩,⟨Z3317,(R Z7117 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z714 78),(R Z4935 u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u86 Z1535 86),(R Z6026 u122 122),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),(R Z6699 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,(R (R Z7226 u82 82) u122 122),Z3617,Z3617⟩⟩,⟨⟨Z964,Z5219,Z964,Z964⟩,⟨(R Z1922 u102 102),Z6156,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2885,(R Z6847 u122 122),Z2885,Z2885⟩,⟨Z3847,(R Z7374 u116 116),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),(R Z7446 u104 104),(R u65 Z24 65)⟩,⟨Z985,(R Z5288 u112 112),Z985,Z985⟩,⟨(R u38 Z1943 38),(R Z6192 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2983 26),Z6899,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4502,(R Z7598 u104 104),(R u65 Z227 65)⟩,⟨(R u26 Z1241 26),Z5506,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2180,(R Z6387 u88 88),Z2180,Z2180⟩,⟨(R Z3228 u122 122),(R Z7040 u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z459,Z4835,Z7755,Z459⟩,⟨(R u26 Z1405 26),Z5850,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6592 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7154 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z4995 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1644,Z6072,Z1644,Z1644⟩,⟨(R u113 Z2731 113),Z6736,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,(R Z7263 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4062 u76 76),(R (R Z7505 u88 88) u104 104),(R u1 Z43 1)⟩,⟨(R u86 Z1051 86),Z5306,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2039,(R Z6220 u82 82),Z2039,Z2039⟩,⟨(R u127 Z3063 127),Z6936,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4646,(R Z7642 u122 122),Z300⟩,⟨(R u26 Z1294 26),Z5684,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2243 44),(R Z6438 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3254 127),Z7066,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4881,(R Z7815 u116 116),(R Z562 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5869 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2528 113),(R Z6627 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3506,(R (R Z7181 u82 82) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z764 15),(R Z5034 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1736 u36 36),(R Z6104 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2800 u102 102),Z6766,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3759,(R (R (R Z7291 u82 82) u116 116) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4211,(R (R Z7532 u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5451,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2115,Z6255,Z2115,Z2115⟩,⟨(R u63 Z3128 63),Z6972,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,(R Z4738 u76 76),(R Z7669 u104 104),Z353⟩,⟨(R u26 Z1311 26),Z5742,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2300,(R Z6507 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R Z7100 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4899 u112 112),(R (R Z7852 u116 116) u122 122),(R u79 Z659 79)⟩,⟨Z1496,Z6000,Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R Z6664 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3574,(R (R Z7211 u82 82) u88 88),Z3574,Z3574⟩⟩,⟨⟨Z917,(R (R Z5052 u76 76) u112 112),Z917,Z917⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6136,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2855,(R Z6815 u116 116),Z2855,Z2855⟩,⟨Z3799,(R Z7329 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4354 u112 112),(R Z7562 u88 88),(R Z167 u36 36)⟩,⟨Z1181,Z5488,Z1181,Z1181⟩,⟨(R u44 Z2140 44),(R Z6346 u122 122),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3196,Z7012,Z3196,Z3196⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4778,(R (R Z7715 u104 104) u116 116),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,Z5826,Z1388,Z1388⟩,⟨Z2349,(R Z6560 u116 116),Z2349,Z2349⟩,⟨Z3324,(R Z7121 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z718 78),(R Z4955 u76 76),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u78 Z1542 78),Z6031,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u113 Z2634 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,(R Z7234 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z969,(R Z5243 u112 112),Z969,Z969⟩,⟨(R u38 Z1927 38),Z6163,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6868 u104 104) u122 122),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3860,(R Z7381 u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R (R Z7396 u116 116) u122 122),(R u1 Z5 1)⟩,⟨Z974,(R Z5254 u112 112),Z974,Z974⟩,⟨(R u38 Z1932 38),(R Z6170 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2921 49),(R Z6884 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z180 100),Z4366,Z7567,(R u100 Z180 100)⟩,⟨Z1191,(R Z5495 u112 112),Z1191,Z1191⟩,⟨(R u44 Z2147 44),(R Z6359 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3201,(R (R Z7019 u104 104) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z414 1),Z4783,(R Z7730 u116 116),(R u1 Z414 1)⟩,⟨Z1394,Z5835,Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R Z6568 u122 122),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3351,(R Z7127 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z723 78),(R (R Z4962 u76 76) u112 112),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6040,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6712 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3642,(R (R Z7241 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4006,(R Z7490 u88 88),(R u65 Z31 65)⟩,⟨Z990,(R Z5294 u112 112),Z990,Z990⟩,⟨Z2002,(R Z6200 u82 82),Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R Z6905 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4534,(R Z7612 u104 104),(R u65 Z239 65)⟩,⟨Z1280,Z5606,Z1280,Z1280⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6398 u88 88) u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3238 63),(R Z7045 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4852,(R Z7766 u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),(R Z5858 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6602 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R Z7167 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R Z5004 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1656 u88 88),Z6087,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2743 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,(R (R Z7272 u82 82) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4098 u76 76),(R (R Z7511 u88 88) u122 122),(R u65 Z65 65)⟩,⟨(R u86 Z1059 86),Z5311,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2050,(R Z6227 u82 82),Z2050,Z2050⟩,⟨(R u44 Z3087 44),(R (R Z6952 u88 88) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4682,(R Z7649 u116 116),(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),Z5707,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2252 44),Z6458,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3259 127),(R Z7084 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,Z4886,(R Z7828 u104 104),Z618⟩,⟨Z1452,Z5959,Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6640 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,(R Z7191 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5041 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1786 u36 36),(R Z6114 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),(R Z6793 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,(R Z7309 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4242,(R Z7542 u88 88),(R u65 Z127 65)⟩,⟨Z1153,Z5458,Z1153,Z1153⟩,⟨Z2125,Z6272,Z2125,Z2125⟩,⟨(R u127 Z3154 127),Z6980,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z369,(R Z4745 u76 76),(R Z7677 u122 122),Z369⟩,⟨Z1362,(R Z5747 u112 112),Z1362,Z1362⟩,⟨Z2319,Z6535,Z2319,Z2319⟩,⟨(R u127 Z3291 127),Z7108,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4922 u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1504,Z6014,Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R Z6672 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R Z7216 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z948,Z5209,Z948,Z948⟩,⟨(R u38 Z1873 38),(R Z6143 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,(R Z6826 u116 116),Z2872,Z2872⟩,⟨Z3829,(R Z7346 u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,Z7411,(R u1 Z9 1)⟩,⟨Z978,Z5261,Z978,Z978⟩,⟨(R u38 Z1936 38),(R (R Z6178 u82 82) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2953 113),Z6890,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R Z4454 u112 112),Z7584,Z194⟩,⟨Z1201,(R Z5499 u112 112),Z1201,Z1201⟩,⟨(R u44 Z2151 44),(R Z6368 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3217,Z7032,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z437 65),Z4806,(R Z7745 u116 116),(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),Z5840,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2365 38),Z6578,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3359,(R Z7134 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z730 15),(R Z4980 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6059,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),Z6719,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3651,(R (R Z7247 u82 82) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R Z7497 u88 88),(R u1 Z36 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5299 u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2027 u104 104),(R (R Z6207 u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3049 127),(R Z6913 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u38 Z260 38),Z4542,(R Z7627 u116 116),(R u38 Z260 38)⟩,⟨(R Z1286 u90 90),(R Z5643 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2215,Z6410,Z2215,Z2215⟩,⟨(R u63 Z3247 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4856,(R Z7796 u122 122),(R u15 Z524 15)⟩,⟨Z1414,Z5862,Z1414,Z1414⟩,⟨(R u49 Z2514 49),Z6616,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7172 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5008 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6095,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),(R Z6754 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3730,(R (R (R Z7277 u82 82) u104 104) u122 122),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4114 u76 76),(R (R Z7521 u88 88) u122 122),(R Z87 u82 82)⟩,⟨(R u86 Z1112 86),Z5440,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2104,(R (R Z6232 u82 82) u122 122),Z2104,Z2104⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6958 u88 88) u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4710 u112 112),Z7658,(R u79 Z335 79)⟩,⟨(R u26 Z1303 26),Z5732,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 Z2261 44),(R Z6482 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3263 127),(R Z7091 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4891,(R (R Z7832 u104 104) u122 122),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1469,Z5968,Z1469,Z1469⟩,⟨(R u113 Z2538 113),(R Z6648 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3546,(R (R Z7202 u82 82) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5045 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1797 100),Z6122,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2840 127),(R (R Z6803 u88 88) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3771,(R (R Z7317 u88 88) u116 116),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,Z4322,(R (R Z7546 u88 88) u104 104),Z141⟩,⟨Z1168,Z5462,Z1168,Z1168⟩,⟨Z2133,Z6288,Z2133,Z2133⟩,⟨(R u127 Z3166 127),(R Z6994 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z377,(R Z4749 u76 76),(R Z7687 u122 122),Z377⟩,⟨Z1369,Z5751,Z1369,Z1369⟩,⟨Z2339,(R Z6544 u104 104),Z2339,Z2339⟩,⟨(R u127 Z3297 127),Z7114,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4931 u76 76),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u78 Z1529 78),(R Z6019 u116 116),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2595 49),Z6695,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3614,(R Z7223 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z952,Z5216,Z952,Z952⟩,⟨(R Z1918 u102 102),Z6148,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2882,Z6837,Z2882,Z2882⟩,⟨Z3841,(R Z7359 u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7437 u104 104),(R u65 Z20 65)⟩,⟨Z982,Z5265,Z982,Z982⟩,⟨(R u38 Z1940 38),(R Z6186 u82 82),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u26 Z2972 26),(R Z6894 u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4470,(R Z7594 u116 116),(R u65 Z221 65)⟩,⟨Z1235,(R Z5503 u112 112),Z1235,Z1235⟩,⟨Z2167,(R (R Z6374 u88 88) u104 104),Z2167,Z2167⟩,⟨(R Z3225 u122 122),(R Z7036 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4811,(R (R Z7751 u104 104) u116 116),(R u65 Z449 65)⟩,⟨Z1402,(R Z5847 u112 112),Z1402,Z1402⟩,⟨(R (R Z2395 u102 102) u112 112),Z6588,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3412,(R Z7149 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),(R Z4989 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,Z6067,Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6732,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R (R Z7254 u82 82) u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R Z7502 u88 88),(R u1 Z40 1)⟩,⟨Z1037,(R Z5303 u112 112),Z1037,Z1037⟩,⟨(R u38 Z2033 38),(R Z6212 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3057 127),(R Z6918 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4634 u112 112),(R Z7632 u122 122),(R u86 Z285 86)⟩,⟨(R u26 Z1291 26),(R Z5659 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2238 u108 108),Z6418,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),Z7057,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4877,(R (R Z7802 u104 104) u122 122),(R u79 Z555 79)⟩,⟨Z1438,Z5866,Z1438,Z1438⟩,⟨(R u113 Z2525 113),Z6623,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R Z7177 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),(R Z5030 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6100 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2792 86),(R Z6762 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3739,(R Z7288 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4206,(R (R Z7528 u88 88) u116 116),(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5447,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2110,Z6244,Z2110,Z2110⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6968 u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4726,Z7665,(R u79 Z344 79)⟩,⟨(R u26 Z1307 26),(R Z5739 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6492 u122 122),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3267 63),Z7095,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4896,(R Z7849 u116 116),(R u79 Z656 79)⟩,⟨Z1480,Z5992,Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6660,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3563,(R (R Z7206 u82 82) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5049 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z6131,Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z6809,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3794,Z7321,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4346,(R (R (R Z7551 u88 88) u104 104) u122 122),(R Z164 u36 36)⟩,⟨(R Z1177 u88 88),Z5485,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),Z6302,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3189,(R Z7000 u122 122),Z3189,Z3189⟩⟩,⟨⟨Z390,Z4773,(R Z7698 u104 104),Z390⟩,⟨Z1376,Z5820,Z1376,Z1376⟩,⟨Z2345,Z6556,Z2345,Z2345⟩,⟨Z3318,Z7118,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z715 78),(R Z4936 u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u78 Z1536 78),(R Z6027 u122 122),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2610 49),(R Z6700 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,(R Z7227 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z965,Z5220,Z965,Z965⟩,⟨Z1923,(R Z6158 u116 116),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6855 u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3849,(R Z7377 u104 104),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R Z7450 u116 116),(R u65 Z25 65)⟩,⟨Z986,Z5289,Z986,Z986⟩,⟨(R u38 Z1944 38),(R Z6194 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u26 Z2984 26),(R Z6900 u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4506,Z7603,(R u65 Z232 65)⟩,⟨Z1261,Z5507,Z1261,Z1261⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6388 u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3229 u122 122),(R Z7041 u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u26 Z475 26),Z4836,Z7757,(R u26 Z475 26)⟩,⟨(R u26 Z1406 26),Z5851,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6596,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,(R (R Z7155 u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R Z4996 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1645,(R Z6075 u104 104),Z1645,Z1645⟩,⟨(R u113 Z2732 113),Z6737,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3699,(R (R Z7265 u82 82) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4064 u76 76),(R Z7506 u88 88),(R u1 Z44 1)⟩,⟨(R u86 Z1052 86),(R Z5307 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2040,(R (R Z6222 u82 82) u116 116),Z2040,Z2040⟩,⟨Z3068,(R Z6946 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z302 15),(R Z4657 u112 112),Z7644,(R u15 Z302 15)⟩,⟨(R u26 Z1295 26),(R Z5689 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2245 44),Z6442,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3255 127),Z7071,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4882,(R (R Z7816 u116 116) u122 122),(R u44 Z580 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5870 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),(R Z6628 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R (R Z7185 u82 82) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z765 15),(R Z5036 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1752 100),Z6106,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2806,Z6767,Z2806,Z2806⟩,⟨Z3760,(R (R Z7292 u82 82) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4230,(R Z7535 u88 88),(R u65 Z116 65)⟩,⟨Z1129,Z5452,Z1129,Z1129⟩,⟨Z2116,Z6256,Z2116,Z2116⟩,⟨(R u63 Z3140 63),Z6974,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z359,(R Z4739 u76 76),(R (R Z7670 u104 104) u116 116),Z359⟩,⟨Z1341,(R Z5743 u112 112),Z1341,Z1341⟩,⟨Z2303,Z6511,Z2303,Z2303⟩,⟨(R u63 Z3271 63),(R Z7104 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4900 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,(R Z6004 u104 104),Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6667,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R Z5053 u76 76) u112 112),Z922,Z922⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6138,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2859,Z6816,Z2859,Z2859⟩,⟨Z3800,(R Z7331 u122 122),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z173,(R Z4355 u112 112),(R (R Z7563 u88 88) u122 122),Z173⟩,⟨Z1187,(R Z5490 u112 112),Z1187,Z1187⟩,⟨Z2142,(R Z6348 u122 122),Z2142,Z2142⟩,⟨Z3197,(R Z7013 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4779,(R Z7716 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1389,(R Z5828 u112 112),Z1389,Z1389⟩,⟨(R u38 Z2350 38),Z6563,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z719 78),(R Z4958 u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6032,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u113 Z2635 113),(R (R Z6707 u116 116) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3633,(R (R Z7235 u82 82) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z970,Z5244,Z970,Z970⟩,⟨(R u38 Z1928 38),Z6164,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6873 u122 122),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3861,(R (R Z7382 u104 104) u122 122),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z7397 u122 122),(R u1 Z6 1)⟩,⟨Z975,Z5255,Z975,Z975⟩,⟨(R u38 Z1933 38),(R Z6172 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R Z6887 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z183 100),Z4422,(R Z7571 u104 104),(R u100 Z183 100)⟩,⟨Z1192,Z5496,Z1192,Z1192⟩,⟨(R u44 Z2148 44),(R Z6360 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3203,(R Z7020 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z415 1),Z4800,(R (R Z7731 u116 116) u122 122),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),Z5836,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u38 Z2359 38),Z6571,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3352,Z7129,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z4963 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6048 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3644,(R Z7244 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4018,(R Z7491 u88 88),(R u65 Z32 65)⟩,⟨Z1004,Z5295,Z1004,Z1004⟩,⟨Z2015,(R Z6202 u82 82),Z2015,Z2015⟩,⟨(R u63 Z3031 63),(R Z6907 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,(R Z4538 u112 112),(R Z7614 u104 104),Z244⟩,⟨(R Z1282 u90 90),Z5607,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R (R Z6399 u88 88) u122 122),Z2189,Z2189⟩,⟨(R u63 Z3241 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,Z4853,(R (R Z7767 u116 116) u122 122),Z512⟩,⟨Z1411,(R Z5859 u112 112),Z1411,Z1411⟩,⟨(R u44 Z2465 44),(R Z6604 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3488,(R Z7169 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R Z5005 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1657 u88 88),Z6088,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6751 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3725,(R (R Z7274 u82 82) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4100 u76 76),(R (R Z7515 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1075,Z5312,Z1075,Z1075⟩,⟨(R Z2055 u36 36),(R Z6228 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u44 Z3091 44),(R Z6955 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z328 79),Z4686,Z7650,(R u79 Z328 79)⟩,⟨(R u26 Z1300 26),(R Z5728 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2254 44),Z6460,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3260 127),(R Z7085 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4887,(R (R Z7829 u104 104) u122 122),(R u15 Z630 15)⟩,⟨Z1464,Z5960,Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,(R Z7192 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5042 u76 76),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R Z1788 u36 36),(R Z6116 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6794 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R Z7310 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4246,(R (R Z7543 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z1154,Z5459,Z1154,Z1154⟩,⟨Z2128,Z6280,Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R Z6981 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z372,(R Z4746 u76 76),Z7683,Z372⟩,⟨Z1363,(R Z5748 u112 112),Z1363,Z1363⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨(R u127 Z3292 127),Z7110,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4925 u76 76),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u26 Z1507 26),Z6015,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2573 113),(R Z6690 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3593,(R Z7217 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z949,Z5210,Z949,Z949⟩,⟨Z1911,(R Z6144 u104 104),Z1911,Z1911⟩,⟨Z2875,(R Z6828 u122 122),Z2875,Z2875⟩,⟨Z3830,(R Z7350 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z7412,(R u1 Z15 1)⟩,⟨Z979,Z5262,Z979,Z979⟩,⟨(R u38 Z1937 38),(R (R Z6180 u82 82) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2956 113),Z6891,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4458,(R Z7587 u122 122),(R u1 Z200 1)⟩,⟨Z1202,Z5500,Z1202,Z1202⟩,⟨(R u44 Z2152 44),(R Z6371 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3218,(R Z7033 u122 122),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z440 65),Z4807,Z7746,(R u65 Z440 65)⟩,⟨Z1399,Z5841,Z1399,Z1399⟩,⟨(R u78 Z2381 78),Z6579,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3395,Z7135,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),(R Z4984 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R Z2673 u36 36),Z6720,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3680,(R Z7249 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4034 u112 112),(R (R Z7498 u88 88) u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5300,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2028 u104 104),(R (R Z6208 u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3050 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4546,(R Z7629 u122 122),(R u78 Z275 78)⟩,⟨Z1287,(R Z5648 u112 112),Z1287,Z1287⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R u127 Z3248 127),(R Z7051 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4857,(R Z7799 u104 104),(R u15 Z531 15)⟩,⟨Z1425,(R Z5863 u112 112),Z1425,Z1425⟩,⟨(R u49 Z2515 49),(R Z6619 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R (R Z7174 u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),(R Z5009 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6755 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3733,(R Z7281 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4116 u76 76),(R Z7523 u88 88),Z88⟩,⟨(R u86 Z1122 86),Z5441,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2105,Z6236,Z2105,Z2105⟩,⟨(R (R Z3120 u108 108) u122 122),Z6961,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4714 u112 112),(R Z7660 u104 104),(R u79 Z340 79)⟩,⟨(R u26 Z1304 26),(R Z5734 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6483 u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3264,(R (R Z7092 u88 88) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4892,(R Z7839 u122 122),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1470,Z5970,Z1470,Z1470⟩,⟨(R u113 Z2540 113),(R (R Z6651 u104 104) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3547,(R (R Z7203 u82 82) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5046 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1798 100),Z6124,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2841 127),(R Z6804 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3773,(R Z7318 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z146,Z4326,(R (R Z7548 u88 88) u104 104),Z146⟩,⟨Z1171,Z5463,Z1171,Z1171⟩,⟨Z2134,(R Z6290 u122 122),Z2134,Z2134⟩,⟨Z3177,Z6997,Z3177,Z3177⟩⟩,⟨⟨Z378,(R Z4750 u76 76),Z7689,Z378⟩,⟨Z1370,Z5752,Z1370,Z1370⟩,⟨Z2342,Z6547,Z2342,Z2342⟩,⟨(R u127 Z3299 127),(R Z7115 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4933 u76 76) u112 112),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1530,(R Z6020 u116 116),Z1530,Z1530⟩,⟨(R u49 Z2596 49),Z6696,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3615,(R (R Z7224 u82 82) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z960,Z5217,Z960,Z960⟩,⟨(R Z1919 u102 102),Z6154,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2883,(R Z6838 u122 122),Z2883,Z2883⟩,⟨Z3842,Z7360,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R Z7443 u122 122),(R u65 Z21 65)⟩,⟨Z983,Z5266,Z983,Z983⟩,⟨(R u38 Z1941 38),(R Z6188 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u26 Z2978 26),Z6895,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4482,Z7595,(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),(R Z5504 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2169,(R (R Z6376 u88 88) u104 104),Z2169,Z2169⟩,⟨(R Z3226 u122 122),(R Z7037 u82 82),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4812,(R Z7752 u104 104),(R u65 Z452 65)⟩,⟨Z1403,(R Z5848 u112 112),Z1403,Z1403⟩,⟨Z2401,(R Z6590 u116 116),Z2401,Z2401⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z737 15),(R Z4990 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1630,Z6068,Z1630,Z1630⟩,⟨(R u49 Z2719 49),(R Z6734 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,(R Z7255 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R Z7503 u88 88),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),Z5304,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2034 38),(R Z6218 u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3061 127),Z6922,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z4636 u112 112),(R Z7636 u104 104),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u26 Z1292 26),Z5660,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2240 u108 108),(R Z6424 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),Z7058,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4879 u112 112),(R Z7812 u116 116),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5867,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R Z7178 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5032 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6102 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2794 86),(R (R Z6763 u82 82) u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3756,(R (R Z7289 u82 82) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4209,(R Z7529 u88 88),(R u1 Z104 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5448,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2112,Z6248,Z2112,Z2112⟩,⟨Z3124,Z6969,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),(R Z4734 u76 76),(R Z7666 u122 122),(R u79 Z346 79)⟩,⟨(R u26 Z1308 26),Z5740,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6495,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3268 63),Z7096,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4897,(R (R Z7850 u116 116) u122 122),(R u79 Z657 79)⟩,⟨Z1494,Z5994,Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R Z6662 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3566,(R (R Z7207 u82 82) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1848 100),Z6134,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2850 127),(R Z6811 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3795,Z7322,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4350,(R Z7555 u88 88),(R Z165 u36 36)⟩,⟨(R Z1179 u88 88),Z5486,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2138 44),Z6314,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3194,(R Z7008 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R Z400 u88 88),Z4776,(R Z7709 u116 116),(R Z400 u88 88)⟩,⟨Z1381,(R Z5824 u112 112),Z1381,Z1381⟩,⟨Z2347,(R Z6558 u116 116),Z2347,Z2347⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z716 78),(R Z4953 u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z6028 u122 122),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u113 Z2632 113),(R Z6703 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,(R Z7228 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z966,Z5221,Z966,Z966⟩,⟨(R u38 Z1925 38),(R Z6159 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6862 u122 122),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3854,(R Z7379 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,Z7451,(R u65 Z26 65)⟩,⟨Z987,Z5290,Z987,Z987⟩,⟨Z1977,(R Z6195 u82 82),Z1977,Z1977⟩,⟨Z2986,(R Z6901 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z233 65),Z4510,(R Z7604 u122 122),(R u65 Z233 65)⟩,⟨Z1273,Z5508,Z1273,Z1273⟩,⟨(R Z2184 u108 108),(R (R Z6392 u88 88) u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7042 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u14 14),Z4838,(R Z7758 u122 122),(R Z481 u14 14)⟩,⟨(R u26 Z1407 26),(R Z5853 u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6598 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R Z7156 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),(R Z4999 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1648,(R Z6076 u104 104),Z1648,Z1648⟩,⟨(R u113 Z2733 113),Z6738,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,(R (R Z7269 u82 82) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4070 u76 76),(R Z7508 u88 88),(R u1 Z45 1)⟩,⟨(R u86 Z1053 86),(R Z5308 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2044 38),(R (R Z6223 u82 82) u116 116),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3071,(R Z6947 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),(R Z4658 u112 112),(R Z7645 u104 104),(R u15 Z305 15)⟩,⟨(R u26 Z1296 26),Z5693,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2246 44),(R Z6446 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3256 127),Z7072,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4883,(R Z7817 u122 122),(R u44 Z581 44)⟩,⟨(R Z1445 u76 76),(R Z5871 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2530 113),(R Z6632 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z7186 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5038 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1753 100),Z6108,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2808 63),Z6768,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3761,(R Z7293 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4237 u112 112),(R Z7537 u88 88),(R u65 Z117 65)⟩,⟨Z1130,Z5453,Z1130,Z1130⟩,⟨Z2119,Z6260,Z2119,Z2119⟩,⟨(R u127 Z3151 127),(R Z6975 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z360,(R Z4740 u76 76),(R Z7671 u104 104),Z360⟩,⟨Z1355,Z5744,Z1355,Z1355⟩,⟨Z2304,Z6519,Z2304,Z2304⟩,⟨(R u63 Z3272 63),Z7105,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4901,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1499,Z6006,Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6668,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3577,(R (R Z7213 u82 82) u88 88),Z3577,Z3577⟩⟩,⟨⟨Z939,(R Z5054 u76 76),Z939,Z939⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6139,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2860,(R Z6817 u122 122),Z2860,Z2860⟩,⟨Z3813,(R Z7340 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4356 u112 112),(R (R Z7564 u88 88) u116 116),(R u100 Z174 100)⟩,⟨Z1188,Z5491,Z1188,Z1188⟩,⟨Z2144,(R Z6350 u88 88),Z2144,Z2144⟩,⟨Z3198,Z7014,Z3198,Z3198⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4780 u112 112),(R (R Z7717 u104 104) u122 122),(R (R Z404 u88 88) u104 104)⟩,⟨Z1390,(R Z5832 u112 112),Z1390,Z1390⟩,⟨Z2351,Z6564,Z2351,Z2351⟩,⟨Z3327,Z7124,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z720 78),(R Z4959 u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6708 u116 116) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,(R Z7236 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z971,Z5245,Z971,Z971⟩,⟨(R u38 Z1929 38),(R Z6166 u122 122),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6881 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3866,(R Z7385 u116 116),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29183 ok29183)

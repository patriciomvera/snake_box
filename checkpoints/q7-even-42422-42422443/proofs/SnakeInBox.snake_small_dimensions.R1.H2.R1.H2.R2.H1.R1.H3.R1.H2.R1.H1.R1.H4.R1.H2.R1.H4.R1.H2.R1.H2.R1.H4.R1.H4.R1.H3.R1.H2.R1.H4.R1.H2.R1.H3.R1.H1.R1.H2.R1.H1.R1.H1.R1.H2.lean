import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 91266445180966) (lf 57349)) (node (lf 6509830169) (lf 131953073193006) (lf 6509830169) (lf 6509830169)) (node (lf 16174932173) (lf 76972794044428) (lf 16174932173) (lf 16174932173)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 9739988966106397196292) (lf 13691543628) (lf 7748542339243313807416) (lf 9739988966106397196292)) (node (lf 1433745) (lf 819750793988456494) (lf 1433745) (lf 1433745)) (node (lf 1549304248956272664) (lf 115461539381284) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105595) (lf 6789068428839538032652) (lf 2105595) (lf 2105595))) (node (node (lf 1224988445433233416) (lf 8265105194513416765456) (lf 134148204068956) (lf 1224988445433233416)) (node (lf 103916399648939) (lf 1008919579651211342) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 1098983324385181746) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 76973062553612) (lf 3473693) (lf 3473693))) (node (node (lf 84626873552489231146975240) (lf 1117005965339246616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 113812943986823) (lf 1004393985495842824) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211023) (lf 122608834904134) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 1098959680724336660) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 3359103) (lf 882798992432857130) (lf 1204359)) (node (lf 160531180961796) (lf 123157785346106) (lf 160531180961796) (lf 160531180961796)) (node (lf 1008919579920498832) (lf 1004400583371014164) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121032761) (lf 6936723444023752441864) (lf 8121032761) (lf 8121032761))) (node (node (lf 5033517067) (lf 123158725419104) (lf 882808888305942588) (lf 5033517067)) (node (lf 12416606357) (lf 1116992771199598646) (lf 12416606357) (lf 12416606357)) (node (lf 53332555816989) (lf 860285396503117862) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 945832893064970252) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422724115) (lf 11677319192) (lf 3422724115) (lf 3422724115)) (node (lf 1423205656064114716) (lf 9298086866831360507980) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892455) (lf 101162049855544) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 747678908178284564) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 13423050780) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 909801897895477256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 122609103372362) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539287) (lf 101161244229668) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 107214597963800) (lf 882803390747803698) (lf 4630683653)) (node (lf 127005338427527) (lf 15034024032) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430134419) (lf 105013293318164) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 7453313342881852227592) (lf 16980598971) (lf 16980598971))) (node (node (lf 42333143932933) (lf 79169132363792) (lf 1098981670956924988) (lf 42333143932933)) (node (lf 31339772796951) (lf 9298077849736501100602) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 105014501376038) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 801717706465624076) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 837769590141796376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96718788228421268288241696) (lf 8265105228598277226574) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621357445551800420) (lf 891820491177246788) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522871) (lf 7231952420594004721684) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 927851484870721564) (lf 103914386137229) (lf 103914386137229)) (node (lf 8634058123378647646346) (lf 1099000913752653832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 111830139851395719213236274) (lf 14966128732) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3318163) (lf 108858899480612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 1008913529384468508) (lf 7748479288848530505784) (lf 2617434119)) (node (lf 837765199679471754) (lf 138552290541646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839052823) (lf 105015306240036) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658419804) (lf 882780300735184904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140973579) (lf 131951059927056) (lf 108858631225414) (lf 1140973579)) (node (lf 35737953558553) (lf 1008923970718318656) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1098983323848310826) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9002857861673805905932) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 136347495432216) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512599404548) (lf 9298276029010826690656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 107759388057668) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567))) (node (node (lf 1564833) (lf 8855401011470265925660) (lf 1564833) (lf 1564833)) (node (lf 13758980293) (lf 882810539720867852) (lf 13758980293) (lf 13758980293)) (node (lf 16712114419) (lf 5460866824533992112136) (lf 16712114419) (lf 16712114419)) (node (lf 3228009) (lf 828753598149492774) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548869) (lf 3228021) (lf 1098969576329019430) (lf 548869)) (node (lf 10805813393) (lf 12214337590) (lf 10805813393) (lf 10805813393)) (node (lf 13893181585) (lf 122604942622732) (lf 13893181585) (lf 13893181585)) (node (lf 16577880247) (lf 666607518889443336) (lf 16577880247) (lf 16577880247))) (node (node (lf 1188963496839159814) (lf 15033172003) (lf 9002920936257845018680) (lf 1188963496839159814)) (node (lf 1466419) (lf 927851486078681134) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 6376095780) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105535) (lf 7453151215494289850380) (lf 2105535) (lf 2105535))) (node (node (lf 9731956877) (lf 9298140877041540218896) (lf 9731956877) (lf 9731956877)) (node (lf 102816351084699) (lf 1117010368754810966) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 882810542673657912) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 828743699055018004) (lf 3408159) (lf 3408159))) (node (node (lf 6107144219) (lf 1117010363385823256) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 1004400582565707784) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 1098987173548294214) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 882796790993436708) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 3473791) (lf 93465468436522) (lf 1597579)) (node (lf 1315106069256880132) (lf 1638464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1080987069563076752) (lf 882810540257738772) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 136905708437688) (lf 7453250292487068925960) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13624254603) (lf 1008919577168183374) (lf 891816087560699964) (lf 13624254603)) (node (lf 16443138197) (lf 8855355989767643299894) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057741) (lf 860290894061338662) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034785) (lf 1098955282677268492) (lf 8658034785) (lf 8658034785))) (node (node (lf 10134659219) (lf 1638424) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 9150548943038434689100) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 1099000916973879352) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 6789167512429386874900) (lf 3359023) (lf 3359023))) (node (node (lf 33537050976269) (lf 119857237147676) (lf 33537050976269) (lf 33537050976269)) (node (lf 99739700883462732043010058) (lf 1004418174752014344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 115461539463250) (lf 1974511) (lf 1974511)) (node (lf 3293529) (lf 882808885621522468) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221568645) (lf 112163272884248) (lf 909824987438334002) (lf 13221568645)) (node (lf 12416508041) (lf 113263388508236) (lf 12416508041) (lf 12416508041)) (node (lf 14161584277) (lf 81370840555540) (lf 14161584277) (lf 14161584277)) (node (lf 16846250171) (lf 828737105475076104) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887797112474236461060) (lf 1134986279256260624) (lf 909834883042984004) (lf 9887797112474236461060)) (node (lf 93696104730989123407855654) (lf 9298276008120105762874) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 122606687453222) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907))) (node (node (lf 1243008891927830532) (lf 1008906378532012056) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 581699) (lf 9298140911126400680014) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 909834883244310596) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 828743701471100948) (lf 3391803) (lf 3391803))) (node (node (lf 846764701413228684) (lf 1117002669220626460) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 59928551710789) (lf 105012755988492) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 134153237332060) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 115455969345572) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 9002857885863061717048) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 136353804124246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164759) (lf 122607894986788) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606975676) (lf 909801898499457032) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3154239495) (lf 7527091316375616405520) (lf 1098987168515063878) (lf 3154239495)) (node (lf 1405189058262908952) (lf 1135026961187029056) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892581) (lf 882803389875388466) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 882782500026875916) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 123158724870168) (lf 14429905047) (lf 14429905047)) (node (lf 15369609413) (lf 14966030399) (lf 15369609413) (lf 15369609413)) (node (lf 68726792478797) (lf 1099000917779185732) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260741) (lf 9002893894868871446548) (lf 3260741) (lf 3260741))) (node (node (lf 1564827) (lf 9298140883638609985564) (lf 1564827) (lf 1564827)) (node (lf 112713499443340) (lf 891789698409218060) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114405) (lf 6936606350433440595976) (lf 16712114405) (lf 16712114405)) (node (lf 3178861) (lf 7453331373773036159014) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 7305739408983605051434) (lf 286739)) (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (node (lf 16174915785) (lf 105013292859412) (lf 16174915785) (lf 16174915785)) (node (lf 2039929) (lf 828737101985251336) (lf 2039929) (lf 2039929))) (node (node (lf 13490069641) (lf 16644333688) (lf 101162318266424) (lf 13490069641)) (node (lf 11289920815357025861650) (lf 1117002670428586030) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 14966128676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 9002677717688710758412) (lf 2056383) (lf 2056383))) (node (node (lf 9731940489) (lf 85766202163224) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 1135026966287581274) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 891813887665029176) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 909808493555646484) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 1117015860944044056) (lf 10537361555) (lf 10537361555)) (node (lf 8486466154191170060422) (lf 1004406080123928584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 945866978798223434) (lf 16040943791) (lf 16040943791)) (node (lf 3539279) (lf 97862709297188) (lf 3539279) (lf 3539279)))) (node (node (node (lf 872488965) (lf 10939924496) (lf 6936804531906789441586) (lf 872488965)) (node (lf 10847144912193109418018) (lf 15033172032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 63227757748243) (lf 891794096455729172) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 7453286321284087955464) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 1135026965952036954) (lf 909830486070214716) (lf 13624369291)) (node (lf 16443220117) (lf 9150666024534118629430) (lf 16443220117) (lf 16443220117)) (node (lf 12839492374438441861196) (lf 1004410480183771174) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8657838145) (lf 7305658327697637818380) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013723795) (lf 14630469656) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 9150566957436944203852) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004418178241675324) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 9002776801278559600660) (lf 3522863) (lf 3522863))) (node (node (lf 85835946946058649289785356) (lf 138548935098396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416455883) (lf 105012488110088) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255348851) (lf 115455701016658) (lf 8255348851) (lf 8255348851)) (node (lf 3440987) (lf 103361072824356) (lf 3440987) (lf 3440987)))) (node (node (node (lf 882786900221427845) (lf 131954482479128) (lf 9002956961756329164850) (lf 882786900221427845)) (node (lf 58827831894059) (lf 131955086458956) (lf 58827831894059) (lf 58827831894059)) (node (lf 14094467220) (lf 1098983322371915796) (lf 14094467220) (lf 14094467220)) (node (lf 68727732019293) (lf 7453331357280361742344) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 112710479093893) (lf 102264245534736) (lf 945863681135755332) (lf 112710479093893)) (node (lf 101717107957927) (lf 927853678659469376) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321697) (lf 882810541734133802) (lf 6510321697) (lf 6510321697)) (node (lf 3318163) (lf 828739304229896204) (lf 3318163) (lf 3318163))) (node (node (lf 10537312389) (lf 102258876825624) (lf 10537312389) (lf 10537312389)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 1004418178778546244) (lf 7449960523) (lf 7449960523)) (node (lf 3277117) (lf 7231970434992514236436) (lf 3277117) (lf 3277117))) (node (node (lf 778273) (lf 8043699236229295472668) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 1004393985764278284) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867123) (lf 7248609375) (lf 68727597867123) (lf 68727597867123)) (node (lf 3162467) (lf 7248609316) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 12482797626) (lf 882806688208945208) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 136354072559706) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 107758515421220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754468896956) (lf 74774039199752) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 11745222795) (lf 1116971880478670864) (lf 1098989367538188362) (lf 11745222795)) (node (lf 16711622839) (lf 1135043453861691456) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 909832140035276850) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 9002902897670079692812) (lf 3195157) (lf 3195157))) (node (node (lf 1677910025) (lf 963882476215304216) (lf 1677910025) (lf 1677910025)) (node (lf 1630279) (lf 630578720997998600) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 945864786217418822) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 909808494763917332) (lf 3211591) (lf 3211591))) (node (node (lf 1826967) (lf 100067235512366) (lf 1826967) (lf 1826967)) (node (lf 12322848423038629232654) (lf 1004413776973873164) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549861) (lf 630578721601978376) (lf 16980549861) (lf 16980549861)) (node (lf 3309933) (lf 7305793449980110340134) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 846770195413827626) (lf 1204357)) (node (lf 417827) (lf 12482773050) (lf 417827) (lf 417827)) (node (lf 16175079625) (lf 1004393986301149204) (lf 16175079625) (lf 16175079625)) (node (lf 8121131113) (lf 74772964999176) (lf 8121131113) (lf 8121131113))) (node (node (lf 2885787659) (lf 1116999922186387510) (lf 1098979471933669432) (lf 2885787659)) (node (lf 12550824083) (lf 927841584031465526) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331803290) (lf 134153237332004) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 846753699786424332) (lf 1958111) (lf 1958111))) (node (node (lf 1319057) (lf 981870486713761816) (lf 1319057) (lf 1319057)) (node (lf 68723839311931) (lf 1135043458961997944) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 1004418177973239864) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1098959680723779604) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 95667980976156) (lf 12550627475) (lf 12550627475)) (node (lf 13490512009) (lf 891817738707189768) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 111063493050442) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 882806686598234148) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 1335320) (lf 846774593460338738) (lf 1409392645)) (node (lf 11745419399) (lf 13691846732) (lf 11745419399) (lf 11745419399)) (node (lf 12470512451469747699730) (lf 1004413777510744084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255135803) (lf 9002812823478508863496) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944059559947) (lf 1135043458626453624) (lf 103361341521980) (lf 15944059559947)) (node (lf 134153036513428) (lf 7600977394952135344186) (lf 134153036513428) (lf 134153036513428)) (node (lf 12839492374438441746460) (lf 945860936248999974) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17249018097) (lf 7231889365801174908940) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220629) (lf 16912449560) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 9150666036628746534988) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 105015977803836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326259) (lf 801722103706828820) (lf 3326259) (lf 3326259))) (node (node (lf 86322065875085) (lf 1008892084880932892) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314768011) (lf 74774039224328) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 1098993770618060882) (lf 7986896947) (lf 7986896947)) (node (lf 3244381) (lf 107758314094628) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 1098976173398753330) (lf 2617319431)) (node (lf 102816082649227) (lf 119860592590926) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376168596) (lf 122606686879780) (lf 16376168596) (lf 16376168596)) (node (lf 68727329366109) (lf 846751503984590856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 918820095555379338) (lf 113259361976336) (lf 107759388131396) (lf 918820095555379338)) (node (lf 9076653869361651925142) (lf 1117004865827602496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 909832139498405930) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 7453331359479384997900) (lf 3260681) (lf 3260681))) (node (node (lf 3691192343) (lf 113254932676632) (lf 3691192343) (lf 3691192343)) (node (lf 1459221259950268482) (lf 9298167937122211463254) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7181262891) (lf 107764958167108) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 846758099980615700) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614215221262) (lf 7896134290838605381660) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625468941) (lf 1004400582834143244) (lf 59929625468941) (lf 59929625468941)) (node (lf 1675405039932162148) (lf 134155384815720) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3309923) (lf 9002812839971183280166) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7305658333200028598407) (lf 1638435) (lf 7453376419664914595896) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 138553498501216) (lf 11745452175) (lf 11745452175)) (node (lf 8120885273) (lf 122608834625572) (lf 8120885273) (lf 8120885273)) (node (lf 1007727) (lf 1098953083654602760) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 8265060158517142978576) (lf 115455700992082) (lf 1187857)) (node (lf 32439015923739) (lf 1117004871196672076) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 105015306682418) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 945832894541742092) (lf 3326229) (lf 3326229))) (node (node (lf 1677893641) (lf 1117004865827602456) (lf 1677893641) (lf 1677893641)) (node (lf 12027736546106338197510) (lf 105012487553032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358860) (lf 108858027245638) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342663) (lf 81370840530964) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 112161863598126) (lf 4362346525) (lf 4362346525)) (node (lf 13893197967) (lf 76972190040076) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 6272559592575707807752) (lf 8121147479) (lf 8121147479)) (node (lf 3408241) (lf 891803991859052582) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 91266713616422) (lf 90117)) (node (lf 4362346513) (lf 136351119769646) (lf 4362346513) (lf 4362346513)) (node (lf 13893214353) (lf 122604942589964) (lf 13893214353) (lf 13893214353)) (node (lf 16712130775) (lf 7453151213295266594824) (lf 16712130775) (lf 16712130775))) (node (node (lf 9739988966106397196292) (lf 13825761358) (lf 909828285973217336) (lf 9739988966106397196292)) (node (lf 1974447) (lf 9150404811357684154414) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 115455096930340) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 6936642381429482881036) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971784716) (lf 8855401004873196158992) (lf 134148204101724) (lf 1224996691971784716)) (node (lf 138001394393267) (lf 1117005970708299854) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 1098976173398679602) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1098955282677825548) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 1135020364117164056) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 860280996443275272) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 108864469827654) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 1098959680724369428) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 3383707) (lf 882798992701292586) (lf 1597575)) (node (lf 160535408844834) (lf 131953878499386) (lf 160535408844834) (lf 160535408844834)) (node (lf 1080977173958426768) (lf 860288693830090772) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 140754200477940) (lf 747672311913824264) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9597722763) (lf 136352864600099) (lf 9002893916859104002108) (lf 9597722763)) (node (lf 16443187379) (lf 1008916279908368438) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605901) (lf 1004400584578973734) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067553) (lf 76971988254732) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 12214255640) (lf 5570207763) (lf 5570207763)) (node (lf 1423205656265465884) (lf 8043744298613848326220) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7449944167) (lf 122607895380024) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 747678908983590932) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829174317131) (lf 1004413776705437704) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200723052) (lf 1098989372571549770) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178841) (lf 101162049536036) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630814725) (lf 13086752792) (lf 9002893911361545863218) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 16107765872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 81370236551188) (lf 14698569875) (lf 14698569875)) (node (lf 16846315739) (lf 7748461248061741924360) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887797105876965343236) (lf 918813493921251344) (lf 891820485338775620) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 8265069188806141919290) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 91266445205542) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 9002812825677532119052) (lf 3187075) (lf 3187075))) (node (node (lf 1243008891927830546) (lf 100059853537304) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11806492703664705601568) (lf 9150548944137946316878) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361843598311524) (lf 891820484734795844) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211577) (lf 7305739396888977145876) (lf 3211577) (lf 3211577))) (node (node (lf 6936696433977169445004) (lf 963880281889751068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 12818677852) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 111056849027108) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 1116999920441557020) (lf 846777891189915704) (lf 4764917767)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038389123694614) (lf 97862910623780) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658288700) (lf 882780301003620360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140973575) (lf 136349106503696) (lf 108858899660870) (lf 1140973575)) (node (lf 66524816023607) (lf 1117010363385823296) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1099000916034355242) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 7453367388276404027404) (lf 3293453) (lf 3293453))) (node (node (lf 14429642899) (lf 138546787123224) (lf 14429642899) (lf 14429642899)) (node (lf 13758963909) (lf 122605479125012) (lf 13758963909) (lf 13758963909)) (node (lf 1126030764498567338) (lf 122608700719172) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178821) (lf 882786896999645204) (lf 3178821) (lf 3178821))) (node (node (lf 1826977) (lf 9298122869240100470812) (lf 1826977) (lf 1826977)) (node (lf 13758980237) (lf 882782499154460684) (lf 13758980237) (lf 13758980237)) (node (lf 2007283) (lf 630578717038575624) (lf 2007283) (lf 2007283)) (node (lf 3260777) (lf 9002839861568947552294) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 90119) (lf 3277173) (lf 7231925411090868355114) (lf 90119)) (node (lf 15100813469) (lf 13423263798) (lf 15100813469) (lf 15100813469)) (node (lf 16175079631) (lf 1098983321835044876) (lf 16175079631) (lf 16175079631)) (node (lf 16577781975) (lf 9002677715489687502856) (lf 16577781975) (lf 16577781975))) (node (node (lf 1188963496839159812) (lf 15033720928) (lf 945857082992246840) (lf 1188963496839159812)) (node (lf 32439284424723) (lf 963880283097710638) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961290) (lf 14966030372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056439) (lf 666609716838957068) (lf 2056439) (lf 2056439))) (node (node (lf 1187983) (lf 9298167898639304491024) (lf 1187983) (lf 1187983)) (node (lf 7010609527555859234970) (lf 1135024767264325718) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 882806688410271800) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 846758097832935444) (lf 3473695) (lf 3473695))) (node (node (lf 3959644179) (lf 1008926169741606936) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489772093634) (lf 860288693024784392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 1098987168514957382) (lf 16175194319) (lf 16175194319)) (node (lf 3408207) (lf 882798990016725028) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597587) (lf 3506559) (lf 93465736970282) (lf 1597587)) (node (lf 1368103) (lf 13690830912) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 140754200477880) (lf 765686709618032648) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11476787339) (lf 1117010368419266646) (lf 9002902924058358759484) (lf 11476787339)) (node (lf 12685090965) (lf 9150503894947532996662) (lf 12685090965) (lf 12685090965)) (node (lf 53332555702301) (lf 882796790993641510) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034753) (lf 6789149493632830849036) (lf 8658034753) (lf 8658034753))) (node (node (lf 10403094675) (lf 13690830872) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 9298122895628379537484) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 882810542942093372) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 7231889370199221420052) (lf 3408175) (lf 3408175))) (node (node (lf 51129237020685) (lf 123155772080156) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291179273090748661770) (lf 105012488011784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 115455097012306) (lf 2105585) (lf 2105585)) (node (lf 3342681) (lf 891816085010481188) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 117658683621400) (lf 909824988243640370) (lf 10000375941)) (node (lf 1515657) (lf 117661435084876) (lf 1515657) (lf 1515657)) (node (lf 16443400341) (lf 122605479460884) (lf 16443400341) (lf 16443400341)) (node (lf 16846119099) (lf 9002839845076273135624) (lf 16846119099) (lf 16846119099))) (node (node (lf 112709673787531) (lf 85771570872336) (lf 909834883848290372) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 112163608428608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 1098983323579875366) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 7453313345080875483148) (lf 3252619) (lf 3252619))) (node (node (lf 10537312403) (lf 1080963973643681816) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 9150593980134220103758) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 1004413780731969604) (lf 8255283307) (lf 8255283307)) (node (lf 3506491) (lf 828743702276407316) (lf 3506491) (lf 3506491))) (node (node (lf 846763051944411276) (lf 1135017067730141212) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336231399437) (lf 76972189581324) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 134148203995228) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 6980075556) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 7305793459875714990136) (lf 11208302727)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 105015977410596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975676) (lf 909801898767892488) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5301985295) (lf 9150404794865009737744) (lf 945866979402203210) (lf 5301985295)) (node (lf 1405189058732695576) (lf 1117015860944044096) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1925349) (lf 1004410480989077554) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 9002893890470824935436) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 136352864600088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13758931077) (lf 14966128703) (lf 13758931077) (lf 13758931077)) (node (lf 62129722662989) (lf 909835989198389318) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293509) (lf 7748524305053594992660) (lf 3293509) (lf 3293509))) (node (node (lf 1826971) (lf 9150593952646429409308) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 1004411577950584844) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 7231754255613330292744) (lf 16712114405) (lf 16712114405)) (node (lf 3195245) (lf 846767995585265702) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 828755796904312874) (lf 77978150488493595035746308)) (node (lf 303139) (lf 131953610063926) (lf 303139) (lf 303139)) (node (lf 13758963857) (lf 81370236092436) (lf 13758963857) (lf 13758963857)) (node (lf 8121147497) (lf 846751500763168776) (lf 8121147497) (lf 8121147497))) (node (node (lf 900799099506311300) (lf 16643981379) (lf 1098979471933538360) (lf 900799099506311300)) (node (lf 12550856883) (lf 1135017068938100782) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868874) (lf 12818677796) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023663) (lf 747674506507878412) (lf 2023663) (lf 2023663))) (node (node (lf 10805715085) (lf 109961631989784) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 1080987069293920352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 1004411580903374904) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 81370034765844) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 1135030259721961496) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 882810539452432392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 1004418179181199434) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 97863783039012) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409359877) (lf 1116999919636250640) (lf 7231952437086679138354) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 16107044928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026183699) (lf 1004411578487455764) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 801715506637062152) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 1117015865977405536) (lf 9002920938456868274236) (lf 13624500363)) (node (lf 103366442500244) (lf 918836583665762362) (lf 103366442500244) (lf 103366442500244)) (node (lf 12839366271999406604316) (lf 1004411579695415334) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17249050873) (lf 747674510131773452) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013756563) (lf 15033171992) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 9298140910026889052236) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 122608163717180) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 6789203541226405904404) (lf 3162419) (lf 3162419))) (node (node (lf 85837127537679366701088780) (lf 9150422815860589019164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314784459) (lf 74773770788872) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 122609640210514) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 103361341259812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 136352529055768) (lf 97863514947634) (lf 1105927)) (node (lf 10994736881380318601250) (lf 136353133035596) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16376283284) (lf 1098959680724262932) (lf 16376283284) (lf 16376283284)) (node (lf 68727732019261) (lf 7748479262460251439112) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 702640716170477700) (lf 9664200720) (lf 107759119597636) (lf 702640716170477700)) (node (lf 135802102669463) (lf 981896874993221696) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450695200) (lf 882798991828877354) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 828739304498331660) (lf 3326211) (lf 3326211))) (node (node (lf 1286293) (lf 1116994970222805016) (lf 1286293) (lf 1286293)) (node (lf 1663171) (lf 9298140915524447191126) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 107764958068804) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 7305757411287486660628) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 8265060165114212745244) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 860280996711710732) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936103172250681444) (lf 14966161512) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3195235) (lf 134148204068900) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 1335360) (lf 882806689014251576) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 138553095848026) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 1098953083654471688) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 918844284810657808) (lf 111057923014730) (lf 11745222791)) (node (lf 2039993) (lf 963882483865796684) (lf 2039993) (lf 2039993)) (node (lf 1925351) (lf 945860937054306354) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 909804096717406220) (lf 3227925) (lf 3227925))) (node (node (lf 18143619751945) (lf 981896874993221656) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834057990151) (lf 1004379691844468744) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144652) (lf 945864779774967878) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227975) (lf 909808495569223700) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627507527822) (lf 102266258800686) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 945832893937762316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2072821) (lf 630578721870413832) (lf 2072821) (lf 2072821)) (node (lf 3342701) (lf 882796792604295206) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 7305793452179133595690) (lf 1335429)) (node (lf 1368227) (lf 13423296570) (lf 1368227) (lf 1368227)) (node (lf 15101141137) (lf 1004396185324437524) (lf 15101141137) (lf 15101141137)) (node (lf 66528306077753) (lf 74773770305544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033271307) (lf 102265520652346) (lf 7453367414664683094076) (lf 5033271307)) (node (lf 16308986035) (lf 981884780365217846) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956382669815962) (lf 134148203995172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 882782497342259212) (lf 1827007) (lf 1827007))) (node (node (lf 1204243) (lf 1008892084880637976) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 7896134317226884448332) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 101161244287032) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 6567788569145960087572) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 100066027552796) (lf 12550627467) (lf 12550627467)) (node (lf 13490495625) (lf 891787499385962504) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 111057654505546) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 891813885987192868) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 548888) (lf 846774593728774194) (lf 2483134469)) (node (lf 15503581351) (lf 13826064462) (lf 15503581351) (lf 15503581351)) (node (lf 12470512453668770955282) (lf 945860935041040404) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599027) (lf 6936804508817045258248) (lf 16980599027) (lf 16980599027))) (node (node (lf 42333143932939) (lf 702640708586242064) (lf 1098981670956793916) (lf 42333143932939)) (node (lf 134153036562580) (lf 8043699252721969889338) (lf 134153036562580) (lf 134153036562580)) (node (lf 1826911) (lf 1004418176765280294) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 765688909446594572) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944596496403) (lf 819750793317302296) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564847) (lf 9298239989218691383372) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 122608163848252) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 801722104512135188) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 1116978477548437532) (lf 103914386186381) (lf 103914386186381)) (node (lf 8634058124478226456770) (lf 122604674187272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332435) (lf 1099000918718709842) (lf 8255332435) (lf 8255332435)) (node (lf 3277149) (lf 107759119400996) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 1098976173398786098) (lf 4764803079)) (node (lf 129205167055019) (lf 123159127523406) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 105014769303588) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 9002857859474782650376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 918820095354028164) (lf 117657408552976) (lf 1098986069003403332) (lf 918820095354028164)) (node (lf 9076653869361651826838) (lf 1135019264605519936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1004418177033715754) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 846753701934104588) (lf 3293449) (lf 3293449))) (node (node (lf 5838675991) (lf 119852807749656) (lf 5838675991) (lf 5838675991)) (node (lf 1459208065340948484) (lf 9150593986731289870426) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040943819) (lf 107759119622212) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 846758100785922068) (lf 3473729) (lf 3473729))) (node (node (lf 1319067) (lf 8265069172313467502620) (lf 1319067) (lf 1319067)) (node (lf 12249052438445024641036) (lf 860288693293219852) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1675407238955417700) (lf 134153237332076) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3342691) (lf 7231952430489609371686) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 1638563) (lf 891813887463702584) (lf 1122313)) (node (lf 11745419407) (lf 136355548954736) (lf 11745419407) (lf 11745419407)) (node (lf 8120967193) (lf 111063492804644) (lf 8120967193) (lf 8120967193)) (node (lf 974959) (lf 666609713080860684) (lf 974959) (lf 974959))) (node (node (lf 9346855575561) (lf 9298077826646756917264) (lf 115455969525842) (lf 9346855575561)) (node (lf 67623924949035) (lf 1135019269706186828) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 122607492726834) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 76972794019852) (lf 3424537) (lf 3424537))) (node (node (lf 3825410069) (lf 1135019264605519896) (lf 3825410069) (lf 3825410069)) (node (lf 12027736550504384708614) (lf 74773166325768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 122608834805830) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 81371108966420) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 113261375242286) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 122604942491660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 6567707497755597504520) (lf 8121147447) (lf 8121147447)) (node (lf 3457393) (lf 891803992932794406) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 1098969576328888358) (lf 155653)) (node (lf 6509830161) (lf 138550143057966) (lf 6509830161) (lf 6509830161)) (node (lf 15101190345) (lf 105012756578316) (lf 15101190345) (lf 15101190345)) (node (lf 16712130743) (lf 666607517815701512) (lf 16712130743) (lf 16712130743))) (node (node (lf 1188959098322862084) (lf 14362632278) (lf 909828286778523704) (lf 1188959098322862084)) (node (lf 1974417) (lf 7527109347266800336942) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 122609640030244) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 7231790286609372577804) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784712) (lf 9298122862643030704144) (lf 134148204101736) (lf 1224996691971784712)) (node (lf 103916399583387) (lf 981902379933450326) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 1099000916571226162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1098955282677858316) (lf 3522845) (lf 3522845))) (node (node (lf 1946378259) (lf 981902372551442456) (lf 1946378259) (lf 1946378259)) (node (lf 118210990497927) (lf 860285394489851912) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 108858899685446) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 828753594659684388) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 3408255) (lf 9002893906963499352106) (lf 1204363)) (node (lf 1315106069256880132) (lf 136351925076026) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1080987069697327248) (lf 828743701672427540) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1153058410315284664) (lf 6789167505832317108232) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403029131) (lf 136352865214584) (lf 891816086486958140) (lf 10403029131)) (node (lf 12685041813) (lf 1117002670965456950) (lf 12685041813) (lf 12685041813)) (node (lf 51133398229021) (lf 860288695038050342) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 76972793561100) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422740499) (lf 12482723864) (lf 3422740499) (lf 3422740499)) (node (lf 12685107357) (lf 8265105227498765598796) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 105015709368376) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 747678909252026388) (lf 3244331) (lf 3244331))) (node (node (lf 33537051025429) (lf 113260167282716) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829979639883) (lf 945860934235734024) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723048) (lf 1098989367538212938) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211609) (lf 101162317971492) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9463472261) (lf 13423370264) (lf 891810588928819250) (lf 9463472261)) (node (lf 1515687) (lf 16644636792) (lf 1515687) (lf 1515687)) (node (lf 8929206034056095482002) (lf 122605479362580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 828737104401334280) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887797112474236461066) (lf 1008885487810838544) (lf 891820485607211076) (lf 9887797112474236461066)) (node (lf 65424633258023) (lf 9298140900131284402234) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 122606687420454) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 6936804511016068513804) (lf 3195139) (lf 3195139))) (node (node (lf 1243006692703223812) (lf 927841584031383576) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11806492703664705568800) (lf 8265123242996786741326) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361844068098150) (lf 1004411581708681284) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3277113) (lf 7453313349478921994260) (lf 3277113) (lf 3277113))) (node (node (lf 720662262378037388) (lf 981894680399265820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1679437) (lf 666609717040283660) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 7248535644) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 111057654333476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 846777891995222072) (lf 4765048839)) (node (lf 1053937981793255562) (lf 123159664394326) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804116164807) (lf 122607492284452) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 9002893888271801679880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154255887) (lf 138548129792016) (lf 1098987168514932806) (lf 3154255887)) (node (lf 66524279136281) (lf 1008926169741606976) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 1004403883919212594) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 882782498953134092) (lf 3326221) (lf 3326221))) (node (node (lf 12282159239) (lf 117661166649368) (lf 12282159239) (lf 12282159239)) (node (lf 15369576645) (lf 122606687084582) (lf 15369576645) (lf 15369576645)) (node (lf 68727060930667) (lf 1098986074036666436) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 882786897804951572) (lf 3195205) (lf 3195205))) (node (node (lf 1269911) (lf 8265123215508996046876) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 1004410478438940684) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582645) (lf 6567671468958578475016) (lf 16980582645) (lf 16980582645)) (node (lf 3309929) (lf 7231970444888118886438) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155655) (lf 3309941) (lf 9002812842170206535722) (lf 155655)) (node (lf 15100813457) (lf 112162400469046) (lf 15100813457) (lf 15100813457)) (node (lf 15101190289) (lf 1098955282677751820) (lf 15101190289) (lf 15101190289)) (node (lf 16577781943) (lf 747672307484622856) (lf 16577781943) (lf 16577781943))) (node (node (lf 13490004103) (lf 15033172035) (lf 945857084065988664) (lf 13490004103)) (node (lf 63225878470707) (lf 981894681607225390) (lf 63225878470707) (lf 63225878470707)) (node (lf 104575551798932480008470554) (lf 12818645028) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056431) (lf 666609717644263436) (lf 2056431) (lf 2056431))) (node (node (lf 88520417976457) (lf 10469212184) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029098) (lf 1008926176720978010) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1004410481391730744) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 882786895388770324) (lf 3490079) (lf 3490079))) (node (node (lf 6107127827) (lf 1117012562409111576) (lf 6107127827) (lf 6107127827)) (node (lf 7896134315035445444742) (lf 1004403881100640264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 1099000917913403462) (lf 16175194287) (lf 16175194287)) (node (lf 3457359) (lf 846774590507466788) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 1098971775352242218) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 13825065024) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026216531) (lf 1004410478975811604) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200461496) (lf 6789203534629336137736) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13624270987) (lf 1135024766928781398) (lf 909830484996472892) (lf 13624270987)) (node (lf 16443220153) (lf 9150512902146787754038) (lf 16443220153) (lf 16443220153)) (node (lf 68725987057693) (lf 882810541465698342) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 6936723446222775697420) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013707411) (lf 13825064984) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 8265123241897275113548) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 882808887433527356) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 7305676346494193844244) (lf 3457327) (lf 3457327))) (node (node (lf 51131384569877) (lf 131951865233436) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233316286277107722) (lf 74773166784520) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 122609640112210) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 945859281344233508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 117660831105048) (lf 9002920932959310135346) (lf 13221601413)) (node (lf 12349390984) (lf 119860458373196) (lf 12349390984) (lf 12349390984)) (node (lf 16443285653) (lf 81371108990996) (lf 16443285653) (lf 16443285653)) (node (lf 9298289549712696230074) (lf 7231970428395444469768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 112710479093899) (lf 702640711002193936) (lf 909834884116725828) (lf 112710479093899)) (node (lf 93696104730989123407757334) (lf 123158724870208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 1098969576328912934) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7748461250260765179916) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 1116992771199516696) (lf 10537312403) (lf 10537312403)) (node (lf 680003) (lf 9298167932724164952142) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 945863686705791044) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 828743702544842772) (lf 3522875) (lf 3522875))) (node (node (lf 846764701413179532) (lf 7600977378459460927516) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 59929625469003) (lf 122604942032908) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 134155384815708) (lf 16309182643) (lf 16309182643)) (node (lf 3514795) (lf 7248511012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 7453367412465659838520) (lf 13355786375)) (node (lf 25841409253391) (lf 123159932829786) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 122608163455012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754468946108) (lf 9002920909869565952008) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 9731956871) (lf 918813493921579024) (lf 111057654480970) (lf 9731956871)) (node (lf 1515703) (lf 1135030259721961536) (lf 1515703) (lf 1515703)) (node (lf 1990885) (lf 891817741525762098) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 7453376395475658784780) (lf 3522833) (lf 3522833))) (node (node (lf 13745439023113) (lf 138551887888408) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543813) (lf 134155384815679) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930637) (lf 909835982755938374) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 891794096254402580) (lf 3342661) (lf 3342661))) (node (node (lf 1237135) (lf 9298167905236374257692) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 909832137485139980) (lf 61028197556295) (lf 61028197556295)) (node (lf 2040053) (lf 7453115184498247565320) (lf 2040053) (lf 2040053)) (node (lf 3244397) (lf 846767996390572070) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 9002839863767970807850) (lf 1106053)) (node (lf 319523) (lf 136351656640566) (lf 319523) (lf 319523)) (node (lf 16175079629) (lf 122605478903828) (lf 16175079629) (lf 16175079629)) (node (lf 66528440295481) (lf 882780298319003656) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1138699) (lf 16912769148) (lf 101162318364728) (lf 1138699)) (node (lf 12282388627) (lf 8265069182209072152622) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 7248535588) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023647) (lf 801717702841630732) (lf 2023647) (lf 2023647))) (node (node (lf 1187981) (lf 918820090991050776) (lf 1187981) (lf 1187981)) (node (lf 1548349) (lf 1117015866312949856) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1004413779926663224) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 81370840072212) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 1117024657037197336) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 882780300131205128) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 111057050501194) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 1098976173398310948) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483101701) (lf 107212852920344) (lf 9002839868166017318962) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 16643981376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668972421186) (lf 909832138022010900) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332443) (lf 801715507442368520) (lf 8255332443) (lf 8255332443))) (node (node (lf 7453250302387237781643) (lf 1135030264486920288) (lf 945859282015502396) (lf 7453250302387237781643)) (node (lf 134153036562610) (lf 1116994970222854202) (lf 134153036562610) (lf 134153036562610)) (node (lf 12839492374438441861148) (lf 909832139229970470) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050865) (lf 747674511205515276) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161436819) (lf 16107044888) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 9150593979034708475980) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 103361072848956) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 7231925398996240449556) (lf 3227955) (lf 3227955))) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410282221707) (lf 122604674154504) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 115455969452114) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 1098981670956531748) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006706695) (lf 138551552344088) (lf 1098976173398655026) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 138552156323916) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134154513055892) (lf 1099000914557960212) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926889558125) (lf 846751502910849032) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7526974222789667537028) (lf 13422952464) (lf 107759388033092) (lf 7526974222789667537028)) (node (lf 7010591510958326464662) (lf 1008918473160097856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821409) (lf 1004410480452206634) (lf 17248821409) (lf 17248821409)) (node (lf 3178761) (lf 9002839847275296391180) (lf 3178761) (lf 3178761))) (node (node (lf 1220741) (lf 13422297112) (lf 1220741) (lf 1220741)) (node (lf 1728707) (lf 8855446079352376918102) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 107758515617860) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 7453331363877431509012) (lf 3375425) (lf 3375425))) (node (node (lf 188431) (lf 9150503880653881835548) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 860285394758287372) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936103172250681444) (lf 134153237332072) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3228003) (lf 134148204101668) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355901063) (lf 548928) (lf 882806689282687032) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 131956428636256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8120967255) (lf 108864469516324) (lf 8120967255) (lf 8120967255)) (node (lf 1056863) (lf 74774039298056) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 7896125277042280857616) (lf 1098989367538286666) (lf 13892706439)) (node (lf 1531963) (lf 981896882375311436) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1004418177570586674) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 909804097522712588) (lf 3277077) (lf 3277077))) (node (node (lf 31338296188949) (lf 1008918473160097816) (lf 31338296188949) (lf 31338296188949)) (node (lf 12027736550504854511682) (lf 860268901815189512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408012) (lf 1004418178912763974) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260743) (lf 909808495837659156) (lf 3260743) (lf 3260743))) (node (node (lf 2214830105) (lf 11677466670) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339913230) (lf 1004418175020449804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007269) (lf 9002641686692668473352) (lf 2007269) (lf 2007269)) (node (lf 3285391) (lf 882796793678037030) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 7453367404769078444074) (lf 1597573)) (node (lf 1400995) (lf 112162668904506) (lf 1400995) (lf 1400995)) (node (lf 16174882961) (lf 860285395295158292) (lf 16174882961) (lf 16174882961)) (node (lf 8121131065) (lf 74774038741000) (lf 8121131065) (lf 8121131065))) (node (node (lf 2885804043) (lf 136352529055808) (lf 882808887232200764) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 1008906378532094006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 134155384815652) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445859000902036996286) (lf 891789696731217932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1543675923) (lf 1116978477548142616) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311901) (lf 8043708269816829296716) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 122607895281720) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 7231871355800711905300) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 102265050841116) (lf 14698373275) (lf 14698373275)) (node (lf 110514207752328) (lf 1004411577682149384) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856946281) (lf 122609103339594) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 909828284765110308) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 1597464) (lf 882803389674061874) (lf 4630618117)) (node (lf 12282290311) (lf 14362935382) (lf 12282290311) (lf 12282290311)) (node (lf 14698602707) (lf 945837291984273428) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 7231952413996934955016) (lf 16980599019) (lf 16980599019))) (node (node (lf 42332338626565) (lf 9663873040) (lf 103361341620284) (lf 42332338626565)) (node (lf 1499191) (lf 8855355991966666555450) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 105014501277734) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 6936777489418304241676) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944596496389) (lf 95661806960664) (lf 15944596496389) (lf 15944596496389)) (node (lf 11806208975238779568160) (lf 9298276018015710412876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044900) (lf 1098983325056270396) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 9002812830075578630164) (lf 3424567) (lf 3424567))) (node (node (lf 88521223348365) (lf 1134992876326354972) (lf 88521223348365) (lf 88521223348365)) (node (lf 8043708269824413548682) (lf 1098983321566609416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255332403) (lf 12818645084) (lf 8255332403) (lf 8255332403)) (node (lf 3293533) (lf 107759387836452) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2617368583) (lf 963877533110681628) (lf 7231970454783723536440) (lf 2617368583)) (node (lf 129204361715851) (lf 131955220676686) (lf 129204361715851) (lf 129204361715851)) (node (lf 5839151175) (lf 93464864047140) (lf 5839151175) (lf 5839151175)) (node (lf 68727329235005) (lf 7453367386077380771848) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 918820095555379332) (lf 119856431841296) (lf 1098986069003436100) (lf 918820095555379332)) (node (lf 9076653868811560468630) (lf 1008919572671742016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 122606955757610) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 846753702739410956) (lf 3326217) (lf 3326217))) (node (node (lf 3691175955) (lf 123151745286168) (lf 3691175955) (lf 3691175955)) (node (lf 11953940561512599404548) (lf 9298167939321234718810) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250187) (lf 122608700686404) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 846758101054357524) (lf 3506497) (lf 3506497))) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601153036) (lf 828739303625916428) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1675407239156768868) (lf 134148204101727) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3178857) (lf 7453313359374526644262) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13745036271623) (lf 1638467) (lf 891813888537444408) (lf 13745036271623)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (node (lf 189124053827670) (lf 111057050353700) (lf 189124053827670) (lf 189124053827670)) (node (lf 909407) (lf 6124985642184786214924) (lf 909407) (lf 909407))) (node (node (lf 18143082815497) (lf 7896134284241535614992) (lf 1098993765584830546) (lf 18143082815497)) (node (lf 94905178124558541550665754) (lf 963883583377424462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 122607492759602) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 76973062455308) (lf 3375389) (lf 3375389))) (node (node (lf 3825475609) (lf 963883575726948376) (lf 3825475609) (lf 3825475609)) (node (lf 98531217821735768159698950) (lf 122604673597448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 108864469794886) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 1098959680724238356) (lf 3195211) (lf 3195211))) (node (node (lf 2214797329) (lf 119858445107246) (lf 2214797329) (lf 2214797329)) (node (lf 13893214409) (lf 76972793782284) (lf 13893214409) (lf 13893214409)) (node (lf 7986896951) (lf 6789068426640514777096) (lf 7986896951) (lf 7986896951)) (node (lf 3482023) (lf 9002902911963730853926) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3195253) (lf 91266713714726) (lf 286725)) (node (lf 6510092321) (lf 102266795671606) (lf 6510092321) (lf 6510092321)) (node (lf 16174932169) (lf 76973062479884) (lf 16174932169) (lf 16174932169)) (node (lf 16577880279) (lf 666607518621007880) (lf 16577880279) (lf 16577880279))) (node (node (lf 1188963496369373188) (lf 14631067738) (lf 909828287046959160) (lf 1188963496369373188)) (node (lf 16107552912) (lf 1116988373153087534) (lf 16107552912) (lf 16107552912)) (node (lf 67626206978123) (lf 12818546724) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 7305577262904345001996) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971768328) (lf 8265123208911926280208) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 138001394393259) (lf 1008923977697722454) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 882806686598291512) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 747678904554389524) (lf 3359007) (lf 3359007))) (node (node (lf 3959660571) (lf 1008923970718318616) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 801715506838388744) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 122608834936902) (lf 16175194347) (lf 16175194347)) (node (lf 3391821) (lf 846767993437601828) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 3441023) (lf 909820590197129258) (lf 1335435)) (node (lf 1315106069256880132) (lf 138550948364346) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1080987069697294480) (lf 1004406080929234964) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1153058410315284664) (lf 7231889363602151653384) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11476770955) (lf 1117004870861127756) (lf 891816087292264508) (lf 11476770955)) (node (lf 16443220147) (lf 7600977392753112088630) (lf 16443220147) (lf 16443220147)) (node (lf 68725718605853) (lf 1004403883113906214) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 76973061996556) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 524312) (lf 5570453523) (lf 5570453523)) (node (lf 16980091067) (lf 8855401037858544992332) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 1098983324787834936) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 9002758786880050085908) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 117658213859356) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385855918146) (lf 945830694914506760) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200706664) (lf 1099000918181838922) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277145) (lf 1098979471933243428) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 112161125400600) (lf 9002902918560800620594) (lf 10000343173)) (node (lf 1368201) (lf 16913072252) (lf 1368201) (lf 1368201)) (node (lf 16443400389) (lf 105013293416468) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 828737105206640648) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887797112474035109892) (lf 1116971880478343184) (lf 9002902928456405270596) (lf 9887797112474035109892)) (node (lf 65424633159703) (lf 9298167921729048674362) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 105014501408806) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))) (node (node (lf 1243008891726479364) (lf 981884780365135896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 565315) (lf 8855419053356566134862) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 909834889686761540) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359035) (lf 7748461254658811691028) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228692) (lf 1008916278163537948) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 51132458688581) (lf 1004384090159480844) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 14966161500) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 111057922768932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 846777892263657528) (lf 9597689991)) (node (lf 1053944578863022218) (lf 131955757547606) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118211661586583) (lf 105015708942372) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946164) (lf 909801897694150664) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5301739535) (lf 819734301314039824) (lf 108858899759174) (lf 5301739535)) (node (lf 66524816023577) (lf 1117012562409111616) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 882810542271004722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 882782499758440460) (lf 3375377) (lf 3375377))) (node (node (lf 14429642887) (lf 119860189937688) (lf 14429642887) (lf 14429642887)) (node (lf 13490495621) (lf 107764958093380) (lf 13490495621) (lf 13490495621)) (node (lf 62129722712141) (lf 1098986069003329604) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227973) (lf 882786898073387028) (lf 3227973) (lf 3227973))) (node (node (lf 1269903) (lf 9150566931048665137180) (lf 1269903) (lf 1269903)) (node (lf 13758931085) (lf 891817738975625228) (lf 13758931085) (lf 13758931085)) (node (lf 16980582645) (lf 6789032397843495747592) (lf 16980582645) (lf 16980582645)) (node (lf 3342697) (lf 7305757421183091310630) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3342709) (lf 7231952432688632627242) (lf 155659)) (node (lf 123156108116112) (lf 113261912113206) (lf 123156108116112) (lf 123156108116112)) (node (lf 15101173961) (lf 1099000914021089292) (lf 15101173961) (lf 15101173961)) (node (lf 16577650871) (lf 801715503818375176) (lf 16577650871) (lf 16577650871))) (node (node (lf 13490004101) (lf 16107462768) (lf 101162049830968) (lf 13490004101)) (node (lf 11289920813158002606098) (lf 1008916279371497518) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 6980100132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 666609717912698892) (lf 2056415) (lf 2056415))) (node (node (lf 9731940489) (lf 819740897712504856) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 1117012567778066522) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 891817741928415288) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 891794094777729044) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 1135026961187029016) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 860290892048072712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 945866985240674378) (lf 16040943823) (lf 16040943823)) (node (lf 3490127) (lf 882803388063301668) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1089541) (lf 107212047581200) (lf 1098971775352274986) (lf 1089541)) (node (lf 56628540203047) (lf 14362001472) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618214931) (lf 891817739512496148) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 7231925392399170682888) (lf 2056315) (lf 2056315))) (node (node (lf 11476885643) (lf 1008926176385433690) (lf 909830485801779260) (lf 11476885643)) (node (lf 16443187349) (lf 9150593966940080570422) (lf 16443187349) (lf 16443187349)) (node (lf 68725718491165) (lf 882796792805621798) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 7231871351402665394188) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161191059) (lf 14362001432) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 8855419052257054507084) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 1004410481660166204) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 765693307493105684) (lf 3506479) (lf 3506479))) (node (node (lf 51131384569869) (lf 136349911810076) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233317385788735498) (lf 122604674056200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 115461539561554) (lf 7986913395) (lf 7986913395)) (node (lf 3391835) (lf 103360267517988) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 123158389325848) (lf 945853784457363506) (lf 13221666949)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 16376283332) (lf 122605479493652) (lf 16376283332) (lf 16376283332)) (node (lf 2072701) (lf 7305757404690416893960) (lf 2072701) (lf 2072701))) (node (node (lf 112710479126669) (lf 95667175669776) (lf 9002920942854914785348) (lf 112710479126669)) (node (lf 93696104730988573316399126) (lf 136352864600128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8657838173) (lf 1099000915765919782) (lf 8657838173) (lf 8657838173)) (node (lf 3293443) (lf 828739303424589836) (lf 3293443) (lf 3293443))) (node (node (lf 1220755) (lf 1135007169977434136) (lf 1220755) (lf 1220755)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 9002839851673342902292) (lf 3178813) (lf 3178813))) (node (node (lf 270351) (lf 7896125283639350624284) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 860278797688422412) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 12818677864) (lf 2007157) (lf 2007157)) (node (lf 3539297) (lf 134148203970596) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 12483584058) (lf 7748515317645549535288) (lf 11208351879)) (node (lf 61026049810471) (lf 131956025983066) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951382) (lf 107764957872164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105000128700) (lf 74773770764296) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 13892722831) (lf 1008885487811166224) (lf 111057922916426) (lf 13892722831)) (node (lf 16711622839) (lf 1117024657037197376) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 1004411580500721714) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 891789699013197836) (lf 3178773) (lf 3178773))) (node (node (lf 1677910037) (lf 927853678659469336) (lf 1677910037) (lf 1677910037)) (node (lf 8412634141899923931268) (lf 860264503768612872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110016824881924623630630988) (lf 1004413780866187334) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162439) (lf 9002902902068126203924) (lf 3162439) (lf 3162439))) (node (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 43435743043599) (lf 909804096918732812) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 630578720796672008) (lf 16980549861) (lf 16980549861)) (node (lf 3260781) (lf 846767996659007526) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7231970447087142141994) (lf 1138821)) (node (lf 352291) (lf 138550679928886) (lf 352291) (lf 352291)) (node (lf 15101173905) (lf 860278798225293332) (lf 15101173905) (lf 15101173905)) (node (lf 8658034805) (lf 909801896485879816) (lf 8658034805) (lf 8658034805))) (node (node (lf 1006739467) (lf 107214598045750) (lf 1098979471933636664) (lf 1006739467)) (node (lf 16308953267) (lf 918834384642506806) (lf 16308953267) (lf 16308953267)) (node (lf 1126021967331868826) (lf 14966161444) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 828739301008506892) (lf 2023615) (lf 2023615))) (node (node (lf 1187977) (lf 963856087935844376) (lf 1187977) (lf 1187977)) (node (lf 35738222026781) (lf 1135030264822464608) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 945860937456959544) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 81371108507668) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 1135043453861691416) (lf 14698127515) (lf 14698127515)) (node (lf 110514274869385) (lf 1004410478170505224) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 122609103241290) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 846777889042399268) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630585349) (lf 286744) (lf 846774592655032370) (lf 4630585349)) (node (lf 12282355879) (lf 16912449600) (lf 12282355879) (lf 12282355879)) (node (lf 12470404365078690807826) (lf 909808494965243924) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332411) (lf 801715507710803976) (lf 8255332411) (lf 8255332411))) (node (node (lf 1155085) (lf 1117024662070427760) (lf 103361073086524) (lf 1155085)) (node (lf 134152768077972) (lf 1117002671233892410) (lf 134152768077972) (lf 134152768077972)) (node (lf 105181121531399715726917660) (lf 1004413778718703654) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17249050849) (lf 9002758782482003574796) (lf 17249050849) (lf 17249050849))) (node (node (lf 7748434236364146507923) (lf 16643981336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 9298167931624653324364) (lf 1564859) (lf 1564859)) (node (lf 1108016365720617126) (lf 105015977771068) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309875) (lf 7305712375291212873748) (lf 3309875) (lf 3309875))) (node (node (lf 85837127663781805736280076) (lf 918820090991345692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 105012488142856) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896979) (lf 122609640243282) (lf 7986896979) (lf 7986896979)) (node (lf 3178845) (lf 909834881834975268) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1543577607) (lf 10469269532) (lf 97863783481394) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 117661569302606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134154513055892) (lf 105014500835364) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926889492573) (lf 846751503716155400) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 918813498284261508) (lf 112159850332176) (lf 1098986069003305028) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 1080976068271767616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668512) (lf 1004411579963850794) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211529) (lf 7231970430594467725324) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 112155286831128) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 8255266859) (lf 122608700588100) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 7748479269057321205780) (lf 3408193) (lf 3408193))) (node (node (lf 778255) (lf 9298077833243826683932) (lf 778255) (lf 778255)) (node (lf 59928551661581) (lf 801717705861644300) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675407239156768882) (lf 134148204068959) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3260771) (lf 801732000385220646) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13356032135) (lf 1597504) (lf 9002893914660080746552) (lf 13356032135)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (node (lf 6510272537) (lf 108858027065380) (lf 6510272537) (lf 6510272537)) (node (lf 1007735) (lf 1098953083654569992) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 8043699229632225706000) (lf 1098989367538319434) (lf 13892968591)) (node (lf 33539064487979) (lf 1008918480139583564) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 122607492628530) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 909804097791148044) (lf 3293461) (lf 3293461))) (node (node (lf 31337759285257) (lf 1080976068271767576) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664488512300269574) (lf 666607518017028104) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590604) (lf 108864469696582) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293511) (lf 9002920916466635718676) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 13423198254) (lf 2214830097) (lf 2214830097)) (node (lf 13893198023) (lf 105012756447244) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 666607514057605128) (lf 2023543) (lf 2023543)) (node (lf 3375473) (lf 9002893904764476096550) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 882798991627550762) (lf 1138823)) (node (lf 1466531) (lf 113262180548666) (lf 1466531) (lf 1466531)) (node (lf 1080987069697327304) (lf 801722103908155412) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8658034793) (lf 1098953083654012936) (lf 8658034793) (lf 8658034793))) (node (node (lf 2885902347) (lf 138546787147840) (lf 882808888037507132) (lf 2885902347)) (node (lf 12685090995) (lf 1080963973643763766) (lf 12685090995) (lf 12685090995)) (node (lf 68725987057755) (lf 1004396186532397094) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 909804095509135372) (lf 2105473) (lf 2105473))) (node (node (lf 1812111379) (lf 1134992876326060056) (lf 1812111379) (lf 1812111379)) (node (lf 1423172670715281436) (lf 8265069198701746569292) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16376438980) (lf 105015709335608) (lf 16376438980) (lf 16376438980)) (node (lf 3211559) (lf 7453232284685629177876) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 10469507100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 111057922941002) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424599) (lf 945857082320945188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 100066497314840) (lf 882803390479368242) (lf 2483200005)) (node (lf 15503646887) (lf 14631370842) (lf 15503646887) (lf 15503646887)) (node (lf 16309215443) (lf 1004418175557320724) (lf 16309215443) (lf 16309215443)) (node (lf 16980599003) (lf 7305739390291907379208) (lf 16980599003) (lf 16980599003))) (node (node (lf 42333143965709) (lf 819734300642705424) (lf 1098981670956892220) (lf 42333143965709)) (node (lf 31339772796967) (lf 9150503897146556252218) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 122606687322150) (lf 778331) (lf 778331)) (node (lf 1157563659344281824) (lf 7231925394598193938444) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10182728842672787832836) (lf 1116988373152940056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705601592) (lf 8043744299713359953998) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 1099000917242314812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 6936804515414115024916) (lf 3506487) (lf 3506487))) (node (node (lf 103914654638221) (lf 918844285615964188) (lf 103914654638221) (lf 103914654638221)) (node (lf 8634004080183119200394) (lf 1098953083654496264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 6980100188) (lf 7718199347) (lf 7718199347)) (node (lf 3342685) (lf 1098986069003108388) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4764852231) (lf 981891931620196380) (lf 7453331383668640809016) (lf 4764852231)) (node (lf 129205167022219) (lf 136353267253326) (lf 129205167022219) (lf 129205167022219)) (node (lf 7986667591) (lf 122606955348004) (lf 7986667591) (lf 7986667591)) (node (lf 68726792364093) (lf 882780299929878536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1171471) (lf 123154966773776) (lf 909835983359918150) (lf 1171471)) (node (lf 1515577) (lf 1117005965339246656) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 105014769811498) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 846753703007846412) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 131948912050200) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 9298276025712291807322) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 107764958199876) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881))) (node (node (lf 1319055) (lf 8265105201110486532124) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601103884) (lf 1004403881369075724) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712114419) (lf 134155384815724) (lf 16712114419) (lf 16712114419)) (node (lf 3211625) (lf 828753597075750950) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13745036271621) (lf 1638595) (lf 9002902921859335503928) (lf 13745036271621)) (node (lf 8781505959233624260750) (lf 138555109113976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 189122443132952) (lf 122609103093796) (lf 189122443132952) (lf 189122443132952)) (node (lf 115457138689183988937637950) (lf 6567707499954620760076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035172900632860393480) (lf 8265069165716397735952) (lf 7248609372) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 981897981886939214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 1098976173398417458) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 1098955282677727244) (lf 3391773) (lf 3391773))) (node (node (lf 3825410057) (lf 1008919572671741976) (lf 3825410057) (lf 3825410057)) (node (lf 118211393167559) (lf 860278797419986952) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 108858631249990) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 81371109064724) (lf 3244363) (lf 3244363))) (node (node (lf 4362346521) (lf 123156980039726) (lf 4362346521) (lf 4362346521)) (node (lf 15101190349) (lf 105012756545548) (lf 15101190349) (lf 15101190349)) (node (lf 7986667575) (lf 6936642379230459625480) (lf 7986667575) (lf 7986667575)) (node (lf 3506545) (lf 9002920926362240368678) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p29662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a46f751df9bfe37a40d58e54a3bb1a0c3458666a3b70d1c0208145236e0d7a2bcc4c90c160e0c2384533809615e2187c337061d14be299852f0d390a3e10c828ea3b3153c10b916aa3af149c02d8543010e47563f286db8f821b6a8a6c5a50e53453439451d381ca09ca188c337062147460ca81c8a39f15840598266a39b14342a151cb8b2a164428251c9842e026412b4ef388f211dc58a4ee982fe05e47404ee39dc63ba477283c91df93ba67718ef3078e3ba277bc50d06bd3bce1e68ee39dee3bcc1e98ee2a38f38940bc8f28a38b1a2c340862aa1ab0f3c1e590d4a38700f41b051c1842e028412b43618a260d823b5c7c10ed546fe091803f226246f67c581448def1f0437b51bb868e0f540d5913f237345ec8dbc76d0df31d4c37c51b587a60f546f942418d221a34120827ea367160c19a80e504e11fe635086310ada128c33285a31032206c3fc51b18d4a0d028d7c4bd0d5a134a8d6c511235700d411251a98a22196c2bb51a78a2a153c10b809922ce09543918710a34b0d4426584c90725468e0bc8144a343028412a4733902a1cca8cfca4f0ada29e28cec5190a2a43727dfcfbd0a223efa8cdc13508890b2e19982caa3331b5c3b25181865e46021aec03706b9465e05483bca32b065c0c983bca3271d548c8c8230e5106ce25e84d303661f1437fc81b0dfd463e31e863b0a0903762508a4c81b3036400b80dca31b02a41df518b8aba0efc1dd80270c8614128c4c1d30205461e31f866ca30b02a41e05183897a081c8c084d30eba1f2e3e687caa303081c1a2517f8c72063c17e517d866e19242c3869c89af131426b41cd809e0dba0e5c1cb03b607328b5c4e722d615da8bdc121028d089e2878226a2f314ac032837aa2ef08943efc0850e3f1c4c36bc8170dad1b1e08a80d68c5b1d9436387df0e3d18a631686830c5145d626d91738fda1c528b8c65907b215da8b7c76f0ec50d661a38358a2db13bc2748399071d45ae3f488150fa145a632c85daa2cf084c01d8228a2cb15342b9515d808a45728b1c34706c145862a78572a2bf196c26d515d8222035a8adc35d0aee45663b387ed90221fb2086c1bf021a034a8abc65b0bb51b463b586d122ab1c6411246cd8d9a202c2ed51538c1e05a416c477b8ef620543b151518356031a8a3c77b102a1c428a2c01f002e450e0888092a27f145c0208360a277048c0a351318a3208a2896c60f02d211ba88fc34d0b66048c21d4fc9828e3e2e38b86f58fea1bd2750c77b102a1b7a749c04d06dd1dde31f84968af3029c069457586a61dda26dc57909b615d23c1c54d079a15da3bbc56101660efa38fc4e10a851c76324830c8ce3137c2a04009814e09dc132400781f201fc00380090ce200d41f38033005e037406b80a50152325c78b8fc7089a07042248fd51f6619bc7e68fc9092a1974242898e8ce300dc01a8fbc81bf451c38e4009806a00c4753400781ca01fc07380f901be001c338800907ce1c7a3b8c34f072a0fdc1b784eb077d1c7e01780d7015224a41ca892d12421b0e265859707f500262848037006a0024001871f078a0f8c88f8fb90a9a0eac3bd86c30fba1fa4402913e8ce300d40198f150ee200d401783e7089a037406b81c1015219bc7e98fcb1f623f1432d83cd14a919be33786810ce11dc601b80351f751c7e01b8035005e035c05380a91f723e2c7db83cd22861e0c0048003226115be3e08776800f03940738037006a00c40198e7b1d36001c7498771225a15bc2748509006a00c48a286c30c3244f432c8ea2800f44b429480070e3a1c7c39086c30d8e1b443ee87950eee44ec750514f8cfe1694410914d90461fda8a5c8150ef51dbe361876e800f001c0008529046545263b79147902a1f72391c8150e4544fe89f8fbf1d3a00dc01a80331e1a0ac47d4513f8a12196430c91329d3b197c2bb4771889a3aa2365d1290ef915be2848035006200dc74d800900063a741e283e11d3e3a8c2a683ab0cb21dec3be877f0d861b1c36587dd0fd21dc43cb856f22763a8429c913c9d3b142401a8031006e3a6c1a7802f001200041b783951d3a3a8c29383790c32196489f5145806a00c401b8e9b069e0024001876f0ef644ec74e8077072a0e3c1fb8e9f228a3a8a89fd13f0edd45162a683cd0755450e00380030a9e09528a0c54f0a9a407289fc6c3227b1f7440291328f331b343cc513b8012000489cc52706f144de2a191358d8e1f7a899c54309c2174a894c6c70ee13a8601b8035006200cc0178009000a39ec74d8e9d069e0e54899836f089211341f08ea11d463aa474f85b3225144ce283851d0a86186475451318a9a0eaa897c77f10221e5a3c1c7830e4d44b601a80311d4944ae3bd88150fd144a6242843aa24f1a842d25125902e1c7a3c1c6d10f05448e40a871c8e6b1cd4392c8110e4944862948542a23f0f9c7db511d820e446e3e486e98ffa1ba288cc16302ce00b288bc16502c200b288ac63f032e125a889c0e502090d0e1978342a22325e459a84771651443e0c9819707814436886908707ae41b2886c3d1079641d2885c3d721353b6e76d8edf07aa42e276dc3d707a63b6a112c21304494426310817f12f101ce3448681032a0c3a037c06f00e607ca1adc34706b5441e8839109006200d473d5109a20e37dc01d8de0a20f00cc01c803f1bc5) (q (ReplayFast.packedGroup 6 0x39c0815239a4720d7a936c56d0dd9490e0c39242a4d706440c9802ca4870c6c92152698dd21c2a3c5c7af0f15499e3fb85a2a4cb1dec1af5263889a0fa2930c6830d1619b292fc6e50fe5493635b924ca4bb181c34e525b874249662c283f2a4af161413852558a86494e89a8712a4a300f4063524f8c920c42926c6410cd91bb607285830dd9487e18e921ea497470c0815249895a1a8c2695247863a48b2922c187248718cc17f52418d4a0d0c332923f90161d5a90ec63f243948f635b84d6a2f7081c8bd52258b0648923f5d1350fd548963579224a477074c91352398e361db291bd1b3246b464437352338c720e842485231a22e0b6a917c0eb07e948b60fc84ad22f547ce2c091f2a4570394913522980960352913c343240a040a912d20d244747842d152158ada1a8425781890c620e84332921509211c16382881ea443063c31c82fea40f46443a3920704e1462e8c584d2a43f1a941a1521d832e126290dc58107e5486629a8390a42f06242538631092148563a9881ca4271454908d1ff0b4f45cc2bb45a18b4e19cc2d0520f83f6134a906c1f924171abc1a152098cca19e42d152078cf20bfa902c6eb0eb94456264843d2229480e3588342a4031f2c397517b8d6245ea8f9c0e707e5478e3fd85a481b702a406d51e18ebe20028e9c4d30f961ffa8e1c7890dcd46fe2c28272a377041c3748700a3631e643b451a38f2647ca8d0c631091d462e332918990161f128bdd17b0685460e1a0917b8eba1f2c269517780ce01a40f95171a31206da88ed11d235d1f6e0ec87da8ddb040c2d186ed100145a628b91eea2b7039c082513d8cc614443325139868e456a899c50b226506ce0fd81b2a26300d48bb51138a1644f286ac03323453bde2889168905b14648ab482b8a2245c2414c32f2305209e19d91e0904b0f4486a482387ae470a40dc0371ded206619a91d2902f0cbc8d84815842646fa1b0c34706c10d761a3835c902701048dd48118ab246823fec34922711f3601f9130844f084c113410d808a04323e0c35323151ece020917a80130874004477187c21dc2110c21304410d16197834484e30cd41384253842e094a12bc21704ad095610b8254875f0d2c1d747618406444a269c4bd09a50dd61a4837486f70d241bd42cd86660b3211ac215046908c610a8230846708541194273866a09ca1d5c34b07550b3e19982ce85930ccc1644275866a09d2111c21304450a4610c829086830cbc1a0433f865e0cfa19ec32f067910e61a6843886ef0d241bb437986920de21bec34906f910d61a68434886f0d3421b448d897e1232248c4bf09210fce26183f2891712fc24547078ec21c1a3afc7610ebd1d363b0874c8e831d843a047318ec21cc2376c7610dd907663e681d88e071f34381478f8f9a1e3a3a9c7cd0f651bae3e686ea80271d4c009471b8ea61c6a372c7530dc91b763a986dc8e731d4c39c46cf8f821b3a3dec7c10f791ea63e087a88dc71f04371479b8f821e6a3fdc7fd0ff51e363fe878c8e5b1ff439645c1902617023cfc8130f3d202e40d88188f5f206c3d7478790361e1a3a4c81b0e911f5e41187d68da7208c36947ad90461eb23c4c8230f111d1e41187468e77208c39d47f58fea202a3ddc7f50f751e9e3fa87a68ea31fd43a847458fea1d123dcc8110f711dfe408877e8dc3204437047a5902e1e923a1c8170e851f4640a87d08d8320543604793902a1e4a33fc8290cfd2086416867e9007209433f47db905619fa3ecc8270cfd1f5e410867e8b83200c2e044e78fae139a3eac7d509cd1f4e3e984e68fa31f44273470f8fb6139a386c7d909cd076638681d88e171c2c0ec47078e1e0762369c70703b1004e36980128d9f1b3c00946c98d92004a362c6c500251b0636080128453084c288822885fb0cc417e42ff86620bfa247c4bf091d118e260846287e3130c1f843f589860fd21d4c34b07510eb61a583ac874f0d2c1d3443b869a10ea8e0c33723c51dde2638776a35f08148d751818d624602120c559238103ce0798240a32b0d4c8ca519786a6465a8cdc5cd233546161a99184a27f0d1c89f51ff8a2a459a8fec20b09ad45b6036916ca2ff0cc48bf518d86a646328bcc34922f107361a781cc9d270d3c749471d866e1c7213fc33b04fd0fee26583fa84c308741304265843a0992131c21d04c50dbe1a7836e8927131c24943c386a60f0a1dec35307790eee1a983ba85af0ce416b42db86720b6a16ec33905b90c4e19b8312861b0cdc186430b866e0c2a121c21b0485099e10e8266888b0d54222439186a20e42239c4c908e511c6264847088df132423742d586720b5216cc33905b10a7610f829c84d30874134439386a20e4a1c7c351071d0e2e1a8838a871b0d441c643bf86a60efa1e0c353078111ae264846a88db1324236449b898e126a24bc4c7092d125626384948933131c24c510f86a6443a8f4c35123d1473e10e91cea25b132489651538672454a37dc8130df547ee2248f9e8e131c240ec51f980820d7a8fbd1b706bd47d609191daa3e720142ec473d90261cf28f6d1ed0bb147c602091ef8bb20d7c8f6c76b101947ae37b880ca3d301dc29a8392a3cf03cc078802c86bf0d1c1af51e583f20c5c0c381b48e0b1d8438251e38c820c328f0c25b0619477e8ef91e1035a06bc6f051e19c0a) (ReplayFast.packedGroup 6 0xe40a2534d80724aba98bccbd18e94abe09080870db21bd40a24d278c322472290c8bf05c6230205dccbd06720cec290824300a602ec0bc850f00724b8a05dc0391afa05e405d808709b24b82290c5211a4e35f405dc17900b60d2401c80870daa1dbc1bd845d1b5e4cdc22380bb19f1349e27a80390a1e2f548aa805b00721b6c68fc179010d2f5619b833902f22f4c676829d02364c5a5e9c121262d00be65e833706720cec00a8017003200bc0278049009a0d9c12184f309ea148414e8bd317aa35f46178c7519da143c09082250e321bdc0a381ab1aed2f565ea8c4716ea3044287805b044a1c4438c87130ede1b6c89a8379010a1504679c3eb01f2166c2114bd5866e0ce414e8bd516f22e1409082210e321bdc0a38cf183562eaa5f6c5b526892f561a4833706720a7419d826900b633c41e08bd5079e026c643821300b60d2419b8339053a2fb43b786c106f6048c090845b088a33ca678c6890d2e33043118d1f017632346788c989a3f1a2434b862319f23404678c1790c3225aa05dc213024202ec113822519b314646ea40bb8e221c6436086f70176051a5e9c337067609a45ff8be716de2f245e9805b077e089c1f587110ede1ff261ac43b0f361c625f6c71125e12f5661a8d6b19b22e7c63d8cf10692085c04c805b0242332c9784bd397fe2f0c5f38bd517da2dbc5e48bd306920864090805b0142089c665c6cf0e31330634881e9088e125a65ec339067632d629a8077048532b665686210c3a3752656cd1f0c32349a650c03f02ee4c5a62bc33906760eec1de8c1789e6007c1214bcf8a2a08948b9878296ff026c95780c68de7330462b850f16fe1c5c3fa8cb5195a1bcc60b844d199632849a24b7f98ae2f3c08a86f3182e32d465683e7089a332c6508c571982143c30c85d9101e1c6c0278cbd006a2dfc1cd81532697024c9a4c01f01a932f61138c56996b32f465a8c57268f010c28d92f2a6771c6c112533981361c6437180c6a65f0fdc2ba4cc78a4e0dd265cc06d072132a605085590759329604d80c68de732f462b803f0de6332c28c82250de6332c6508c570a324ce401f87190e2e1bdc3fa933a8de74ce462b803f0de62dfc65487190dee051c0a281ad02ee3292654cc57007e32a462b8515198d32a61128c56994b32a41568ca48de7315c01f86f3195a146c8aa8c570a3600fc3b59163196b0f4c66346f38d220cdc0f4851d0bda17cc2238cb9092e1bcc0d0932e8de7012499c8c57007e051c37786f30dea1e4c3dc871707360dbc1e29347196a1214259843708ea2c3a9a3cc5707ca2f3e5e791ff198d4cee0a385db0c9e4cea9a2c6190bb14d0e0d09330a6830c6c50c533f8e2e1fd42ea4a8195020b9449e533d822e024a99dc1a1066e4cbe0d6832b195132862da932f19414ce609181211972328499bc33706724cd609a85cd05394cce024836ea663193c195532f866e0ce42d685b3053a04d465c532d8fda15c2577c003000a095c39a8290953f2bbc1728a9ea6571cc44105329866e0cec98c4a15946a0b8450a53278b6a0484993828f0e6e1ccc37b8805028a0b9c2ec532785c60b840a291eb0bb14c9692f80c6a6470264063532185ee4c7e2a791c8a63b010c91c8226a6371dac1af5319814e098298bc1451f16089a98ac5272627016c1bd5311807e4c3e0a2930d9f160892985c52723994c2602192c8a60f16fc0938438a60b08942ec93038fea1c5a980c5830b454bfe19886330fad4bf639d8754a5f71abc97cc203244d4bde3af8820a5eb010c979c6d106b14bc601f8220a5df147474952ed89ae4bae3418470a5174a2c1ce52e981d649628c4c79909cd19868c48660a5cf033c10481c8a5cb00d428c92e3810e4b8638f8224a5bf016401b808723320d6a96ec19d0c96125a96dc6b30bca189a96cc6bb23f948169028344a5af061c96ac63305f94b4e351849f09a54b463c8875f02fe4602967c6bb09ad4b36102926e859b17fc0af82cca5971c6c38752c98a360d7a88bd117005a0a5416c52c78b02168a380c7fb0e01467e8cf8a74a58b0b940ac85fb05994b0e96190950c3a4412961c6190c424262960c969257f3bcc5834a73935229cc25089b09353127c25689a888e705a423952bd893e247a95dd0ef161211ec4b250ef88ea11dc4b541918322070a864cee3104a43241eb90eea57311ec88852b78ada29fa4f4c4a9095612744f452b5927215b449a52b3887a11aa958d2b1095212b448a52b192f612ac48f52af894e0eb2956c195064a070a4cbc997093e2632955c2ff0e921d5a93fd27f22c5464e8c98270a407081c90152a9840646cc3579191254f1d541a252678fae499a8b8c1f70dd61c0c8b8524981ce07dc92492a5a236040a934d26902054a8e02280d2a54310f423751bb83ee46ec0d8529f80b208d294ec55f04cd19963188664a5374a6c4f584af16694a6e25684a913a94a660238092a52f1e343e45295832205340e2529382d211c28c5c6a3231546268c484d2a5231a2c24b528f832a071a946c7070f214a2e03d8104a513470c082472b8e921caa943c04b01a54a1689a87d2a50710f489652818dca1db2393c25700b21b3c39346c98efe1b2293fc54324fb44d43b2527b808e45dc01652798856114293bc44d0cdd49d692583f2a4e748148c05271868606dc381875ca4df))) (q (q (ReplayFast.packedGroup 6 0x36a66d4850f0a1a31ba6d4cd590a363232611c02f18461bca6bed1350a7d35c612386f29a2f0cdc19c812d0539340602d808699db00fc0bb92e2995b0a9c6954c23984635646468dcf048e32b45d84cc1814e09a2656c043044a1c643b5835d07a636f262bc3eb06f1310604c80c29847308c6208c3b18a3091c5c94c4787d61ff2620cc23048e2de2611ccbd1846350463a8c3b808648e41124c23983a31bc64980370a4e016c61187e50a8630bc8b187630eda1dbc36e837b08f2021a617c3d3190d308e01b931a983b149c02d80350a0f141c1124bd58e22089a5e1c33706762e662b080b304d1141e38887190e261dbc36d9135039b0dec04384790a8500be01783650de600bc283851d06760ce4274824300d60cdc275801f09da008414e805303992ade9818ef6839b0cdc19d8269197a07345de8bb717322ec45bc8b83170a153c1a485270c32084c555c5b511474a142a141cd997a1a5c0f78471039a35c44514aa5a4a61502451c6890d2e188c19b83391612228c55b8aa508ba2aac6468daf19f200d42248c4702f24aba555c349066e0cec13485270a861f745558d011bb633841468b8b8a9e1f42555c5270a861f8c3fa897912a631824bcc5270a860bf63f382758e36349a0e6cd7d18ea33b46c4803502bf16d430c85d92606089a017c6f3197a07bc34b815f08e200bc0e68e9306de01245cc8b7504ea2dba017c6f302be00bc17e46d9974a2c9495c897085fb0e6c1228bb10d120ce434b862b1716188417e42cf8ab20eaa0afc02f0de60b3c0af42fd92f21b6455542cf8d12078434b82cf089a188c26b8ba4859f32f417e82cf266e2f0c0bc8c1d02f21a2434b8d7d18ea2f542e386231b1218644bc4c1da66e016c22e80871b5e320436b8713044d2f0e61d845d185d0b3e16782fd806a00cc60842cf997a2f0c22e82cf05fa311a167c05b02f2021c36b8713059e088464642cf859e089c64c844719012f0e6be8c2f18ea33b4019817917a52e9622d911108ea11e44ba4b5989e60efa39dc73b254d1b6617082e515b1057e01786970de632f40f7847112e205e40bf86970de632f40f7847102be25c436c82f316511b6634b86f3197a07bc238868903c211ec26b8b2482bf1a2434b862b18462ca42268cac817704844a991eb21a900be3798247005e1a5c65e81ef08e21a240f086d902be02ec5ba8bb116b22ef42238cc1174a135c2f68b75024611745d5852717862e142df84390f2a44a41ba83eb18ae2e7c242898516a22fb623d8b4e97872eac5ba81e103d20a8c1538b8b171e071c310817b035a24725acc5270a1618642a187dd0fc61e4c3fa8953170a4cdc5d2845d024616cc21c49538a162fb205dc3490db21a4434481e103d2016c5718d170176311c5e18c510a4e142c30c85430fba1dbc3fe837b07d6117461d9337183a135c62082190b6a2d643e884990a92463205dc05b006605e404386d70e26254c0198179059e02ec99b8d0117a632626b8c2451959345e571868903c2111c66084d71a2e00cc02d8179010e1b543b787931ae236bc22e81231b1f0dec27084389ae3149c3fe837b07d6117462b8da91b1e0b341d084751315345e02d8c471876149c22e837b0ef21c6c6938c1095c71a2434b89618bda188a3d0c37b08721c2e3cc87748bff143c92a822682bf1bcc65e8d7d173230bc0af8cbd0066178c5ea8c74859b263424e899082bf1bcc65e8c2f02f200cc6be869703de11c434483390c4636242858619131225344b085ff02be114c215933708c633b43d08741264e0b3236cc247197a1a4434481e103d21a5c22684490c46125c26b870b0db235f46c48d771ae2142c30c85b315c632f4407871b1a4e31d25acc50b0a861f8c3fa8ae38ba612a42518b5a8db3078434484d703d21a4424b86970c4632f40f784711a2e36f46d7845d0db236bc22e8dd51b7a078434484d70d2e32f40f784710d2232b4646803505562b8c3358d3708f619745ac4d1780b61a2434b86230a4e345c6dc845d06f61de438d8c991a4f00d41134d178a4e142c30c85430fba1dbc3fe837b07d6117462b8d8f0742343e4c68cf188ee2d6a385c1e10d12135c0f48691092e1a5c31181ef08e21c2a571c05b010e1b5c38980bb12a7375464686778a32089205dc05b010e1b543b78527059e0dec22e8db8805f1bcc017836f01760e6c22684490d121a5c31181e109ae07a43488497197a07bc23886770e172e645d88bbd17562e9430c845d0db32d5c24e8b508cef1a2434b862303c2135c0f48691092e32f40f78471066e091465686770db205fc4b08953132226340a9849d123a0c5c8bd46d99a1e117468b467793122d5c5718b5102fe1ac424e882881771bcc017836f0de632f405d8c47185e0e6c5ba803105fb0bf40bf824518450bf602d8527010e1b543b7837b08ba30ec2238c51059f142c30c91d681771bcc12386970de632f40f7847101762e6413ac27502f609145c54275816e33c45d881e10d1207a434b8275174a111c0e28bbd0c46349a13ac1e103d211740e28916817700e437980bb02f24c5c02d80870daa1b64391876f0dea4d349a7811f023a052419681a703524d449aa82750ffa323213ac4c301d616149a9870b0e5e1cfc3a5878d04ea0b3c92c867705fa09029aac33912454d4e26180eb03b14d4619d8920a69f) (ReplayFast.packedGroup 6 0x30a401f8c2f1a56339c6148121007e354a63ac03f18ea34ac11081211aa531d601f8121158e35949af82250e321bdc0a2817b055a3422617d35f04492b1e28c85b5044a0a3c562c7330e212a8e0fc92709543045406c4a27866e1c6438b86f70fea051c9a185da8e1f049c38749b58a36010c112470f8b7e10ea134c3c90a9a15da117c02f042a0cdc19d822f045a1c3c3608549012a09a24a0c2bf05d11e6e007829082fb20246378bc902fa1e6c4a0494d958a2b1c25089b4928331844a08c11129a4c6a4cec7f50fdd253663382af193216d428b8c6b129a001466085db101a1dac8b1815318d60bdc63382af0d220cdc34481e1190e19ac26b89b509562b1a4a6c2f70b6a0a443998805227d250663081e103d204e415c81c71281250e3558344928331ac9948c5b05ee0cdc4ce8a190be6243e18e8a268f3720246308c6f02fa1e6c63348bf87a60d823cdc33705560ab46088c99024201042da88bf101a1bdc0a381a10f360caa45fcc871dee324a3cdc6910d12199a39bc215013a0174009417da6c6318466f8c11117e00bc15f82df0d12078419c86970e6e326431384d70c3a05fc0be8aa1155e2de415a86b1062a0ce4550833b15062f24088922b11d51cde01782bf0d12078419c844b1902135c2df812702fe0a3c5bc87370f3610e422e847718ea0e6455148bf982200bc15f82df0d120ce434b88bf024e32042258c990c4e18744a648bf982200bc15f8bc9022a36e46178c81006e16fc14787370f3610ec19b833902a625044a188bf121e063c18b91ba985f00bc15f8db9190216fc14787370ed630ba6dcc02f057e112c64c85b5051e1ccc402861d0bb1337e6308121008205ec0a286f50ed230be8b18c2f1925202619b833919be4d946378bc91012326415485c7054e304414e8db9003200946088c6b264e0f1436353278082458c3b686f926c14c6e9948c5a9013337c63793651792202468b932690132024649513f8bb6330632e8c86901313ec6608c5b266e32042d9854f1012001498d936c901313ec6608c5b0a9e4cdc64085b3227e30441528c6b0cb6176c9b688090f361fb421d91a909060f149b4513f89f64cdc64085b3227e20349b585daa27f16cc89f536b8cb2321a89fc76b26d60f1489f536d868e00bc10a870d0a5232329b5c79b0ed610ec89f848326d30f248c28c7aa6cf448c119536599be31bc9b1c51319254d860a381ad190d337e66f851b26bf14546af4d538e321bdc0a381ad1aa5337e61d8cdea6bb006401280d6a6b701140499359803e035a9abc3c501b14d2e022934aa6ab006401280d4a6a3458c8ac8572a69f0d7c9a6d1b1087136e608d8db8a64f173c99b8456a62f130421c4cdf99be3562985c1a101a54c0e11782510fa145ce99d880e92770b8c173893a99830cdc19d8cc0a29b08ac126514380b2021a6bbc61b0bb1337e98e8cde80430064010933c99bf088c5f0833b0e2644d466f8b932286166c6bb5143805e366629485409b0701148a14d77821e0a1a66fcd5f005e14a403d8713226a1c5c3fa8be119be14fc2cd8d6b822a314266fc02f0456337c6b282a30499337e99b8d4d0c3616cc684829f105a34aa65ec7ed1b312f9e2a7882a8de712141d6450783564c8a218c71b044507368b98572805f00bc0e683e70a0e07348a6843119be143c01783c50de632f41f082251b061c4438c871517ce35ac6bb914b0dc61fb45bf4d99875a031c25387829b071bcc1238507229a10c466f850f044a360c6cc8b6e9b0710c48a68cdf0a1e089438991350e321b6c293805b0a82166c6c180849b331c543f687190dc61c448a5802f039a0f848a6843119be143c1e28bab173e2dfe3c1854d16fd360e07c8c5186760a1a283d14d0862337c28786f3197a360c2938247176e016c28341cda29a10c466f850f0de632f4628807b044a1c4438c87130ede1b6c3b591351b3235049858527039931468a6843119be143c112914d0862337c287802f078a1c643b5916318a21bca953c6210a8545363798247086200d401d8043005e2e4c1f38b6e99bf1bcc1238bb1229a337c6ac8d990eda1c6c8d5843099bf337c1f3802ea29b10c428a8dce99bf337c6e74d99886200d401783c522c5337e5ff8431176200d401783c50a2a305c66f8d990136453438887190e2a452c37187ed075a031c2bb84a71b7945362188d718a2a46aa66fcc1708622ffc28a8bb1006a00bc1e28bc319be089404c87110e321c5439186e30fda095406185730aee160c350914d1031305e2a7854d19be2f0c6cc44318de6091c60b843116f200c45e44aef85ee2bba60bcd71086200bc9538c16886310c4981802f182f0f9c6374a9b8a4e1502218cbc9192600bc9818c6f078a32343798cbd18ea305c62d854f07c231ec0f486910932321c04c82170a12149c19c8247048a2de4633805b08621b5436f87dd0fd2340499185430f060b9c17284a7153510c61a4876f0fa21b041bd85ad0862046c22d84451901305e60b86f2a6172e4c02d8d40a6073234286802f078a1bcc65e91630eca44d41228c7518ce188498552e58e3e4bc2957c17f25c92f3e32f8bcea54f010c01b8b789b73048c19b8339266e0a742e38db8a50b026404d8cd11786351a92ac76f1b5f1d8c1af4c2385ca0b9c5044c17866e0ce419d8263182e0982017c02f1846)) (q (ReplayFast.packedGroup 6 0x33ec6d3866d0ec6452c691844f06aa466c68282190fa22d0c5a5cd0f16a12d0e26284c909960e945a58b4308ee4af26aec4c9098e4e32691c4c9098e138c2d686f3271a36ea67dc03d0a1a19b43b487f5089e1e8628684c9098e04bc22285ad0bb110be3f481f11b2e373404d850b19221e842178d570796458c3b291350c324732678c0f90b361092217c1f11b9a142c3438695089236b4311861919220d2c26284c9098e132c65e845d1af647a49d78cbf175e085402c85430fba1f9436086db085e33c40434cbd8992131c2658b5116122d0c1b183a116511e866488001000a00f40188d57175e11249d78dad1af616cc22e87a09923132426585290a4e2dfe65f91e91af51fa65bf8c4518721fa46274c278a1e459a601c4850e1d1fa604d83cf03e214242a687e9187e111c616803d22c61d8c3b6876722961b9465e47e98a9a07c424286f30f02452c3cc87e90e1e308428487830cbe0a9c6134bb585ee09025bfc44b089a02dc26284c9098e0fa46018b7f1aa2352c6ab8485104a2ed25bfc1f116fe322c625c3470da2208a5bfc34710461d9c3f6876d0dca1d8c8a583d7007a07c42848b7f25ea31fa601c0b707d2131426484c71b42371c6db8d63079612145dacb23165a11dc4b946d1807616f628786d083e307c46ae8c910a3637042de92f496d746c438747b5a6464a041b047b1898e132c9d345bd83e235741e283c7272907c63d883e70f620d8c2de84471b6607c42268c4b02f22ed49d78d8108ba370426481e303d6300c0e281ab13851ec62de81f1089a312c0bc8bb50a3a4eb239ec0650a560de22dec5bd078a131c26593931806465c6ce8dd3079a370239bc115084116f639e85bd1aba07c434386950c461ec41f387368f631a5434386230b7a35740f884c50f611cf62de8d5d03e21a1c26286950c461cf43d8d22706c63bca39ec5bd1aba300c39e86950d0e188c9db87b11b3a07c41f08737898a132439b47b19b82026c9d78d8106920d3c0f884c9098e12146d9919b089233ec6258219024200e40d5817b028e348c37786c100ca0924662473d8f6236742de8d5d03e21a1c26284c90d2a188c1f0873c8f632ed42de8d5d1b8207c49db8179090a312c2248db28b7b4e7c9da85bc8e7b489c39bd2b9164916f69db8dd90a2e458c3b487f50ec61ccc3b681f116d6132425d84c71b660d548cd8cfb0b6a16f462585d91b8237642da81f108f211ec26284c90bb6129c0a989de8b7b16d437c8517068e1ecc09085db0bb207d40c485bd05220a3c253848f063605643d887b50e7a1d3438392c50e6e49129dbc1f10d0e13142648695098e188c5f68cf116a12fb626284c9098e11e45f653b588560d5c22753b38a9a0f3424283a6a75f132426593aea7631b343b453af80da0e5c1c653ad87364cca9d5c36316194ea626484c709960ef41dd802509f611129d3c3e3232d4e9626384cb261b02cc2b083c2a57b131426592bca44f1a1c2628695244d4af64bf84751301489e3118ba483e337040f884c5244e127c4995227898e24c20f8c1f1127147ae0a9894e827f4c3409f49978992131c9c54993872a1142336c3d522c507c633681f0931f05148f585da8cdb1a3c343866d055a199a464c1e303d6131c4c684a1123a0ca44a341f18d1e1a1c0f886671191260e11f85049193370426286870d2a07c43128dd91a46263c354861d13211aa626284c7129e078c0f584cb093e12744cb898312f61aa40a981c5038e02dc06783151192258c10280e7244d263e26386870d2a07c43128dd91a4618744c641f19b82131426381f10be6253e95e894f131612b44c7494f8942129c4c941f19a4637040f181eb03e2251e0a981c683e307c434a84c706520a9c16c894f128e256c17185ed1319253e26284c7129e25744a482e30bda26424a7c49f12c6253c17185ed132d4e569ca8d9ca4af03ac92b53a38992131c591849f16554e861e781ab139d4e769ce84c9098e2d4c25089e2a73f010c648539d8992131c24f84ad13b94e6e8db8140a73311fc9cbc7a50ec9464e075858523254e5626384cb232e300c1eb8dd2a727374c1ec8dc0a7231abc2c0820323c60d129c7c6af067d478e8f1875aa47f48fc33152bf8c221314264847b257d4e360978444a7170d548cd538997d647a45e8538780da0e32938c6b723f948ee25780bf03ee1a8418e923b24e14e16325819d06214d462a6851326a116f62de86330521486603b9218a57b246495e891aa7071ae43155381a4fa15029bfc50d254d4d162859344a6fb019411946f381360f3c379537b8e2208929bcc4e3087545563719154a6ef0c048e74fc99f9247fa9bac7930ddd4dce21c800d06f54dc63858434a6df06a49b6cfc904494dae2e993698ada14f29b2c561078133ce2a683d123764d8c6798572a6c7026c1e880c2a6c30bd414e535f8a52016411951bb813615348dd53438a4e4c9e02d8378875715341d5531b8a524a7a892c5270a851b1689286c4a3770f441d5513fa37a47fa6dcc3d722c511ce30784729aa713ac27483f7071e007c1df4cdf807600d46f54ac5824e0a445628224998346c48b14a27944e05f661d817c98eb146c02192389877146c61d4c2f8e3626d2513c17d101200bc6738c2918ea0afc6848c2f26be289c1568d64944f00fc4048ce7024208942da8a26985f) (ReplayFast.packedGroup 6 0x1c6437b86db010e003467e4d059312149c2948cee99fb296467dc03f028933c60bc8b9d19df4ebc1248cb29873133c26c931d16292626294852719de30fc60c8989162a1c341bc8b8b09b2138498e84cf17aa15542268d0f1872201440787930e360894002843b090a3242677c989162a1c3429485271832188426c84e1089611246878ce3899e329e02191ee931314a42938c190c421a54343862b0992131c265817b10a626240918121187e466c62accef23d2328a4c4c5270a5230640bd86950d0e18ac31084c5132213244c4896b098e263426c91db099e0d8c5d2849d192130fe26484cb197647a46ba4c3989b213846bb4c33848e32ca5cec4c909962e748f48b80983313242658d1323d2329a5c5c4c909964e2258ac4c909962c525abc4c909964e1a581c6dd0ef12966226870d989e0de45e38b8b182a084c60c8b5718aa29640f88b030a1e0d2c386876b0fa644d41bc8bc7022a30cc61680430792458a619c1f1182a143c5818379178e131426583e7084a18642cd853c96af07c460a850f06f22f1c5ab84eb0a3a30b40218c1b18720f242de916298431c6c1134c1b898e132c05483c2983315342a78c39274a306a5abc1f1182a2d5c61f8447185a31141e9850f25e92d5e1bc8bc716ae30b40268c4517aa30e41e6848507ce1324263836f164611741ca8c3297ab131c26583e5232d2e2e3d88c3896c7029c3634b5788560d5c2284b43822a109252cc4c9098e16cc2da8c3f27163082368c205223910b610b8509171508c615f8230874b377c6e6865f1a7d0de61d2837918290e962168379074a4e940f88c5f19161b446398449190a29642268c9c94b3142430c85b317ce26744d446d18da2327401e83d90a9e0264284913922c61d8c3b687930dca0aa40638c65094e1c3c2258c848acb159429e4a57a4fa47324d4c6590ba51b461a38be722b2208a216cc9706f30e940f8850f00760de462789a9085a36dc22493a91ac60f1436891629353132426585290a4e2d0a216c4c70996084c28789a9085a15241dd83c50076089438c876b22c60f846b149a980762f52216c34d0fa216fc2d98cfd0552377a1bccb57074a07c44d48ce3099613241cf8b63160630fc2168c1923d230cc04c803b09760d342a7850f0426089438887130e461dbc3e8913504aa16ec2db85410b3a167c33f872d0f1a09cc974805f06f110b61a6854f013200ec2878213099212ec26384cb044a1c4438987230fa244d412a85bb0b6e1504136826f0b3e19fc3c6925914b210b452b4ce393520e940f893a9078a338c1f08c2c99c700ec28791630eda2f0638d91fe93532d5c1d2803b03e2143c26384cb13524ea41de83bb003e13cc8d28bc1044a153c26284cb0e321c5437187ed188233c42b94bc18a9e00ec287821307b20f5c5e0844d1b9a32446d685b3069a336e9658226978300ec28782131a8a133c6a8834926f6153c3e885bf0b6633ac1548d6893532d5c01d81f10a1e0f144d481a1178126a61e28b57007607c428789a91783455499149a9874a2d5c0f883c50a9e00ec2878bc10aee26a41f092f31aad309e3b59162978300ec2878b6da6761fca4d4c4c5098e129c4d48a6c96af0e949d28c1b274a07c401d850f0426131c2658cdd16ae4ea41de83bb19b6007c2a484f3069a469466b8527184e1c4438c87d10ed616cc3368ce3089a33525abd3a503e20f8466e803b0a1e335461387190ed619b25a8c287048a09fa5a5d27d06bd2d0e6c391e919912ca627085d8962b14a4293898b98b247a463c47e9a502458a219c6c108661f421d2c0b703c607ac3f483a5188a30e40e2898b08b12c0e26484cb0a52149c60c91e91865262e1e78c5503e21a1c26286950c461864581842f06c6184e4ea84a1166910be4e484a116290e963f4842f074a184c4c583cf0d0e1a543118b09898a1324398836322212c0e2638b3106c61cc24c5c42f0fd20e9430983cf089207c430c84c5098e36ec242898b27562cb24c5c4c9098e11d458283631645228e30c86211a51184e0f88da71146186430948a38d0e1a5431146138892364c3098731898a132458a90ef1611184e26284c9098e0e546b7845d16a22d5c1b1849d1651155626484cb0a52149c65b91e91add154694683f289a3138c26f9372899f132426585290a4e118665891e91a890fbe89b8806874b10bc3f481f10d0e1a5431183a51a9635a430c846119620fbc29482150c32142c1a584851aa235745a185ad114511866b486190a160d2c26484c7099647a46a2852707de12146a88355233635746758b430b5a086445143ef898a13242638b4a87db131426484bb098e132c5818b15161e2c241f783ed09a2133c244848708c2117c3ed43a58d2a1fa43438623085e07c41d286191b0233ea1d2c1f1074a14a42938d0e874b07c401e850d0cda1d8c8a58da71a461d9489a876d0dba1dbc1a386950d0e188c26484c719f6187c30986211a52113c6ae84f50aa20d548cd83711a0a08643e883a5199e155495f82491a022f022aac24907390e9626284c722f21cf423a8479074a262a2a8cb6d224607c426484bb0996343c6c682150fa215642a8855510421cc41c591a50732014c5e08541010a46cc1194d818a1a138429485271a1e00f48f6866c9a1f13242658ccf23d2363267dc03d0a1a0d1c26284c9098e)))) (q (q (q (ReplayFast.packedGroup 6 0x113429e870d17aa11749d684c50992131c2de8ba30e6305e44b88985093a261a2dec4c50992131c2428b4f164626142548bed16a6179465e453d8e1a2f5426484c7099636b46cb845d275a2ebc0bc8971130a0e844be421996be259c386844b06f216f4286800904322f645fa8bcd0b7e049c22e8043269d08665af89670e1a112c00485bd0a1a03441b884cf0a7a0e743d8821900860d7c3b187650f2644d4124844b099e47343108d191a2a33946018d1c84330d246328c85192e31fc10c845d0b7e049c2a689188a7b0de429e800901a20d243988249154a31946428b6508ba16fc093934c954b1434021835f0ec61db43c986dd1a022ea45c4845d260d14f6286800901a20d2455292bf0e62092429e87e50ed62d94021835e96cb206c5be453d8a1a133c29e859b098a132c08a8426954b0024068837115492d2e3108b4a96bf259c154870c96972d2c8e647318d2a1a1c31584c9098e1cc43108d1917be11743d88b051a2a121468e4b158246048467a4b098992131c4c5c5c50889259e06882470b7a1434020835f0eda1be409c89671316114426385c50992111408d817b02f22e340a381ad055a2e424c5c96702f22eba4b3c00906e20e7426284c912ca25a42f690ee8b7b00241b884c50992131c4c585bd172e0e740bc896512ce25a487785e512da127c6ab45bd931613242638b091aa217142228c730236143c01f930f0b7a0342584c98b027249e22dec17b0b79262e00480d106e20de43868be50896354422e8d5713162a96123839c931713242638b05090a1ec46a547a1807e4db2354d1b7028d141e5e681ab191513462df842c87db322c0d68c6c859b12149bc86f281a3002434384c509921a5416680d1196213441f68b8102f225a44b2845d21de32ec223862289a3132426384cb06f21c345e8844917aa32ec65b845d15fa2c141d083e715e503461668009099e1a1c34a850d154a03443868c590426134465d844b0c461aa439844d1869211741af87630ede1e4c26887d10b6616fc66782a91945034665f8aa5001214341af87630ede04e416684cf098a13240f181eb098e141c5828b0706f61274250805300b62bcc4e18b81038a034406780928a0f0024286813906ae0b3426284c9098e117465d83552336328c22c812123b617b477942cd80120dc426784c9098e141c65b82cd19620e74286898b06aa466c6518aa506be1db43b486f90fea1e843868953199e171465f8445078e2c240908b5f17a206ac58a814096bf131c4c584c906aa466c6518009059a32c42868aa506be1da43fa85070f421c344a98ccf0b8a111409084cf196e0dc41ce8b09004a006465f83c70eda1be40888b152616050258ac50d08f249fa584ccbf06be1db437c87630ede0dec0068b09162a2f445af81a1028d2d7e012801901a52c5626284c903c607ac05b81ab038a05044ef939d08f617945344b09997e13240f181eb0222104c5e881c527411e862258ccf0d521e82552c04318b1262e1668cb10a1a00242678cbb08ba262c3ca879922521da41bd8a5980020d7a4c5ccbb059a32c42838cb713160f24664498b80120b3422e8cb10a1a141c65b84cf06b21d8c3b7914b06f6134400583ad090a32fa166ccbf0a0e32dc00486870d2a0d8c1cd82cd0892113465d86230d52117465e42cd9702002426484c70e1a05e41668447197611742428984859b1a1c26284c90d2a131c31186a9059a444248cd1890871141e3d88bd106f232fc9d28c9f123232c4286804106be1ec43b68bd10dca0f542834919827232fc26281e303d6131c5ea8bd1038a06ac1cd83e1170224560bc8919122a127448d43ed82721a1c26284c903c607ac34a84c7197e0fb465b8bd517a207140d589c3138e271423a849f085e272c2f2862287db00245b281390992078c0f58cbf07da333c4c5844717a2071465d81ab08ba270a1f6c6870d2a173c30c862307d9262e5ea8cb70992131c65f839b088e32ec22e848516091aa630c8cce8b7b0924686446186c6035a17ec56f0e31002600484c90996262a004c50f05fa1c340048c3f08924c74230400985fa0de45c586a9173a00d42878213099e0d342de8d0f0b66296465980090fa24dea004c549183600246b74a598992132c8f485bd1a1e16cc1a682fd06f22e2c3548b9d006a143c10984cf1992336c2a4854d183632da2dec34d05fa1c342de844d08c116f63548b9d006a16f440d44618992132c23042fd8d522e742aa82fd183115562878ca1001a33b217ec6a9173a05e401a8bd30aaa265c61f834d048a32cc28784cf098a132c17e85410b36089c38c86db0ed6022c40d80f919620e5421342fd8d520bf45ce46a98d5230ca4c4caa50449232601f936e8d530e645ab40098ab2002466b45558992132c62a44cf899e149c2948a591a1e186434a86870c46131c4c684c51322324446486a8899f30e4294852719c630fc34a868714b2188c687861913121a3c26383790e1a2e2c58a82ab02a6329c2678bd5192219ac2aa84851612279c2578b5e994f186426c84e1194d338e293852914b2343c30c84d909c230e43868b150892338a61cc5270a522964687898902f22e7461c8cef099d30e630c84d909c247c252cc9890a4e14a461c8cfd19e2296267ecc391a0a33f458a46f18dae1bc267ec5290a4e2e7426c8035044a) (ReplayFast.packedGroup 6 0x369c88d8982a19b1abc2d150c9938e11ec4894ac9948211ec494491ba4fe07fc0fc891a891f18c40c484a7091d2abe2de8aae9133226442949b395920c6418e89b2959327bc18b8ac88b3314b42cc4ee38952134a412cee3219220941ec83d521994a4e0328234a51b054c0e54dc183ba135a54ac0e701ca2a52478c04501a923360ff81f511991fae3f5857091d74a5c26940ff81fe134a16cc29305b20c3a473c0651b81231e02280928a43231c29082e705ca239a463c8f1118e0b844755281871201e28c5c12f089d0e061c08078a1df00549a44ab1898643ba44ed2530445210642182e31081226644e82e11131257e2b6918a81db03b403c494b92960b8c4af4a9f95622a7a676c51519d949fe10381fb0402244293ec165222d49e610684d6a4b74aec96049b992ba07d44dc5259895e129c5965245814a028c0f942d983ca0b6216ec15705b948ce0c481d8912f01a40b5487f895606ca421c84305ca225a43dc87f10f61412915c78f0eb927ee07289fa8f5f130c5d486390f5d489e21f846e8eef07943bb521f88d647c6223839ca3df0d8c22c51db832a0c94149830e9007086c10f82d68fbf1a34342866a8f5f1ebc4014593806a1f7c693458f8b26163a8dbc6850d26188a8d8c29b061d466e4d6831d14f932f68588cbd214146261708a16a28f0bb411b9146a30708dc1788da6a28f0a5c16b513f94520b84505513986aa0d442354a159846285289bc21f06aa1734282511d8d0a1a4c315483d907220f4282511b852e0b62888c43f08d543be1d085508f172ea43c58bd08e0b18c40c486630e0a06d286ac31d1355336e1798cdaa15b05a416e4b0380b64c545818084a13715bc6c04fc983b6125a558c2e705c22ac2077c20901dd2d7e0ac8b5e9f8f1ac48c14081a5c202027e1c5270bfd3ee61b285f50a3d16661bf85989f6f17d41b4851e9db344347698ec707923b2a74fc65f0cb6424a6ecce751cd20f446f84dd393ea0b9c4904dc18a560df26ddc3c906c136ce01a8d2700b61f7a6d3c16905b536769b387109b1b4cb438a40ffa23603fa6c0c52b26f929965328a689aef43cc78083cb21b1205e0fc831d102d35d63d78756818b00ec8aa80c49aa3451c1d64d4582424352691d1cd24fa0d62678c0a519e1347602480929a333ef475383cb1f8d34562fd92f6819303247e38fbd078e3f321aec05906b90d0635581ff0681344e21e844e9a1f11ec53a4d058bf605643ed4cfd926633d623a892e94cb11ec23c8a6494d324dc53b847714d133c60dd80d28adf1c842b7917899df0f2470b4ce587a20fca659c0171965338e52282e714510d0696292fd0681337e171892299b71a1434985eb0c49335e3b7837a999f00cc70a40c981923ee41e68fb681930f241e98fc2818b032400180c486bb00dc042919906b9332617b9056998b3b641e48ed6997f32fc7db83d11d3532fe1eb83c91d3d32f61e58ede9977029c06b4cb794aa287418c8a2a9967007c0494cb180da0e3a653d38122c5328e0a38ca1801e031a64fc50d24fd2b162df8ac4992300ec7e44c55899a4ae261fc513227130e62858d76935314444d44c3387924d425e9c03f17a5306e101922a930b08144c241b7894206da60cc10f25452fb601f822497bf14348fc4bd98a524dfa336c03d0cd909a6289826897ab0cd49a94bd181d6496a5d4c18f246508f628d8b9082cb059411e4ba58086337a5cec31b25ad2e5e0fc921e904f19244134823868e208a40dc3471035204610b88108f9b084c3e640d181a233125c8c04322c52e36286835c81b701341f280da971702645c4c54f04a92e0628b835e96cb183c9494b5f8bf60b2a5a9c43d1623065c24b4aa580ea0e324eec1e503ba0712038c07103e508f611e82da909b04843d040ef899603bc0f9484b9096213428248bb83f2080c0ff88ba930f261c1e983c92159261e84e83cd2135163e2c78504930b039495291ae90531ac441443f581ce16041fa497d814e099a4b8c6850d1a199a4b3c6b30c45259624e91ae922f17b431441b7831207ec0db45bd85c60b844c8453d8ede1f441d19342849316d41474219898a131c58689c5095a2c42004c219088e16f46d68219089a002422e870d02461c342678009043214f42de891701a22fec4b28c8b12ce05ec1248d1c92cf00e489f8dc692cb13245d7817906c6259248bc51d0992078c0f5844d0e1a07144b88967275a2ebc0bc891692e31c3426493ad175e05e44b8496797f600e405f8967275a2eba4b3c05b02f20dec58180828e6305e44c345bd801214f410c84c50992078c0f584c70b7a1174398844d038a1ec448a8b25094a2d3a48ac4c9098e12ac2508b228f63131426484c7139e277424e89de8e63117426481e303d61ec4398844d03891ec622e84c50992131c1b18b0509422c1a398c363138516f629e8219088e147406881e303d62fd41bc81ab027207142de87310f6205ec1248d188f6314f410c844717ea0de40d5803902921bd438b8c8523fe36da398cba902f20d8c48945bd8356131426393ad122a2ea229ec2190a3a0f9c9d682190a3a111c00483e7089a14f42de87310e1a13142638ba902f21ec44b98ba512ea179448cc49f12f51ec610c8009088e0f9c22685bd0a3a14f45ea8d93079a36da398c70d098a132426393ad0e622ea22dec51d088e)) (q (ReplayFast.packedGroup 6 0x36a468489f3142a04fc40a81a9195a35924f9c339066e4cd46a6834d18de00bc404803b250a048c6658b9313e6092c50488710d121a5c31282a70bce34ac18c8a1693e70ce419b93351a9a0d34637802f101200ec942812319962e4c10a833b04421c4438c86c10dee08b44fa824b1a120b8467d487198de00bc10a833706720cec5038a191852289c01f928513e621c411682210e221b04090812319ce4cd46a64a19940e0cdc50c8ac705c22492563c3371a120bcc1578d59144a18646b24a07866e0ce45034ac3807206a406348c58a2a07348ff4749866e473c9948d4707a22f8239fca0d14560b8c529470983fe080c46246cf8a9e15da25dd25f2645018e10b80990d81017e64584c50996017c25d8d5700c60f9c20f81f100c612ec6ab805f098a132c1f3839b084a2ebc07c8b7f0b25018e031859b03e212ec6ab84cf0a821f743f3876f0e3608946938001007e2ebc62293af089235ec6d6845d06f512ee02f851b25ea131c26583c5232e365c1e48dc686e73574227405fa6762ebc26384cb27f2355c02f8d9706e60eec27593ac86e74fe46ab805f07c2365a02fc05f00c714546e3405f97f6026c99d8baf27f2355c9d78d7b0076084c112837927ee37349f9803b044a1c5c3fa87190dee1c443c9872301360d241098b69098a12ec26593f10d9e232498881470bb63d9c032806300be34cc0fa81a30e1207643a4873f08f64b145638cf7173a265c1208dad19ba10e4180837315854fde38c93af1af60d249fb93f10d9e019491153f997f600ec28d82250e321dac4118dc6a6772fec01d933b1b9a14649f993f91b2e089438c876b27fa0d7c6ab53fd807608943888213098e132c1f083bb275215246d6834d0fa2133c0f853f9a676373428c8bfb01360d2c5bf803b0426089438886c127e20de299dd33b16ff1324265805900b62dfa99dcbfb27f24cec6cb83d11b8d4cee1e2803b098e132c1dd93a9077a371c2798dad003e14548d2933b1af61de40f893fb88ba4c529fccbfb27f6365c9d28cdd01324d1c6ab84471b5a0d349fc53fb97f60d2c04d93471aae4fe69fc93f127ed4fe601d82130d9e1c6469381f0a7ef113462251738a3245cc95e53f583824a1e08a9286a7e3048c09093f0a7e716d42d993f199ee265c6d653ef8b6610ea9f6c3e5009a03524bcc50f12f136766ce8224a7d7065c10581c6a7d3039493445e98c0611aa2efc5e90bbe14129f3c33b0b2a1a728a9c2a722a54f2e02293caa7cb4c2c25944998c8614141db8498a37b4bc401f812123794f8e2e185c5162144be0ce864b061d207e40f875f0685126e89793bc877310f488892b308da1a2c30581e5223214141dc849a87670ecc24946438c86191c28253e1887a2cb29efc70b06ed4f7638d87aaa7b710f458e53d9898612fc0508559075d4f5e26184bf098212f45a7837f16894f5614280d8a76b4f049da84b0a71b1ae49c653d3815245729e8c0a901ad4f3e0d080d8a77b130c25f93bca79b16cc25f84c1086912c625f84bd09614f2e054802ca793029c01644b18cb212c29e3c4c1097a05e423f93b90f261e8a9e2c70b27714f0e3d38774a783130c25f854d074d331e26184c1198d4efe3d3847ea77b026c1d453bb835612ca9dcc4bf0982048c21b53b787524ed68a587b6825f04bc01653ab8ede4c520c5c05b06ed027e391809f04ae062c36053a78b7e0a3a9d0c6210a8d4e7e2a683aca73b00c4042536d81d64db27e3c2071f8d4d960599364a60b01dc9825395865219ba121c01b004e035a037c06f04854c1629a838ea53b0d5422091e69eeb0c1c94e4f678a324c122e5cf7b1ece0f1c7ba45c98b96172434e5393829605448f351bf81d646fa902c20324094e363018622a7134d8c75091baa40b4814082538184120712045c46700ea0e42044c08b000202223dac3d70f694dfe298869ca6fb086c13f5379a39e09fa9b9c20323c1262e22c898b08a14dbe10183428e53160c2d1872904e54db62c292e925ae09ca995c4c3066a16149958272a6cf4814081413f807e04fa9a9c58123c105262c08148a6a3171c14e534f8bca19ba9a6c5f30cdd4d262f28966a65b495c97492d78f1e1cba911c00903e105263579223067d050e0a480050285332e109805919960882917c03306bd489e28d92d6919b07f446646078c0e489a8a3c609228d460e302918296bf0b945af51118c0e44426d3c585245d33f601b8b8094d3183c6d34433869a10ca2a8c4c30aa129965348a6519f9184e3098b309293156c1dd4309945625244d1419f815e0c24099819ea63b079424b530fa2c612c4985c7b90ecd474e35691d30b4543368668842a5e70a4c8e051e1a41643368f090cc859f0284167471f8e3e0882040c03501014b862879104a5af144c2868fd0a597143c28a851b21b14b062da85daa57b16cc2ed494585c6251295dc05922613fee02d80591ff54ae601f8e0099c7145411245f18be2147a3d7c3310f5d26e66718a289237246c4dc497585ce25d293fca15124d478e35791e32419338e4d0831714352a661728a9899bf285466f8936955f294c23d892a943b07fc1738842937349fc4dc4949862e28722dec5bd155e0b9c4a4489999c624a2420c8411131210e3578344908321041738842859317ec164529782f23cfa88dc5290bfd260e176880302d2) (ReplayFast.packedGroup 6 0x21dc27e84f709de1404425834f06a60d5442e844f08a222bc45585f3055e0ac415482e7115a0c7482e905f2062418c7cb8c0320c10076457801c80470624558401d91620d3c1aa884f003a17cc227401d90ee007423c88a51172218c20c841b116e20cc91d840f114d007643b802b004600a400e8855106a211420c841b10a220bc91d840f0df9214e45988af10a522ce28084ef09fa13dc425847b115e22aa427c84f08f222ca429c47508ee214a434c31d10d1339e18e917a8ff3160c3fc4cdf817e2612660c1f9031206d2331c6310d4a198a601c0430a360f1c6608c0299bb181416b4735824e0bdc1488735048133460ca830a839b00d428a81cd044921b614982d705aa1a2c436422f8c0a08ba665c0f9050d32fe2959292997312743c548b5840a040a432c20510c34a94269485f90be218443248b1869e0d540a9845090c3218445a48af869e0d542f6844e90c31284458485f90be129c25688ae90bf218424f885e99631af48fe4cad8c0644e2653c1e503ba071a361c0f70d85322e2b691d298df32fc68c4c479b9e0f5c5ff4c458a62180c65c44e587c21392557caaf149d02b605580ad0ac530d696592271f7a14247dd4c298d0611ba5fdcd0f12692f860b1846e84c30994130855f061d2f0e10e806d06a201149e44baf8136030a5c9c50d0a52329a5bfcfa30c323e9a0b7c1a5023e051a08ec16f023a33ea3cdc2f70f36095a354c04107aa1aa48b14b698c0611ba5b3d1f702852d6630790ac94af295c5c64a1982fe34023e9d37126290db61eb836d07b240f23b8c01f002e4cf220fc421050a107a2e9c0b30ac209922b2d3bf0ee90fe605683f907790db61ec905314320db41ec8f390a1211342249055209e004622e8527069218642d98771002200341bd87750ede44a43fa87dd0fa615942e94a1987a20f641e28b6720924114272cd5307ee0dbc00a801716b20e3a1b6c3c507b20f441b6801709ca2d9c5bf836e8ee316cc293851108ba186421c87950f2644d4402936a89cb0db400b83d9078a1dc482a851d088e0dbc5c984e5209d1dc61ec85111f22414c3e685270e2e1c4c3fa91350c3228621b6c3d107b20db42798bc316d2111c824905502f21dc4822805b1f2214445d74771872a2f843b84b6996d20f648274b6997860db427584f307a20f641e284e506de00540419045071e0fdc824408382f2048c1a68039010513960bc8123069a00e41ca90450107016c22e8b6909ca13841bd87790df21b7400981410172020a5b4c179024600e402d845d08722da43ce4be1802a0fdc1c74bc3878a0f641b684eb17274eb4719436d87b20f141b693ad1c660f141ec83d11726412482783bf088e41541fb8511208a05e402d8f91175f1f340408719017e1bdc0a14b9386da0f441ec83c5024641241e083bf275a120c1f583f71c664114221c05b08ba4f7c21b436d87b2147482a834f06da13c4221802d00a60d941e883d9078a3e443e687110ede41248298b7f188e0efa5bfd0491aa64112221c51d07a20f641e2811b08860f441ec83c520923e4482a904f078216cc3e684831869110e22183c120912da637c86dd028202fc0414b67872a4112563c3eb268528669b485dc940f039c0fc832f0986210c9c8875d24661d6c3fd875d0f1e1bac3578203258e1604073850907e6040c2a680b90aee44ac9cf49f3862e48324cac2e1219925062f286669127026c0d783cf018d21d699088718e461c448ff466d899249720e7ca9f132904be28d866c820f011c09741018202073c083486d83ca0c3a434c6a50312129c551484981ce4bea423c0e725120fd241dc317241a061c95548158c8a46c23a4c5e70c511bf6424884700591b1609393a68c6f143c11142f999be49fa14ac51b0a1e41ca146c5130a1a145c882428ba56e29ea124ca2b14a60b9c4954233843a4df2117c6b905e218aa116c29505a905d693581c2824b1b1411940e990e231bc5b3802f065a0ce419d881519ce08b44f88a0901d22f8451393290272334417b82f904da34ac15881c11aca266c28c85b503f2088c0d887110dfa1ccc3698125051d03a6637803b04421c4489180e9001a08b401782350a523562074c7110e6631bc01d9285067208b4504886d067627c440a8ce710e200bc10a8b67065a0a3c66586c10492137427086370b722e4c03280e900c235946a0824b1a1235641178cd105ee05d469582b1185108be388914b066e0cec8e782631a8e357c27991bb07d60e6465841758e2644d438b874505f209bc11789410a7e05d435787da845f1aac6118821027e069c383422d902a339c4388c6f16ce00bc196833b05160afc684822f1a560aac1568c29144e359401f92850f9a1c44116828d069621a46a38bc319a20bcc17c82fb04de09b441d889303fe1aac682428d98de00bc665824b172508b60178215067621d44fa822d0d8108be438828d051631bc19b833b05ee33448e7932904c6351c6af8be10a920d2c3a4851523fe00ec90887110e360c6411789f4902b21c4637802f042a0cdc19c833b266a20246a6803b069a205461482a1054a345c1548d091a5616b427d8d6504c614641108cd10e221c5c3fa89f3140e4c0c4fa4a0786320b8c2ea49f38672282418c85d51846248a40ac339066e4cd46a6834d18de202401d9285005e048c6658b930496))) (q (q (ReplayFast.packedGroup 6 0x14b60198d1e820f14b49bf401d803a041a2efc01d0bbd21ae00e93ca8933007424c4643803a190a1dcc01d077105d600e817490cf0074935484f803a4e4a41ec01d24611d2e00e89828e5f007493e458f803a163a384c01d222d1c1600e91ca8d6b007493d4673803a463a31fc01d223100b600e802c8a0b0074282463989c620aa2fcc03f13e5140e301938289f31a8493644f784060d12272c6a51149124618e884e868318fc33342fb8a1e2fb2161c2070e1108b605493ec82c3058411641fb864e4bca0e4c39509c9067600e826b0466479a0c7c4a70e09033e1708340818303040c781c925ce065c067802709fe100c1e180c1033a072c931866e8393220427f819d0182063c10481fb03910946820836d1d7d07ee08a818e83930f140e581c9221e49dc412418f90ce20c44398251097e063c101823301ca0cd410f821b03f620e444886ab05ce0d143ae81d902b2056c4358b59110909460ce88b70d6a461c443421d8d5a13da0fdc19d043e179c17982b481832164128883104a207ec10f821d033a470443988af03f2087c10e819d238221bc0c38417110208cc142888f05861abc90588870eba18e4252875309222a8c5d480c127124892128c21f043a06748e0886f09f221cc1288189097e08cc0fb80e5066a140c36981d905f61d54397874b10d64dbc19e917f0ce60afc40c4503843e086c281886b16b222140ad88388a07056441c44f983f60674161888685f708cc0728335043e086c369875526de0cf435582df19ba2242161c6b7230d0946128831710e5094610f821d033a4704457889a83f707ec10f821d033a470445841fb911621640fd821f043a06748e0886f030e261c128821f043a06748e0886f1f1a0bec119821b1f0e09b413782c310d621cc16ec4bd04660cd410f821b0d62480c3ae875503b20b743eb42c3846609b413784bd066a0b0a128c88b10b207ec10f821d033a47044378187130e094427c885910e608cc9018755232246fc44184fd0806220227cc4bd04660cd428184f109fe13e413685f910d621cc901875d03b2056441e45f9846609b410f821b16b2221425e8233066a140c27884ff09f221cc901875d03b2056c41e4251911621640fd821f043a06748e0886f030e261c1198251004e006c41880d3116e166c57785f91d7a02fc462903a8bf308cc137883101ca12f419a82fb0bf221ac161c2c30d6221ca2fcc4bd04660cd410f821b16b2221443986b1240622cc3aa85f911212bbe2cd801b004e034c418885904363ab405f88c51fdd27ce2da8f66930f222c433821f043a06748e08233130e0a144398859111e22bc4f984fd0eaa22048c892570806220a4c3c21f043a06748e0823310e6216441888af030e039490192070ea922de119887b84d60a1a433c21f043a06748e0886e90a31a9460d42c78eaa46443ae833501ca080c40c82c703b10676119821f10e62254433885110b207e45cb875d0eae1c0c3c7880b10f60acc15a81390b9e213c443819d10de061c8f281b1095e12b405b8881111611341f483ff073e4ba4441487b972e1d543ae81f90d4a08cc281821f09e213fc27c821d05da0bcc4358839112205642fd847b111621ec2028883098616145ea92ff03060c2c4374851912a219c43988b710a20bcc41c889108f6222c105894690a3087c42848b7916e21bc10f8183032e221c25f88510c661a9416f833f0eaa1d1c17f82df04660cd417682f310d620e444885fb068209bc3eb48b7843e0874668486790e6087c10e8867063a0c2c0ca88589167087c10d82f119b9219e45b88728bef0f3472f42dd8bee0b722fcc5f90fad20062df8aef158908ce400888b10ce0a04119486386c60fa2119c873130e219c43188010506109c212883110ce218c4418233016e081c45992030eba1bac3c7915b07ea01ec1b88363073922ce4338315251a22ca119c58101ce081c35688671092040c18a86e90dd608cc3ad87ff10de46042d288a505be188444a889124c24b6a558c5f32729261e4338283111d0b0e17d82c3058a1f6a45cc0e7240922de18c886e91670c5411988b190e622be42c831710dd22b610188429003200420788ab8a0613c427f84f910f508ce10f821d06160c340f3868d04652006433888105062002453c1ed04fd21de101935290030a0427f8863004e0efc1218801111e21dc938883110b2218c05f81f71106221c2c080e7074249d243bc6b70c7e209424984470ccd2006447887710c620c4441889501ce1a8496387ff10021e3c3af921b0742221c0ce886f10e6229618c936e90ef15b444a486381ee165c119485f86de209242ec15323dd2156200828690a71054143485182a60aca427c4a70cc513f6255917a833b067427e484b8b2209fa422c20b03892106226844921f920d62f2868b12cd20ce0549228905f2c5c4e384a716191d0e294850f0a851bf602086fc8c03180429b46fda7360d7a376c6a5247e0cfa325c4ad105114060fd81f903ee23ba27ec21f043a192c18940ff83f612ac05f80fe89ef081437644ef8ec248d440c43558e861c4a1a9c6bb0c550d464c390b121420f1c85c434f83fe210a015d149224900a6192928e803b0d3c1a8835306aa0074239913908da32b4341868b03ba135c249844f08a222c42f982af10be21048388c3b1f4100764588853003a) (ReplayFast.packedGroup 6 0x325a217ccfb054e2c5220eccfb0286048c20e43ed88ba1b343859306843304840d587a083d72c5c440896c83c70bdc4004009848a0022068c1ab0d5100260048c5907da078c5ab8c790a56034400883c503d631cc0f8850d06b21d8c3b786cd190a112c60a80410432184464f421996ae31e400883c50a1a0d643b1876f0d9a321458480250236112c60a9179098a3bcc37e81a11832141a0f5c00907da078c5ab8c7901a2111c642845d002213242638b0507c21cda0f1c00918b20fb406884c50992131c5be805903c631cc2268447182a3214091803302f2496c2f2894f0342021c378814083c700245be8c5907da07c400883c5099e295c95f92de801307c4068842f00120fb409c8011098a13240f181eb24b6179410c83e7038910be004813907da204c228899718764afc3d9400981a20fb4004861106f31314264925a80131c342268379001200441e284c5098e1d0c27887e50ed608f45f281c1043217942178b0e9027133c3d846f58a1a348a278c1f100220f1428787430fca1f843b587ed047a34bc6b18011078a197c3c186cf09e10fb640981f100220d8c06882af05461c3437a8011078a31cc63283ed0a1a0d6402091b8905f01045b34813855a03423d9cc7317a633aa37ac4c900220d8c263898b0236034415687b3185a34bc01f81ad028e1bd438b82250a2a358a3d9c011078a4d1a366c45d22f1086626284c7105e0864250849f13951a3e9cf800f27dd14be28c92c089e3352c9d28cd4874b16cc2da888f1909034600881f1107e14bc06883a5027200fc1f38011078a115c4cb92f5044a35a46b18ceb0e2e19642da86cc874b07c4068852f107e1c341d284f1055634fa278c1f1107e14bc06883a50e1a00441558d3b09e20f9c69744f18cb200441e284f0874b0c541d2801107ce00441e2868f25ea35a2347c011078a4bd46b185db84461c5c38a87f50fda0d1e2ed84e323510346068852f042a07c441f84cf00220f1464e881318e60d1c3d9870d11621a3c0e08c6d0cba325c8ec8c5f274a31fc2a687d10ec60d62347c1f10a5e204c3d9870d11063274452868f0d0e0c5433588ae916316b42d98d5d190922be2278c6d0d1e13140f584c7132e3574632830f09f625344be82f718bd229632e8883855631b23d9cc73193a20fc00883c50272115c44189970ec61db43b48c650e661be43fa81210b6a1ecc14885db03420fb417a933090270f9c008452f8a5e00441b18687098a132434a862324b514be0f8883f102622945f28379035604e422b87a1132e14ba452c81303e220fc00883c525e9204e64e8c73179a0de409c881308ae223e4cb8c64874b19741d248838a1a01048b1488188ee2c2a429c0590a591cd62df87348f6300fc2ff477d8a2e47b45c8472ba2fe1cac8df473798fe1214642473191f6127c47b469b95a6127c56d40118022131c39887370d36004423b93a28e6f1314527473180221314264868f0d0e250436c469b923225ca34cc53d13ae127c4e8453d894212b459944cb822a4d7220ec1ad1a610dce1b984588023004420e44218db614b2008c4c7099600441dd441d883a13142658b430e61107626284c70996166c3be83bb083a07c43988da1022a1ec42848421072a0e6c6b78ba300b607c426785410fba1f943b786db27f614b44298d92883b107426584c70efa0eec26287370e6114be0908cea883b0f343be83c71ac60e546c3839b1776107400981f1099e166c34d86990d1e1a1c34a853d0a6e14bc6ef8c9710e7186442fc0350bfd14f60f88c97099e14f42d683650a09214e224870c8a7b0d2c109850f0a8214f43ee4015802a4d62313c05b0c4d20fe285850f193920c64cb8cea8efb1a6434780110ac61cc43be87b11b420f1c6b147b187a60f346a5477d809a13ac749841d19751cc63988c09079e3682398c3d9079a2fc2008c4eb09e6131c26593a9232e0ef400f91a50e621df41ec8beb181e2fd4288801103e11df660483790ec304e422947318efa078c0f5844d038a1cc46278db71812361c22e81ab0f611cc60f581e3038a131426483d917d62f1c5fa93ad08ba2dcc3b087308efb1df46b183d917c91df61e983d518111d8648a87b08ebf17948ee46ed895220a2369c2ad22a5189e22e8179024611fc3d1876f0f26363a015c02b2629151e3ee912489ff0a7414f938489e318641ac87690eca1fd489a913288bf0bcc48b42dd895245ea163c6030c4d090e31884a70dd9004e45b8013080e22aa108c56d219905162538144831b12ac66f415b887a11b2009c2330026166c43d407582b2056c2a3401380ea20c4439888b110608cc06083150d62306c901875d0dd61d84018875523221e3c8bd858525d2369c92b91bf079e026c00984870485004e02d834b01820c54901875f0eaa1ac410284bd0466039419a82111042117c8bc87790ee6004c3bf8ca9031a1b4c16e82c702e220fa121d2e91b4e495c8df8ca90f0a1df436e91291a0211dc8bc407580ea13fc01383bf048613c400d888f1102106442f4075846609ac429407180ea01c244dc6ad241d224605f9170902f179435983408a5f08ac911852e886710cc6d74777887a1ddc9504145831246846ba88168003000400681448877048c21d48858d261a14312486f89ae0774950456f8952322a2a3c56f197d15162a384d90a89)) (q (ReplayFast.packedGroup 6 0x175e2ee84dd0bad1bc63788142956b055457549d193a23b52535c3f501ce492a2aec4770aba15b4535455d8aba29d24ddc9bb156a0c6c5784ae7835622c24c4c50f0a5226220cec19d109519ce4b8867295bf2b7c5438ae70f162ad2627c519220930e66168ee5035a3a124ddc9b3137530b60d781a91ec512360c4848c983718a422385e8983317b422c4133837e06ec0f94131826204ca60ad0a12146196484e4c0f832e4e022aec47714cd0eee1dd855b8ab615725c8cb9116cd302651e892908f22912602cbdb07ae34925fdc67924812dce5b98a2897ef077c1fd4baf85fa45e2556c2bb155a0ada5c8c3630b1127564ea8b989497196c8ba4a2f94a624ac23c8a4a93ab44bc9864995967a2b6418e89d490072fec53d47b583fe200a0bac0c102e9047e01c811e8e971454367453d895614f2322c03d0f69183e307874a876719145fb40918c8e0eca047c08f011a0244009802c824b085409248038b06265204fc217013d1c2640187088f6314a43d849b7975e28d24adcb91145d25468888a64927b2b6c25689b6907b200c41e45bd92b625444ae893d19722562172c5bd05c9300e1e49082826704cc0f94bf785360c325fac0e917e32fc41e983d518092fc66e183d717ed2fae1e8908297cb18fc2374bd997b237b41e48df297b30f5c1e58e6a937b12a425589bc8cc31a8c3304bd3926629dc1738a308cdb19b42644925924a249a5ddc927126624945dd4ba3974628c25e6c2b7064e0a72058c0b107792df65be8926978f2d945b34bbb97523f1a5d7c9af063a29fa487c317121d2ea649c84a91255249649c831912492e8e86a8a789723269c18e8a6a8297052c0a8802c96fb24e418e890c96e7291c18e89a096cf24a452084771479146e433851a96b33b541ec909295932b245224b578376044a5a1d195104916264958a4b08ee293a2c3c5890b0d2c5e075932a962b0ae4956829c953b14143058a9c8c4b07043124b0f87ca4632585c0431725189615286248a370664195435d8a360d72584c3630db12a7e66283d12215295e0bd817f1bf1275e52b89d686270c4c3228a9e95df02a41fd4aad85260caa267c3370992133c5564aeb829e00b24cbc61b204105ae0df816a8b0f161c4cb462586260caa2efc1791c910bbe17785df0c4904de09b802c955b1914282466d8cda182c2824a9d870614da172ca9d05ca2baa551c20111812a7e3248504950705fc0bd8e0894af3ba40bd8de093d33b4c76583cd1d9d275e7748de693a3186476846098c1a18242824461809a11824e5c26b046616542c889978bbe46da0b5d35d01ae05ac33b455d8aba1322182c26b04660cec133863f060a07ca172c2e512b9260e0bf898293232644310861d217d24fe54182e1127d1cbe3979066932341a430c90648ce714dc339498d9e5605dc8074987814a034a1f7c5b50c320fba4c1c17b1bfd25b694b8e3a8e5f1cbc85e494f83ce077c0e346fd82f248bc37e876d001a1b74296494d809a0f9c65d494b87ce3a4a4a0c67701ad04b6096802c8227044c08481f2923b247475385091d49247628785151e0124663398666922b111c23648b791621c62321c643092522c601c86f70dc6328a457d335056d073e54f894b039d229656f82e11559228e84581ab1d99223e8d184389107452c3c9939f001e10da41fc03b22aa20fa440c63f08d920fe01d8bae90634f0c23e48138f4e11f23eac54d11891a3e2a68d50878715741e144db8cbe136a273c5110a9a0d2c24285b30faa139c3bf87990d1d200674b8fa103563c220ccc19b033200b21d9c43d07651f8e38287b3833a09fa3bec2770ba51cbe7ae90a91cb21cbc36b871305f63eca397c05b0e5d1cde28591208e5f05dc01980868e1b145c8fc470b837207ca057c0af03e51ad65218a390d5315b4523469d85da1cba34cc3bf077a157424b462b8c0618aa34ac69502fe05e478446959c2205ec6fb40718a2a088a004c00900e1041e00481068d0f00249f34677801249122e4c0090b9101be004806e8bb3002435a44f1801245da267c00922f91326004869c83e700240f944c78ac202cc1f083be87df142c1f785d8898b27a434c4457807600e4784411f823e068c0a3442f8a1a0d7a20ec52b0fa10e96389913515350de62df829086e7048498841f1806a4b248cc801080bf0f5c9a34011806a450a004c05f083a0dcc22681f1001200441e2842f06e6488c20e844d03e2188415884f1074a31ca1b9c00903e2228c00883c508ae0de46348d291a1a0dcc2d6877c88af00240f888a3107e133c1bc83730b5a150c0f8883f00220f143f287e30ed61fd41ac8c391ad1107622b870d02f6107222bc1f1001200441e28379085f343428692f518d1107620e870d08ae131426385f323d5107622b81f10992143c5f693110e32046c37b8b09085e107222bc1f10992143c00883c506f219dc09c8bd308ae4bd441846778e1a07c4264867706f21a5400486870c4a143c00883c5098a131c97a8d690c36054c48e898d0942264233bc37903e21324287800900220f146868d2900862e443b6871b0ced13261d28c7306f300441b18378874b07c42868011078a0d640048c690eca44d40f88bd9001231a43b487f503e2488c64e861b074a13221bcc37900121a1c34a862a859b452c3c982cc8a0f00d48b944c99352) (ReplayFast.packedGroup 6 0xee4557878b0b7a12ac453478b93fe296c53684a50f16288228dc83908f6222a076c3151b422abc28d8c0f0ff2277407647f9846622543fc88868a37299418a82851bbe0a1407c8453087a074c6e6851b1bdb11ec8cf40ed81da07ca6f0c1150836105c93c86830d6e0c541428c0908e227744dc4ddf940628d45298a7b135e0a2c9124dcd850a24ac4868931127224d490a892c9b8f28ec35a81491451370e4e489c308f2244a6e0d19b146515762ae919e93d7279c4f54db7895612924dcc6b5137136be9a08a368ce7199c8ee867287870f0c1f44dad9bca0db471b43c386820f0c3334da1850a200a5ecc47b14f5086e14280f90d6a2dcc10d8fb29373268452189f7244a28a2335c9b916e6190433543918d6e49e2083c10707212a1e5ec8a8696c314545b04d9781364e7a6c7d0f91df20f6487d421b9cb242f46d990a880ef086c03b802c9a6300d46938b408a3739c47e690e31b6643fa076c0ed0a351c7652189a1145227dc5b986b524490ece38e83b299df0f4c9a34cbd99de387263cc3b507d1232609088c88ebf1d7c9a44a9f953e32f2632c5172761313e6278ee71e020f4c77d4c4f989e43641ea90fe989f0f641eb90d297eb423c7a581ab1da124f6285893c96c3191c7e885111fa5191e287850b0a123f52252ca6d094a293a0f1c54f03c5099e96e91cf04ce191c24943b3876614125a1ca35135e294c27e8a76968308946718c4e95db048464849e7899a279c30949e585862792477c2c315da07f44774a4d94aa268c515814514992bb616189e512b914f629e8aec966f07f46984ae998ca0bcc2d5841908220364203824b073a25145578a65104a2fd41aa4ae59e4a0f5c73e45f79cc617dc72e4aa387a60f247b84a879cc639741e88dea93db00942208be48d3714341ac44c58d3612a426249e5840a2a8a4acc8d1119e236446e88df1972235a4a2c451055e113a343c0e501d62362306c60d0d0d22ee45d8910921725144ac4909897a13042618b40920f4a6c5438b3c90ff188464f413790ce04da29ecae509462b52262c69b093a2ba20e9c53d098a274c4f684a313c903fe07f81d310fd1cc63988907121623e2398c9090e61242e251890a950f4a6c4f784ab16c10fb681b90b5214a0fb47f5490989521274484494f816a11b2452c6db001a021a44ec50f113a150a0ddc3c503750bbe45982ee89cf0f34273486b950e22922edc65b0bb5182e877886a838703040e1453d8a7a2cda182c60b129d03c60788c78825b087c0964265860a09920ddc1bb16850bbe30282ee8bb714442ed4b099612496a54ec43f15392a666c78938914f11ec4864297852e182416d8705114d2a1e1738a98927f24fc54340b583ca07b405a4d939b0e06bc0d68e808fc70a6c3f14d8f94fe11ec53c4d8d848a31a41434d879e7e418c0d58ec4962b34bc14344a5894a26aa0c8c191162919ae35b866a9af701ec8a64d75846e0a1a697c23714d12d6e3418d2e93d727ac2528b5a9917322c7cb49e7895612744f34d6f8d0637026b4d0930c32423a2ccc59908d52cde92c8b36929f0e0c23540d5929e03526b2c42b0289358e0bc86f09a7f0e545b2428d9a7e0a347df4125813604926afc5b51ab135763dd84b89ab34cfc111486b80264d54435484f889e213c2224cd79ea205e47264b5d80b644c49ce86d589b2335c36a4009837a002259bcb37094a2d72427d18b08b105f60be80e88387213c0e146f18de2021a6abc67923a5354e72f8c3b1c31354630c8e1e937b00dc0208df6927b18642ea41e7a43244b465a41df937a24f20e1c1e703be070a56fcfb10c323ed22dec82915be11ec2de40b5816a18fa6a6c6192235352e2948d9c9a8f186469b4d4183523bea69fc28d23390c367da93472145076e186830b0d02076c26b4d3b9f5e4d1c84e4d338d0634ca575c0c107660c2c3828aea8fc70a643f14d338d161a4c3364d31866a4fa2697c68b0d261a5c3364d2b9f5e3c2c0d58e989a5348048df4a1f94c228b418c8a1e9a4b46d473183d91bd5348e46f80bf1355347e30e86211e0502be05580ae9a3328a450d8319148d05ae06c80d7003e05aa687c939231228da686c90d05c2266a684ca2b05c22832682c3e3106533ee74f90990cba424267bccf7126527ee8ad89fb020933de51882e1142133ae89f892881eb059c07a4cdf971e2ef432d8bb699bb0f5c72f4aef81462bba66ace3d0792390207ac0f52501334646988e305ce22f24ddc9bb19a20f541eb909099a33b4c1e98ece998b267c05f88d2966b3b6c76b90a107b242724bacad512ea2cd2267c537099d325e45a92cd13f5300e6628c9707a6300a004c14d037200240164cc5a0ea42441e39086995b00dc0218e1097c311ec4ab4bcd979a0aea14ec29d266a2f82651c4a1105132761e98fa0992f41c41e6906c937741d483883d91d8d26ce6c682248c9b26cc4dd43bba10a18648444355887a11941dd42eb85d60d54112455f8abe19321c5d3050715322e61d905c990b165c2124c7f8a9e231203cc38500f131e612e827e98e7165c36180f726f131b60e080d8954b182416d438b94d20e2c552853105b5037e9af80df0e6d31a62cb80f704fd31960a9845898bf0f8c06b419d84b6067216bc60905ad316608a894c95e307045504aeb83ce09fa409c131053917763b486191025))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416c28a86d50e2a1fb42a99047039241342a685fd0b3617042b945fd8aa6411c0e4904d0daa1c443928ec3022a0f9c0268cbb201a416c1ca914b08460fac16785c1879a41522a9c6d50e221dbc2a989a51e79154e2a98fd90daa019438c86db0b8214b471c45c18aa63f6436a8711224632fc1a487251d86416429483e7022a3e5482d85150e2a1fb48a582131a0633fc1cd90550e5641342a683cd0f0645943e886510d42166c2ce85fd0fb2108c2e083eb27651cae1f393d28e4b3e5482d85150daa1c543f687190dc61c448a591230ede154c7ec803b06da268c3928e39073633cc82681c9208e360413589a51e7a41540d593230e5526962a98fd908921b3482849a3a0b60db47ca85150daa1c543f6871122960f84826905501361e0c42c84a7273d1cae2e9900c8e4b3e5436a871122961cac01d87190dc61c543f6905b0a2a33cc82681c90e491cae7ca83950e4b411c4d890588dab416431b8f948aaf117402d91310daa02122a9d059135609dc806826b1f2a340c67f850f048a40d43928ec3134e459c38887130e4644d44d2825509be155c2a989b28e4b26ac1238e39048a40d414087251e7a08ac39582b48e4b3e540bb82fb0e4a1c640d0876b01b20f145c689a29367150c2a086a70c2a499a4d8cd270e221dbc4bc89ad08f24c521d2c50f074a349a4d7c50f074a2fb24d6c50f00b622524d5c2471c72091481a90591f2a349c38991351356166c6658f9520b2349c38c86db02fe02224d5d0591f2a143c9d047259f2a1c94693472b8096070418a8f951a4e1c44391914b022a034c29980d9015240341e2904d19520b3c408872b0481269613582771349269e04d8099209a1df480649a5971640324d1c3e720851c967c581428dc347fc462871309be35f2367c3e51d250c6e04c87250dc21fb498f80c706361b3a4d0c3e301b1267e1e09082933b0fdc1ce48b5820622d4477499b80b222524ccc515136509fe11d827e8b97172c5518f63079a3d824c6c4c1097e2c8a486c239050d232e143827b84f6093242dd36507fe4c32094d30b22c5044e094811290b300ec99c916690af146499f8224906b465c05881c48403160410047cf96fe188430e8fd28d2726347134613835e05722f2c9eb0c25054608b802280a30544028458798e60a1a2bdc4af095629e21a9c28515d10576486815d06a5151e1b8846a85b321b416c8649047e1a04177415d82ba279a27bc6bb24f105760ae89a708f20d4e4d782f3122e26ba0aec587135a26842bd89af02ba1aec30183530676132441a89b10836232c20289a503fa267c8c18d0d0422103c4d143538b0e26b42bd89af1342106c4658405134a160407384c303fa180c42d8999066a267c357835305be0bc427b92a911724e44866899b0eba01f403f85090a9e05643c781d907ea027c2a3459987162d922c3c419134115ee4d0857b083226b22bdc99f134210144d2857b1346160410089b88af7103c4d042118b0208420aec15d1341080607381fd0b3105762c389ad040224340ae8405134a15ec207841b1346232c0fe80e7133e16661738a1d219a1d74375878f19ca040a2c3c90d08320572100c859135e161c4d689af121a057420d88cb03fa1a4c1a982df0af6103c9a489a3136215b4866899e82bb26ac4f389f1135e272c10089ad135e26842f288cb08ee269c4ce89a30d2626640ae91af269229cc048843d0b310576356857b10b6215c3e187c90f9e464437487fb0b4a057498049f193ce26bc42c858693cf11ec4d549b98836232a4cec57b0d2615bc9a489b08bcb0a144d682010af611ec4d789a1236e17944d884130ade268a0aec509040212f419a80e5103246cc45a810500b214a42a780310132150c3ee91230d82027c94f815d0e0d259e604841b14c925562a782568fd300f43f4925092a314646ac4945941e4ba44f849138be60d02453c39f23e521be21e886f09ae1a2c7e44895806a4b8a445c06d2531221e1c384708de300cc37848398cb2175c4ce8782900743244e447f9a39e0fa23d7c36700a11c766d392d724ad0d5604291d52249008e179802301db104c20b8ac8804703b40a980ed00460aac33740238e3a0a0412280ed022a3ee40aa828508361afc20482ab05420bb416f8aaf14ca200c011839d104a0d544a2402394ca2abc48d80c1072a11241dc81d300462df41f6471d81da0aac3378281050a1c723c5c913063a2552335cc3b0bed16f62c191e08a37254c73241499c3605e478a410b909a3822076c10b01da0bcc28d8ac8821705243378281022a052420b841b039619ac085414981da052428dc39508b105260a4821b85e62b220c8d1dd12cd052608c81150502103420b841b062a0b7c14282ed05e60644956832924f24e0434f8197029228e46e3821a829328d45298a7b14be0a2c0a4421b9402284c52e8a2314fa29bc2fd858509461eba0c8d23d062a042e14289b881db0bcc076811502320a0416f82ed021603041428a6510062544564839d1f720d9c0c8841308120ee448d8aaf0046243449389331b6e20a2011c02308f628d44f388288047296c50889ff135629b42c080eb06660564011410b8232045420b841b251a48f410d40ed8502091417984591bc203b42098ac881db042c08a81191bc22b24204831505be29947dc836701da0ca41938b430a36) (ReplayFast.packedGroup 6 0x2296530936d1409064657d819115f1185e2b883d90256072487045718ae23a920f1c51503c515c609585711d1a07247778617089a3c0c28a84491df63be432c85b3257a201440787930e3610e400282248c2f11742248ef88ae300fc09581c91dde14544528f030f9a1c4438b87150ede1fd43f68efb0cb23bdc2eb84e309c216c42d7861d0c2e15c476881c91dde2ff4600914f0b024c9c1258df0914b0f1428e84471df6363c9d6812308ba37c40bc8627093a12ac21b9375028120b601f87cd2622229438c412b82560f341e490d307a23bec1e2898f12f239bc09583cd078a0f24869898f11660f4477d8115006a11348808515089243e411285b30e2e1fd44168c6d216d263e09583cd1ef2263c0bc817b1cde092c847498f82560f347bc812b079a22cc1e88efb078a145408a803f044a1c6437b93cf02850206988800d010122ce09583cd1f95141e09085b5131d04ae0958ef507b243b2095c50721960f4c87641138256044c9aa4507878a22cc7b98fc5089243ac876844d21ea141c734897982220e6c477c1532695141e32c850691673f141e2870b21da068401f88ef21ea14749778447275a0e548758e6921be048c0bc88b291df00fc32c87cd0e221c6438b876f0dee1fd40a381431dee175c006817909c211e4734837b0222188c86f48b38c4e11740a0849d26ea10da385c11526ad1a7614292b48bf722cc34e4027804e17ea347c5150d1d006600c89ec8b231adc1a0429791de13344f240f18b2203c2069c04b01a606f40f4870a843f087c14b47e3843e1f8a004c04b0011230628c8d5e8d3b181434e47d583ea07dc0fc88c08a63364c6c38ecf03523d221c7c46f08da14c41c746698cd21abc3528b3a8cd32b5c3508ada8ca3471488e8562898b3e0c0358f691e321f542628f8300d63da47c086511c16043c022824b048e3d3c79385290cd221fa328cf811e32194413ac2750ed919467c0806b10363da2262c06b1ed2010c78c43ad822a13b2035c4c51c1601ac74883ad07ce27c2312c1110c47012432843ad898a1894705406b898a382c78c8f810a1e01ac1cd8f8323fe1c443b7914b075a188c7bb8f6f07c2045c21183eb0e7a25e21d6cf191f0647fc388914b1f02143c1d6468f87a2026c8ff868f0a9a0f4442c84a7242520266108784898b3e0c7c08809098a3d3a404cf8110123a4478c85090062349c388914b0c463dbc43dc62102fe475a404cf811e320134035811509da25347bb8f311a4e1c44391887b1021131612284c48fab017c748406b8faa3c647b482831f0601ac79885d31eee12961e4934680d71f540358e0b1e323da47c1859b0a9e12940e647d590123a443ea8f311f06166c14185d31eee0f442a688c51e3120263ea8f31050a25323eacf811f06153c0358e0b0b361f547488f19039a0e941e889e71edd1f5678c8285009a13b47bb8f830a9e01ac705859b039a0f347be406b8c4a280478c8f810faa01ac793806d1ede149c029850f0b363e0c4048e91007623146ce854f0a9a09ac50748098faa01b47b78809050a0f9c00a47d58c4a1f547b788091f0601241428a011e32166c14185a90b56282474888c50a9e1534507cf310ba63dda504c3e701ae036457791fd083d1f5614287d51d22189446347d58c4a3c642cd8a0114123da40e48f770faa3e0a504cf191f02166c585897894033e0c5008e9107b23df2500c3c5050a4d6a404cf191ed23e04287859b10122a6a4f3c1c91eed266e0bf889492f3091c79346258c4a0e6c7b448098fca1dac98446259f06045c78c934700be0f141e486248cd30f5c1e48e9109da3dda312ce910c4a3dda326cbc10f09189602293d0898b3c6479384c50c4a3a4461d8f6907ce07247bb8f83069615347488c3b1ed201342948059006a089c3889123046a1c6436d850f1b3a314c042899b01f2056459b8cbb013e3cc2312cf27098a00d411387112296143c7c1862300be3da2311c1c91eee0eb61e8854d0136216490983ad094e3df2262c52900b200d411387110ede01ec7b784c512f211e41bd44a587a63df206ec15d094a36dc06e44ed8152317a129c2f704a507a66b5862303d200bc11580b7049a189468b880909da0f9c9d6462593ce0ad20f4d32913ce1a4434481e90cce1892311c59b0496279c01782ab0c4631ac69b8b8f1402191e01a911a8c471a2434889e70cd21a5c3119329066e191c0a9864c8c8f00bc5048cdf141e14a43238619193215049298d30941f375432d8dce9413282430c8c8d176227ac6e780351331282664c8ddb19c22ef401a854f133128066a38d3c93cf02dc4f349f1821e4d6a049c06d012527ae60b8dce93cf11340be49cb99f641a4831865920cd14f627084dd254d131670589ad1edd040e08184c50a79040e101833d0eba1bac08180e71396279c58f84a31689279e16e849f1639272e5908b49093a2d324dcc3d122ca026c99249b384ee09324d8c199061d26ae0fa81f9124d0cbe199832f1411269e9618742934b0acc22682b48bf7141438280f085c71abc19782e30bf64bdc45649a39a6611aa03ec00d00fa04fa42bc025002e09643d947d983520572015c45d00551cae0d681428e4b00ec42b84e324251b5628c91aa8ca301b41cb80928aa73e542a990430086416c28a92390da917f61f584228b830f4c74e45539f2a)) (q (ReplayFast.packedGroup 6 0xbf41be43a780d63034261864d237501ae1d38d6707ce25e46eb806b007e1b746d28dcb079a20249e046df808a13b21d3c3a71b4a1b760228697822213b21d3c4c3097e15341e483a7185e1e12348c4c315a212f456a840515951a2685e8cc9205519de32c852e86670ccc5598abb15822ae455f8abd067e12fc31885811a2919b65548a9711d22a9c303c8ad24560fd22ecc20326cd169e7fd80868b2710ac247438d8a2a169c112436980260a1c3828b5081e717cc1b48417002649c435b8415081e0ffc337866723ba25c448c8327050e08ec33980f3071a08ec317801306d600643d9824f0b2517261138b4081e7007c7ba80f28b830aac126427f84fe0a1a2cac5150b8109fe2ca827e8b8314447d3459382ba286c521883b1451044e8428fa30d1e4252017c02f02251636017881281df00bc07740af805e02ba2b9c02f1345041e017810682d700bc0b5455b805e2502098c02f026104ce01781328aaf00bc2ad4551805e19b22a4c02f16ad13c60178676899300bc2e4406f805e01ba1f6c02f0bb10d7601784f0867700bc26441f3805e07ca19cd2a1087a4c72004c02f00110cde4be87f88643057416cc90f1b5d0546017815084af47f4212422d8c064a82001c2f70a2a197c2a783210e9e1d44391871704ae000c1124191996a44b48f440c39eb63c2c16c8f5101863d740c88dff1eb20ce474191ff0d1e1c4419b8f550ede0f840e4822d1ea6166c2fe934286733d6478581911bfe00d47ae851505b23d441f382270e221c5419b876f0fda3a4c97784eb098a19643c18f5503922c3c5638f52866f1c4c89a87190db61c443b78f0b032237fc01a8f5d0a2a0b647a8839504da3d4a116c1911bfe3c2c16c8f5103920e947a941eb809a13b20c8c1911e160b647a88f5d07ce0f847418f550d1e3d620c8c2d91ea20e6c9d684eb0a3a131419b8619098a0b647a880c31eba3d64337865903222c641ec83cd1d063d541169185194e4b640ad81ea866f0b647a880c30c450cb630c84c485b330ec78540c381863d7408a8e8307b23d62061c1151d06030c7a88f5d00be3c2a061c0f9022e37fc06183951eb63d4c02d85931e15030e08a8e83022e37fc01880f91eba0b64196892b14563c2c0ff920b23fe1d541408719232227e4371858301850cb608a8e83022e37fc01880f91eba0f847aa8f590a9a4d8c36f86e522961fcc379882b1eae111c26242d9850a290a14ec0350aad09b698a8d0108f24492011c02f004507be30282d883d3100c42a41e182563f420bec58d1909057e17d87170fea186c042c6590bad00be571802f02fa02140f783370d12078419c869709ae496c303846f053a111c22482b6805f00bc042817d03de1a240f08697088e135c23782f324b500be1f6815f005e092c5de402f866e0cec6ed802f0a9e15346708b991b4500be6ea8d270e321b6c19b833b03d2302c1368da3005e2e64670426d8d1e3722017c02f06ba375401a80591a9609bc1368d270e22448c98d876f010a0cb46d181c91b120d244d68db32686027c0ac81fd0aa107a6017805903d2086e29684c482bf0fb41ae815f04962ec401a8dcf13d6089438a87ed0e2e1fd46de8659105614bc5ff8cf903d2086a0afc24b07da0d7419b833b0a9215cc5b7815f16ea1f3438a87ed176e17045c18b99173e1a3c5d545c197ce2eaa0afc03b0542057c5c2457387da00bc29488728a9300bc29483ed10e607a40178b750c321ec21f6c24b16f20fb40f48c11191a00bc5518c9887db2f2464c8c8d0a1600bc2948085042a1a443448c930cce321c1ec865907da0f8463d834b0a9a139c640933718c216d48b543ed82fa2bea1aec50f19b1098e435890b1301086e99b845283a7074c1f6417d810a0e6c017822b049a0bcc34b8085072a07bc238896714ca106462840e98faa233445d4085810a03a451381e917fd03a607480b7010a32346239346810b05f4125821b010a03a45bc805f176d086e0be8085144e07a41258b6e82fb05f4131817d18ce03a405b8c05268d05f60be80e9007a00bc294887f016e2fc2042c17d1b5200bc02c80e9006e01ec10d822b06ba03e404286dd0eda093415582ad226230443868c9886bb03a46d4835d18a200bc29480370b362e4c2a083d70fce1c6c6938c9286bb32341ae80f9016e31442cd8c471b9e27ac462435d805e0d741ea8dbc84c7289c0f48bda843705f4074821b1a72017c635421b84362d0c649421b81d20cdc19d821b0a92153c131805f18b5086e07483d7007a1704286821b184e1fc210dc0e90b8214341eb802f04560cdc2bb85730c9e166c65b8c51022e105c209821b049917066e789eb01d2144c69b8c8d0086089438a87ed0b8236f25a1c0e916862fc49a34b43816e07a45134b238066358a061cc410186025c1384b0b809a219c0e34ae9884a0d8c2134ad796b62f92504ca091eba3a3c0d78f7a95470164296861923aa1cda54dcca1028129ce1ec8eea94470fdc8c64a1d87a24592508c41f06a61092283c1790066141a507c2f701422552504ca09035a06a477e4a099dbe06ac85c4a01839605724f6c9ed035a06ac76e49ed9a8242da41cc511107107e60fc8942868f196c288834693cf16d48ab49e58396477c0ae498f98ca2e021aac05b06a922ce9b2912f239d1e6e39187330b6a1e6a20ec3490839) (ReplayFast.packedGroup 6 0x350a25bc4bf097a06bc32f84b6896b12d42b2cd611ab6331c3bc871b0a12242a25ac44d00d512c6663818b17650536035814d178a12c42268be2896305345e2806b097e12c45f982a917962f5c5b59308896305345e283a7889601aa0dcc5bf024e4c5a0a6cc07029a2f8c02081b9078a130425e83610ed21e9c23f817902f62dc41258bdc837305345f181d70cea2fe41d387630f264ee45f98c0703720f4c32f88e710fe1034202869125f223ca1d3c14d17c601045fc88bf180d053603584c3088e2fe45f993b90f2e1dfc0a68bef2766301a0a6c06b0a3a0f840e493ad029906e625f84bd0082144c1e9930e829b2dc41f68be882531f545ef406b8c9a0534603812900d62fe40dc8bef03922fa44188c00829b0e9c25a806b09621eac38d87a3229604a46938565039231f464a814d1911159603584b10f561c6c693883118ed12d603583a71062186425a812900d607242b28bad174206e45dc45658c4a04a225ac12907ce01ac25f84bd173635e46c281110cb206e46b6860b0bae06843d8880c874f0e9c09483e700d637446248dbf0372366c0e48d7f07da4f4c5d943ed898212f40bc856503150e9e09483e712f201ac1d383ed096a374464793cd0f3a1c6c8d644b5874e01ac9e687950f4a12c626084bd0f710fb603585b317662ee430c93cd0f2620144d48bac874f04a41d3876f08920fb20c5c4c30982062a1f6c12907ce25e403584c1174e36d46d893151ae607246c881b91b550e9e09483e712f21c441d38ba71b62349c64143a7889204a20a6c3cd278104a60a687ef00d60fb428b8037096212d42ee83a702521a6c6cf83c722c61db438d86d48d37012c27643a787da053401b84b10fde12d40258dc5074e13b46ca44b587da053401b806b0e9e12d22eec06b191204a464a44b580d6310c0948c4c87db19345f1806b1ac235540dc8d490cb21fbc25f84bd07da12d40d089a087db01ac6b0814d0f7e1c6c439414d8fde1934035814d17c635846aa8b9503721b7c6a441b9879a4ed20a6c8130fde004c2ee8dc5175a1a6c6218c8900860e9c6ca80a91a0a06e40de814d07d91a6e6e287ef00820e9c36f8d948bbb01ac34d8c950086177234dc06b07a604a434d8043191d204e32684b100862f2a3f7c7ef022a193440947ef8c9a1fbc42a4873a35a31c2094c51702511fbe01b87ee90ab04545f147ef822a12c603585170c9a301c5fc812987a604a425847858152029c42a477b806e01045bb474f898212f467e817927310e9e1d3877b1b751c360d588b70f991936439870d00d61e1446687ef07c2193409c874e8c9b1e1446687ef07c219342248c368c7318e449e47ef8c9a2334386806b08921fbc6098c4312fa243a3f7c06b0e1a1e14466864d08921d3c3f781c912091fbe386806b098219641ec890f0f7e1eec38d87ef0f9a2f9c62e936513021644473474f98fa365461b890f0e9e1f323dcc61908f919363c2870d00d619346c893cd0f2e1ee44878d948c9b2334386864d098212f41f081c913d623d44f08b2507b235e4481806a93c311b423581e5252123d60e488f513474acc341886e91eb16441f081c90e1a01ac26184c111ea2c6c1ec89059af2240e4188dbe91eb0f84260840b081a298c4d188f5120a15b448149a38982278459586591345278605f89e30ada2782531c20b16221a0426b49eb897e130453181c9144e27aa4d1cdab13463222513c46d1ade11aa4f5c4bf097a2c324c0c43d16552336386806b18e223344c049a3a79a2f043ce49819aaa12c44becbc10f7d1e16035870d07a2130c8dd87810f7612c43c28d5491cf12fc26084bd27c22c923c2c3d1098646ec3c087bb09621e649e68dab1912130c8dd87850e361f342248c428e4b130c26088e68c37186c39248098136130c25f83cf276e2022386c06b0e1a25f46b081c91b3e026c4be8d6100d6130c25f89a307521e043cc87bb279a36d422489811899268e1e78dc4930320246e2497d80d600f42eec5dd1ba1250621e8afe921f0f64258464d90e601ac3268d61072a1c366c288311ba11936439806b0986130432688bb1ab60e6c6bf8bb300b60ddc3ba87730f321dfc8dd8d9b07c24f346d8870d07b236fa485d16718e122ee1ca8d5a8c9b22ec1ca806b10e6186426084bd0c9a11f43d18793279a353c38688cd87b2355245dc06b10e6186426184c1097a20c46a1847d0f46452c3c991bb279a35b46b983e10e1a0f646bc48318c32130425e883085fb1f5417e464d898612fc25e840f07fa19345a2470d898212f443f84050e1a10f4592487f898612fc26093db163521ce035803d170221cc3b48dd10f760f5c2588dbe90e701ac01e85dc90d710f448448319062331a42accd327b23522409c11716e11a6e26084bd0c3211f49cb869a8bbb130425e85dc901312fc25e83cf27751fe60bc872a8c5b145c5c0862d22d11fc65ad92b28fab45bc66345dd8bba2e023d8c7bd09691d3e38d87be8d771aec163406b80d63772386c4bf097a29b2326cd13121101ae0358c9a85fb144c6dc406b85fa359c63a806a874f0f249e0406b9ae201aa17ec06b006a14549bd8dd709861dbc8a593431b1607246d293c1079a372a035cdd7177e01ac60682fd1896359a17ec06b181a00ec28a8dd7074e36940e48d8b05fa091c66642fd8a4e130c2608065044a))) (q (q (ReplayFast.packedGroup 6 0x34270837d0eea1e9c03584c1097a11f40488c1f18921884305409180d611341548ce8800b130c25f84c1029a10dc21a80050121053626184c10f2a1e64894876906ea0ddc26c8a5881df091c6614091801a137492a8376803706ec0a6801b0122065c62183d505fa03bc26184bf15ea0ffc57f41bb8122065c624814d003602440cb8c4307aa0bf40dd80ef098613040eb8c3102b60fdc57e419781de07140ad80ef032e0ffc17e84c309822bf20e2c0ef032e0ffc17e84c3097e2bfa0cbc14d0036065c1eb80ef0686102c20681c48687024400d835710fe11420e2c14d00360bf40cb83d701de06ec21183f70686053400d819707ae03bc348809109822634593818b038a273a1a1c4bf02b62bd217ec1bb01de130c2608405081e0bf443f84991635065e0a6801b007a12fc25e82fd1b8a37440cb93e5085d075e00d850d029a00f43ea9162837705341da81d7277a452c3b18091003608f40dd8c1283af0ed4048801b029a12fc25e8d95186e06ac25987bb0ed208f463e40ef897e12f45368343029a03bc14281d70686130c25e838686870d0c25e82fd149d0d0e1a184c3097a100c52d434380360d5c1a183cb084e0ec41f443cb898612f41fe8a5a868703bc0a681d7897a07466918a4e838b053433e81ab035235e40e291e2832f02440a68c4d03563712077c3cb01de0ff400d8357097e12f41f483b1161903be1e5809100360d5c25f81d103ae19d426084bd0396277418a82fd165a2c940cb80ef11f21a441a1875d0dd62bdc1bf928a879712fc25e84c3168a2424048801b06ae10f4228409188860f2c048806b098212f422583b50926125434581e52542498c59244438796024403584bf097a0ed49318b2c8797024425f83b5079610141ff8af50982056c57943cb81220ed426184c10796056c2408b1a879702441da84c3097e2c74035809124c50ed600d814d07960f546ca409185fa01ac25f84bd0896110c24c809107ee11ac236868b03ca125c59683fd1619024617e806b0896110c24c84c3097e12f458f8b45115202447db8573097a130c17e806b0896110c24c84bf168a2c7c1da88a909360e1455a449b85fa01ac22584430932130c25e8b008933130c25f8a2707ee056c58e840f15fd056e437868302b5110e26184c10886120458d840515e5120626184c1081e0ffc57e4443897e130425e8909164a0ec45a743878802104458042fd803605341eb83d51b8907160a6801b007a0bf20ddcc89101231f20adc6810671006e00d81bb02b6110c1bf83fd070e053424081c51aaa27742368d6107b2239a221c387029a120400d815b038a30ac26181d103ae19d425e844311fe072c18a897f15ba4dbc3ae86eb02f20412221c14d0902006c0ad81c5097e12f41c384c3181e2d121c3c14d0902006c0ad81c5098612fc202840f083249c46b0818b168e2c742b68b48838b30ac26181c5080a103c20d8443070e2732221c15d098602fc46c41c5898612f40e2838713b5071625e83fd038a274c1c3c1ab1aa9071620484bd1a4506ee0ad814d098212f40dd81c513be24241fe8409164a02fc48041c589861304207841b080a276458d80bf11f906ee0ad801b0902355422181cb09861304207840504162c6c0dd81c48317065c422415b8902006c615814d02b635540d584b5031626fa0adc01b029a130c25e8d5502b60e1c58083f71a920f3c1f48af6870f006c6aa8481029a130c25f820b038a065c57f83ff07ee2bd41e78d4883170f646b0415b8036350c2b2814c8037120403584c3097e130425e851d0036062c0ad849b096e2c345808b0711424f8c0cb84990b1e07141c38bf6896f27740358395122a110e48483fd0885126e00d89dd098612fc260820b038a065c24d8395080a47f49758b3e893701ac25f84c1160a111c61491fc82b7006c4ee806b097e13041f081c902b6082c0e29195032e101448a8b0482b7072400d89dd097e130425e849b161a056c583449b83920f844ee806b122a110e0e58315029a19f426084bd164a24241ec840708122d54480937315c1062e240801b034205346218c890072126c0c584431b2a0f446e2444380d614749d68bad03920fb46bc418b893601ac28e93ad175a110c6ca81c91af2062c3bc871b1a4e36fa24dc3c507c23654221d3bd1d42329200dc14d00360f84221849a896b130c25e84b5081e0ff44ed449b89360f841e28c43189a30dc9de87810f7612dc061806b088e1a6c61e449b87c20f1403584bf09362ddc6218c370736111c9de84b5187a1e040d7879901861c3c326449b87c2110e1e2806b088e0d8c25a81ab1b56365424d93b8803701ac28e814d275a006c1ca844708862ddc5cd8ba7278a12c2221c44307da190e9e38d72888700c403584bf098230c46248c43187a1f4c22184dd183e21ec305c2a31849006e035851d275a0dbc223801b0c16190c5bb8c43187a06bc061869b888619361538c1e8887130c25f81270e1e110c3cb8c310efe072461b83cf2779190e0d58bad278e36aa305c06b0a3a130c25f84c1097a27044e389c3138a268c1c381c90c8512d626184bd13820ffc4e34481890201ac0a6844d098612f46aa8d6107b2290451d83ff14711206035814d096a11341cc88bb172a01ac26084bd055e342c638862102fe349c9ee8480896b01ac25a85dd889a) (ReplayFast.packedGroup 6 0x3d24147868f1e8a07247a191ff0e221dbc7a583ed1bfa36cc9a180f90bf90a3e78484011bfa0a3c7a08f4b0a1e0e547a58c1d1e85085e7a482171e823d341e98443a68e3c2210bcf4907ce3d2c21a8f45042e4bbc2628f4d079a18a430c8a52842f10d47a28f4b07ce3d241cd83951bfa3d0c10b844f098a18a430c8443262a116c7a683cd0cb22c242c88b3c889f3d2421a8f45072a3d0c1cd8dfd1e96111c7a393fb0887110c7a642179e9a3d2c1ca8f430a4e0e6c6fe834b07ce0134284854d022a32ec794821708864fec98a8f4708b64e2c2238f33098a1864555444387ce0f3408a804d19763ca47a58509072a3d0c3b9876f0efe1f7465484851e8e111c1969124886b02a41f3842f809a1b1a200c39b1e820a3e7a68f09051e4d1a1f6cf4d07da0f847a28f490d1e3c221f6cf4b1e124eb428e84c508ae0e6c28482270e221c6438a914b0dc61fb46798f4507da173c31486190a1607241f08f4315f20e6c6fe805b1e92196489291130fc21dbc3f687fd17ce0fac2ba8f2887db0f647a4403d807a00dc0218de283370c840cd88150a0a097c92743cb89f607940f6863f0b1a097c18843b594be24b41738a2c83fb080c0fe8926876324fc49d8a808753142c41643938c3200fc3e685ff0e2e13843fa9344826704ac73a4069a1de01a40994353a32a1a62129c44f0992213a0dec6ab0bb1035e142841101ae0362083c54f04a5035e2d580d7050a104400a8407075202a48ca83b109e60e4c232869881af041c1cc83950822106406b81a1186a2abc2e580c9187617dc591817900fa020206bc40708220e64142804b06a6093406b828501b247a40de84f108ce0a0c0c84353872a0abc1a9410787961ae41da8285002a041c4b043cb8d72101c1e591e9048a18aa1e5c3950832101c1cc83b5050a09342f68a10876b1044200930505e64e0c622824c8763155c1d4c3e31445041e3458603020d0e9e9468153055a114a1c3c06707f5034e659802f2532019c069437d9cf63c5c1e88f1086ef238c00d88de86bb05e48de434382f6177a17ec6590cbe428a171c03525710afe01f87cd0e321bdc388879322e6447c253913a821b32cc02288c719e204341ae413380ce04ca147c3d31e9109d605392a2846745643a541e998d207a20ecc60d004d075e13582330e09001600282e2838b001459b41c1800a1f6a0ddc005229d06e600292fe832f0014934414d800a0762094c0050e0d03be002867e81230014410406b800a1f5a017c0692531006e23d88bc800b01ac0178041000a130425e817908fe1e9c3b4835f0a26006c64a4005803600145bd401b803600145d9802f00d605e40dd401b805e006c0bc800500d601042178b7b0eda1c6c2868bec803700bc0358041098212f49cc842e800b006c088800501222e6c017806b18ee06ec0bd824b1a210246002802f00d605e40dd8c7680d700bc002801b00d602446a1851d07ce4eb45cd84470c850246048801b01de2e54088c11103ad03be0488d5b012231c4693802f02f2130425e87190f5211fa048c01b01de01aa017c005003601ac048802f185630c4077c51d00ef0e544a5402f812200bc00d80a7015201ac225844d05520ac46a78d4919a633a439a8d2c805f01ac094844d00d6112c6a782a9055e33a468580ef0036012c09385bf03721e743cb87390efe0a3c0a682bf005e01dc657412981de006c004c1c101820022077c0050bba01aa048c06b0122112c0778129189a1014207809118860f4c43f412981de31340028c3127ae024443580051862130425e83f707fa0dfc61b83c9164903be09484bf098212f458380ef161904a60028c31012210ac26184c1032e2bf41fb83ff186e04a457941978122130c25f8941000a30c4048842b097e0fdc1ff8c3701de2bd4094c3c7032d03be21e8091800a006c0488c31038a075c0488c4901222ddc3bd8c3d025203bc0bf8c2483af0e6403688c681df01ac40d87630f2606e41518c1e8123075c077817f012201ac1578d2081df03bc0488005038a0bf46bf8db1073209d217ec091176509d6009801b0096451413a815311e109d6002801b098612fc26083c507c608f43b1914b0f2610dc007811b075200b40368d6c8127045c04941d781de06ee26084bd27324c22094c4c1097a06ec23f40ef82522dec01b80ef0f3232543b488bf191106ee25f84c10f461e9c3c98769086a13741af4091812230ec094c0050036044463b8399111502460358091174e2dec98487630f2606e41548b868123143401b835f0ec61e4c04880ef80d6320c0dc82a918c50246286803704ea0d7a002c005012203bc258876f0ec604a45d3881b1b6104a61d380ef01221dec258876f0ec60d7c2868c4907da2eca077c00500d603bc0948db108963122094c091198e1dbc3b1800502524c2464141298122331c3b7876301de01ac2259309182503be0488129191e024409493090ec61dbc39280ee8123024403580051a9e06ec0488d5b198e006c3b9877f0f0a05348ae41c5822a006a0ddcb9508960fb46154197988601ac2258daa829b006c1e283e31ac24f046a44091812201ac28e894b003502461cd806b000a11342238c3d07da2e9a002c00501221e54894814d01221e54894801b00d614741f393ad096105366638d5a8123001426184bf09824ee40dc8437086a)) (q (ReplayFast.packedGroup 6 0x4020a2c95712ee230c424896e80a304f41cc813900320e541c28c350b9e103c09d815b0f5e2094028814502960ab40ba8e1302ba05e40fa414b82723e6434a81f5105d051609c8051027a0e6400c8395028a052a028c13d081e1cfc369928d00a1052e64582a7187638f41ae9032828b103c09e83990f5e00641ca83850b9e04ec0ad82df055a05d40ae81f51876335a057c043137900a6020803f199d00660578315027a0e6420d801307060e14207813b003203642fa85e305460abc28287af0289006609e839908360e54207813b02b610140a98029106a006449285cb019205e433540af8836106458a8315027a106c0098385015e47f4341819903ca064c0ca846f02964cd41594199862a251a057c315027602bc22582a909ae1a0c340846f03ca0c3c19040af862a04f420d80130706103c20c815b080a07e42e2846709ae1a0434285f5056644dc99a80ad015e17d41598505033e158a05cc0b916762c8450388fa815b1f0405883bd129202b40f941458642066c1d988270332098209eca27259e111c2158b65081e04ec0ad8405028a0ab409e873f149a2d9420792cf25da10140ad841b088e112c26b869f028a0c54156813d0e7e277405b8a2b067e1d74375818300f6040446b41838896111c00c413d85f204f20a2c5f5259e111c97681ed08362d94888840f0832056c2028145073a0be40c18825137615d41b44183a32e092c601414588964bb40f281c7259e106c5b2840f0e7e05748f880d9049614c2057d24f04b60a1a028c1f9088e10ac20d801309ae1a042f6840f02ba04ec0ad84cd07320e14028830901b2116c8ef8c39006e0d6c3b487a708fe05e40bf821705461ebc4d8405182ba030c06c89ed23be44240bc8144803300a4202840f02b620d40fc801309ae1a0c00c86850d021a7c2f685e30bea106409d921f06e2119c1c283830a0a158c12780af005a014465b9319145626cc16f82ad05da0cfc0e3866d0eaa060c199874724420bfc3198b3283f3264c51341f592ae25ec1218972828b255c4bd814512e504f64dd9197180504ee91e81dd0af2106c00986b70be63ee448c40b985ce07e43ab880b0eba1d4c38186ab03ea116c18e80b90312129c24784911982485c43486650856173c2e88139027604f41cf80b708aa10e43ce87970dca1dfc8dd825d01f24d8a12ec3eb0eaa1d1c3ae801308460e541b2836708da15cc4a7888102ae093c12f825d17aa490c54240b9863a0b9c0fc875b0ff61d743c786eb0d5607d40ad845b165e2bd42028b1d0b02106c86685a511ee14e4424915b23e60fd405c93130d964e7a200c1a115b22cf44ca8b970eba1d5c381875310162cc42538cc1091e1244318813b0b6644f444742cd9ba6280a165ca8321210afe01f92e5010d042655b87cc81ab04ac87f40a38212028c06a428f8a9206fc2ad42679c1206b473841a7807e2f3a0d1c0b304ce4d9208fc0230499032e06580a7014609fa08ec6e30dee06ac1ec8a9a80d3039408291c325d1018625d916080bb01740308e97073601241f392ef0576045c034933c80c30e6c030811d07ce4bbc229411d80c2085c02e839b1da624747678ecd057e0a3c28e93ad078a0f84765811d0e222fb208ec485089d018610b803f00ba111c147851900c2047c38b87f5023a3b3c32c89d10bad0476223803f0a32018408f83e70c52047208fc03f0b91047628c811700921c543f6811d211e3b4432c8cbb20261d2c276812a823b1c4c89a87170fea18649a285d709c2193c29f92b714a501862238ed3212a089c389913525864494312907c80bb085c0308447051e068c28c80b7022e091c16687cd0e221c6438b871322461bdc3fa9135023e10040d581a717ea346c7ef8d690a524d142fc85d70a7e04742d885af0caa16740e0809100ba1d041658234880322c41ec908f1ad2188c892907a859b0e4c84a41a39f4a0184223828f1f42196405b880100c2111c3e7862907362c649ca89c880c3045c10b8061078a4eb428e828f03463e941ec8fa08347068c200908c83470f149d684eb07360f6421d908a80c3085c01c80b7048e0b34229851d275a0f842288801114606ac0d181a717ea084c28a834d0246346c7ef90830a522fb42a6809b0e22231436087d10b3e167402e80610b7616dc0e044518a3a4eb41f08049073600e408b8247267a188c02984510696153404d84571f3e3e847c281230de6085436444578a2a2162228cf9d21023f7483c851517da11745d7443b8b66048c28880390f9a324438887190e2a06ac8a587930dc61fb4659843b19e6120c4cf42cd842e42341668401051d0b3610b908d0246091c7f09095007214749d6909107c206ac8438485059a1bbc3db87dd028212cc7d2847b0e85113e8a588832766116c22e83eb270e3b22221c6192249100684882bf1f490a3e15d828f1c96085c8498fa7007e42642ca8049022e091c7f18bed0e221c6489186e3080242240e484ed20fe3b545ac8d81035609ac99185d32029100684c85951f4e0e6c08b810d0801108608a898688033b540d583cf10b10fb69888719001a1082147c21702f224a410b8395212e41fc0bc89ad1f4d085e7a482171d020a3c7a083d508850a3e10b8e811e123d247a6868f1e8a07247a183ed07c20a3a1f6c59b1e960fb41d28dfc851f3d3478482171d02) (ReplayFast.packedGroup 6 0x79c060806f022e008c3148409041a0a1414089671a7e098c0e782e5076203ac356914d0e51079605d8fd480df0b2c106806f02c70a142278ded06b501be0f38395060a03048ee847103ca34fc08b80230502046408f806f09ea058c235844917990c164b382cb8182054431442938b120a1423241d385f22d9453240c18be6045422681e7072a083408b83a701820ab40e9844f12664ac47e690e321fe26b473841d3822e083414280f903a6467c541847283a711ec2f6835b120e0b2a060c20d074e11340f38395022e03040e98ba316fa11ec2f689b683a71cbc149844e8183079c2238367018208341d3851d072a09142f682a312ce22041dc83050336074a1d3c5ed088e045422681e7072a2774236896683cf0e9c2f6815103cd0e9e0f3820d022e008c97782ad055e111c2f983a708a2282440141e7822e0a04126820d082e079c22386291591105e1068b6718362b22206c2cd26da0ed209ec6af027a28d21c8c09b2659083627b8391022a106c2068417022e093498289291132083407c8473247a1142239d0951c9241f47698fa50a1e00c4581847906a90e4620d8391041a4b3c60443918836045c0118115081a105c07c82af055a11cc1c88a2703964c142288b73217a3ecc72c8fef0a1e4aea239c115022e008c15682af0836105c2238c350722072c2288b731412428472c86fd01850de60958d76833314243388998824f049c1bc410f821e0662233c54f0f3511962ae869c846314a411844578892085a22ac5ab0d7d114614286b4889f1a74495443b9f9a0f4475141258696049221cc50f1652217a215c5611095107617c89ba8803072c49589e502ba05fc29843f9862a474449243f1822a3b621f6c0350e3e0042056c43d01590f2e0608b0a805300a478643bd8c8a38920d8c0fb03610ece35184a910c10ea666d81d6874314a464f401b8036238a055c0ab01660fea13ac10f04e90e5e49388bd10ee24b21c7c6150a4a17fa0d2c1a5032d0e1e28a817907da338a1c2c3e307f50e0e0a9853286df2b3c18e89c885f718dc4da92f11ec907060c3863303810bbe08b862285cf3f5488282e721ba010c146824b21322d2c294824720110b9e12581170c464b0c8749105058e44943ee87e70ede1c6c17d84c5048e40243668840858f14549704293930625b211fc5711e0107b60f68a67126a117c23c8a7a80e70c94436829323b608fc039864905dd08b6257889083db24d41168a7517b2180c4b08603269229f41168a7503da1a045a98a3314de127c41482df122d08b60f68a3303fe4b6453d82e712861d743a9878f148649c453e815b14de18c48fe8683080a106c2078a5d11c229441d080e70946122c1f8842b0a8d07b60ae81ed14fa28cc6e0822d14260b843258a7506de2e5c3ab880b0eba1d4c38184a70922123c66085cf08561d82116c1ed14fa05745198b970eba1d4c0b4838314f608b4163438383da29f40ae8a3308f60b9c53a815b225a3594537436f82b629ba163d12d0b2629ba0f6c15d06de28cc2f386b3070629d40f682c714de0b7c65143838bce0bcc35d436f97b229d409d8a4286b70a2c52941b983721fda1a8c3cd114909c640c872704e10cce6928332868718644a8433f884a109c1f3839c866737bc66e8e70861f0fdc1f442ff8ba63bd20b2c1650e11059e1e8845680f3059c03c4025842a107200bc01700490b8e105929485ab010c171426187ce25e207fc0bf01fd097e14982d484bb02e447142439e0215c462741f997f647820fac4a912bd07ce3518ee283db180c3bb41c782f2085a0a2c917028a2aba0cfcbe115b1051620582830b36245c4958a531492051451589f903fa039c17389430b0a1d743aa86eb232209cc115824d00f6456a012c025014e1eca0ccc15304e906462048191073900f601e8ba51c2a00c474d41958496245a0c7c24b1109060e302883c82eb0a044fa414594a20a1446b413d8d561a9c51940938d4a207c331401f8496245c1cd817501820124049844900da007c4408c088127012409e8397012504f609e804907360dbc28e82ba827b0f9c0e58049027a0aec28e844706c605140618dc31b0e060c4f641458182220400f814483071884061817b06c625aa0bac1171a3905160608473071e11ac2b981dd0d160f2c159413d873604f4999851d028a055e22493330a3a045c1258623005e18a42368c08827b0f840ab813d080634720abc5970b16045c143414b8a2a1b820a2c24b057504f60368386820305e41d440e9932e409205cc0bf02b902c606b839c80a3113410b4019a59e04f41ca840f0032014405880b90896030c2e582ad0da61cfc10b40c982563dfa05cc1f9055e101409d8419081e106c00c912d09ae1a7c341846f05f2055c0588051027a0e542e7815b08b6300c06480e902ba07d420080b915a6063c56d40c982a607e2058c019027a0e54207815b080a02c41fc81f302d2119c0fc82b1055e0be46454051827a103c0ad84050272014405883f903e6119c0fc4051827a0e641ca805102020514064817902f633541a140c980a2040409e8395186a133422d847f0f561c6c5f680c8828b0144080813d072a006415683508203101420c840f0836006409e8399027202dc09d815b020223dc47d88ed10d205740c181f8820302dc0a2866914564dbc3ae86eb02f2)))) (q (q (q (ReplayFast.packedGroup 6 0xae09c84470369007e00f8e991f5e0f641ca8fab06c605d422684491f6a2b7c3378fad0cb2117459e85e91655007e1ca8fab07ce008c0428509003e384c091844d08922b7c0158fac82473ebc042801f1c26030c0198179026a3ed42238fad024611749fd86270ef21dd437c87990282128421b4135810a142400f8e13018600cc43d8f971f5e01342e786190cb22a8c05d84531f0e3e3409a85cd05a232ec27f84450bae116c9d58804836b3ed4042801f1c26030c15d8aa302ef09147c34175816e02b60e58d2b02b9021605681b5010902b60618085016e27b4500408580463b7405681eb1dba008c0429065015a0f8c08e80c3213e3ec40ba8e5702f207c41228fec82eb008c76e86df015904760a98832815b021483290bd015a427c00f8e571f62145401a811d0186113485f82a1044a40e438b90b70fea19da08ec0ad213e007c1f390bd0256395c075c179125502b605681e71f6102b607580c3010a419485e812b055e02b2075d0b7203242f409590af1a6a01041b087630ece452c3f682cf1952122424387230142144c2a68c3304d2255440885810cae03ac89381bb0ffe1fdc3c791910e8e369c13992d50b720092042c11d217a021484f83d3216d047604281f9213d021685e8175010a030c00f8e5702ee00cc16f8fb105761474671894b216e1c6408e8edc82eb42f400f8e57072a429c02d8085018633b47d8408585be07bc72b8fb1006a42f428a82250e2e1fd485b8175213e113485f8991010905d60ba8fb083df007c84f8047216e07bc0fc41fb82f2030a0fcd3471f6107be00f909f07aa0f1c76e8697215d06d609c8fb1217a47fc38887150ede1fb40da81f9203207bc00f81c9098e395c85383eb089a4c9c85f84df105642da0fcd1ff0e2a1fb402f909f089a42fc5f390b683df017c84f41b5a3fe1c543f687190dc61c448a58515007642bc095868f013615349b18ca5237628742bb939f03ee06242c081b50e02449a0f3d0bd0046253484f817599de42da056d0bd216e42fc32c81751f621db4021871b015a40640f387cd0185079e08786d51cad05d611e8fb0815b08cc1b0401b922e006c0a88a7714621aac142807b02ca2f4c20381748037245c142801b02ca101c48b824702a202b45348a64815b245c03d82f9032202b40efc20524e6456a056c0ad124d064652f847b125905960a88ac902a2140c5b34151883210542058191275a45b428e862902a211245138c0882a310540c893ad050a1064659851d0c521af48fe804900ba0be40a88164832310640c8819f913218a42f688988323106420a840b050a0a0c9ad81911db228e20c8c285073e28a446a8a3b13ee080c0348d7b26d905d651888df1172296a0b4c4310fe5058e05f926e82a34774556414d895e3bf208fc2371549046629385291fe1045e07280e71511045628c82c681f34bf416440c1830e053205acd570cc102b623d8a3480df00dc1af4023816a1d7c0608115023e09140a880230812104c2ba806f041a20945574023823e09140a88281082602d4011820d015a0be40fd80f9004605441158409041a0a140f6815d17a60b341da84ab1a52226a056c11f048a05441408119022a01bc05a85f108261024106811703220e7455791e9196a14d476c860f02d202b208fc0b5022e17cc08f41518e9202d207cc92b061225d40cf8c5508f645ec94185e4816b083401180b5174603e448d8a310502054205ac0f90046083448d80b502c6077c2098175148d077e01180f9016a058c106891b02ea077c52a84ab23a6160c1408a0483bf008c106891b01f202d40b18175123e11ec22f89ee82eb0574256831d03f1058e106891b02c6077c8e9858302e9058e2098a2881f30a140f680f9004605740f38b7302c648b451441e78046057407c841303ce15b42568ce71455079e209844f0046057407c8a3714aa11ec25592b709fa20a41798315064207bc687416381f224a423d845f163103e61068285233e104c52040b5850a07b2011c0b5022e008c0b140b5956201bc10680f9016a113c20981e7159102d605a8163822a4a3205ac0f91562058c05a41e782a630620b1c20d03ce0a4c0b186d30c51079e106841308060e2c5e340b5822a02d4037811702fe0ccc684841319d50546106828503da16f44ff40f9816a03e408b8153150503e608a8ab10412083414281ed124e24cc140820712420fe42de40b5841a02d4076c45f159102d6076811500de045c20980b5137624aa05ac1a1016a05e40a9821681db0a0408a806f0ba60fa40378c350ba60fc408a81a1022e03e4495815313ae031434a40b59c9238f41de8de680470ab4011406f80de17b40a880b480df03b403740c1841a2b2205ac06f08260f141068b911592030403783e707c2104c1b588ab016a2da42238628818301bc2098a2903ce093c060806f040e1ac4131828108060d143aa9191125a495c4904263850203040f3847708f61ac4103824f00de104c1a2875d0eaa1f2c8c8826315222a2c3a486031526471496983391519098e201841324ae28ea0f3c20d00de100c06082810826093c1428969159a2a3c5898b0123260d3a060c0c1039f245c17c40c180de104c201859900de0f141068b9080df045c07c81e7072a030403780232586073c84a8e4920fa4264285802b06aa42340198456839f) (ReplayFast.packedGroup 6 0x1fb48dd8335018e4d8c8b2857701ce18c40fb81050b3e167442386e700d6149c2dc87d0825f47fc7cc41138a52091c7ed40d9a0ba41d4838865f1f3241b43c181eb0fe5025e02890750cbe3e6401d829520e6459c06287190e2e1c5437187510fda031c26d80970b3e4814191405d8406054420f405180720e6c02e824700a20f840e48771275a112427583c1077e059496e83f080a300e406c824700ba01440898fa31f4e3e847c28f9d042a14a427391fa822700e402e805104c20364123821302263b447558ed51d963b3c29484e708923b32089c03900ba0144130812f01b22d848ff87110e26452c89a8113211e095c841814b224a059c41f81852375044e8ff87150fda1c5c3fa868f0226422432c863880a300e484a82471fc214a402e844d25863e941308ed3007617fa01cce491c22391c28a82f11c7a068c71280391bce0144226851d042e01dc2238bed1c7e390c4d787110692149c22e859f0e461dbc216837b22f20dd42dd85b700162c5c5c440519c8a0bc471e80391bce01347238e4b0c320eb441c8e408073391c0d18e2523fe1c6438a86e30fda39142a782f11c7a0f64415803900a2392a10cc3d90071068e0d182191bce0cec021827106490cee1788e3d07c20cea138cde705e238f472283d904e10c9628a8e4b064a39042a683d1005508661788c591c79068e1788e3d0432068c6f3837787ce2d8a0d1c1a3067739043478e4483470bc471e83e1064a111c0d1432585e238f40e48e3f23fe1c4c89a85150886392a10cc2f11c7a013c10c8324866b0f446cb4325842e0e4c7254219854e38b41788e3d009e085c0268de70a2a08647224039835600e499142f19c920d5c7088e3d19de3912138c44d080106160fb884681ab04ac11f80d5079e43ca072c0e5030e061413842e7859202b41f086c2823f102408f42d594ae471a0b1c1f702c504f62cd813c80e70bc403942d38c321cda147c2e71cf1066e18a819a843f087c16b427f8f1a0fd212ecd1f13a1095e6b486210c3a4402118c25d14a5007e00f8fa8837f37641cd83788333170c324826882530cd4072812882eb166c83a900f1f3231fc763416b98763ed20a3c1470f421bbc7c48f991f763e3c8918230815f349c9298198805302bc16a80288207381460e8f6c81172a840a9808b055a1162045c08b037a0914550804d085e2d8c00b83cd0d0a095a045c1410b522a840a981bf085e32c408192ef0115040e20380d704fe1a2c5508cb1009a117c1418135062a02dc16f832505da05ac235843d02ea040c1d3417585be2eec0ba83b908f628c414b917b067a2a543ae86eb080509fe550804d051e16a42d5815306760b4c156816b08d2114a011c02306ed0476011811c823f008c13f40138026047a1c1c02307050b0e01182c2826f004c09b439780460e5a19fc023067d0976011825c81a7008c0694425804623ba086c0230219108e0118ae88337004c0cd402f804600ba20dc0130ce5105e00987f086d3008c1b441d1804607420bec02302f9095e0118256882b004c56b4413804635d2205c0232531102601188ca8807008c45a43f9804624321f8c0230b0d0f560118b50879b008c6c643c78026246214bc023052d0ef601186868773008c4ac43b18026133a0b5c02302d50e9e01187308717004c54e42d780260b5a1b3c01315690d860118cc486ab008c682434f8046334219cc0230ab50c4e0098312802b008c00a431d80261542184c02308c10c16009860885cb008c280401d80260072168c01325390b3e00988668597008c29042c98046109a107c023041d00b6009802c858f008c47242938046237a143c02311790a1601188d28503008c471427380462342134c0130a09098e01188ce847b008c46c423380462352106c02311d1082601188dc840f008c46d42038046108a0fcc023084907be01188d68027008c009417796da1d2a0afc1791bc5030619880c0825f27a41ec8bea81b3113402e40439cb2010c6f48e55010a036472689e5089a396c30c84491ca616cc70989a91782203a06cce13008602140bb87190ed637a40978e548087010c06c8117010a384c287815f0b36035c72785270a821f9c0f5c71b0c6d057e06c8043878a0f9c7268e13047a1db438d8043044e021206cc1ef0046036472a8153194e057c7268e5919de384a0afce5902be008c0f5851d00ee111c728846d079a28ba0f8c76908f635720f7ce5902be021472d866f0c320d6a0afce1302be030c01181531a0a394472c8611094a39342268e5b107239520afc08502be1844709803f22360914710415f8c52384c71d81ef1caa057c72c41ef889a30ec72641e784d606f601182868377045c52141b58c3210e20bbc50f1a4e459c6f4415f810a030c01f8ce30e2644d428a815f19de396c726851d12960e540428e4f0c4244920baca5f14ee280c5128a71197210445294135850a04d455880d882d3101c08b4141822e092c058408b89e23a4c20f845309d2022c57741358822117c20a8ac88247092c00d411788be29145148899050a2354494847b1482102c20a82831472045c65880b8822f23545228117037902b60118428805705a48d4401f9f66007c015844d0a3a252c056402b9f6a3ebc32c802b003e19bc7d685b3010a2b7c49e8b19100e18a489a873702ed00ae01584490185)) (q (ReplayFast.packedGroup 6 0x1cb43c6803104c608f48df822b049a0b7c0f792e9073e2f44104921d0dda0b1a018c0470dd205a41418031192d011e358803d02ba166c0dd84190586048c20881690506006c3e4875b09a6480c8c0862105be2ac41268545175208ac3f387e102fe1c6c3f686371c3a136c32f835080631ac401e815d0b3606ec20c82c3024605a41418031017a011c03082df049a08ac03183d1079e134c3e1919100ca0b348df83b480cb048c16f824d0b3605a400d86110a0615148f487e50fce1b6c38d822714323f02031c12305be093411581690506103405882e125a208bc4a240618d620b0c1a288290dda1d7424e83cf0f1e01843af819114ca4ba488a89fc80c328149748a60808f00c405e86b1007a05742cd81bb08320b0c09181690506006c4fd86e90f9207cc26983cf07b22ac445289891c3900c601e81230b3606ec20881690506006c52489f91256161423d85450fca1b8c01881df09de0b7c8a6403180624b4465292e8807b166c0dd8419082205a4141803d00c2018c03280470dd2325c05f875f155d01960d08a5b111227fc4468a4f03a224cc2c2816300fe1b9c8c88789237e495c9748da700ea156405080e50389018e0d0806313fe29e40e88ba310a1018e0d086b1248e295450280b90af60ef443240618342166c0dd8419058610440b4828313f61ba43e4875b172e01843589203008e295426981ad01fd0186141816913f61b9c8c8859b0376104455081230832006c52d89ff149e074403491bf123a37cc1d187eb1b31011e3ad9203062a4d3201ec29303de0a1c27e924708f60c54163934f050100ce1b2819a8037166c00d84110375006e019803d0282006a019c03d022e006c06b839b006500f6035804700c6068408b84070036166c524824b050630d4032803d13f2020486c89b900c24cb2040c7e901320e42035c047022e006c1258419072a2abc2c48603243e4e32032c24b05060202023c243022e101c023857500c9011e08b8047072a313a023c117008e10641e883d707b2006c0358349189e40a41cd854f1cde3f2c04b803100b614548ff889501fa03ec38881710e461dbc04f8245171604a4800826f0f220fcc39e406b8c2e430a023c065022e006c627839b039239d48738fd1048a401c04d8f7f008e020c035409b889a04548b387110ede1b3422490fa812f0a4c143847716b902062cd8f011be23a940e6854f0a9a0bfc75d406380c6045c20c8a4f02ba006c16f85ab1456192c4148a5512260372031c01b0102092c0314081822e04ac0df83791e020e5405c8fd121ce016c898829d022a01ae22390fa80c70a0c08b8407073e1064031824302ba0b9405f81d104c608f435884ab11d64ba2031c117080e15d40ae841906c23c046f8823f1d763b9c2a780371e02045c203859b1d4a0a145168a3124922662023c1791fa2441408a87cd01021c6437b8143034202fc9ea8f008037166c0dd806308320514023823f00d6018c0a28047047e101c04b841901360514095857507a20f6400d824d04560a0c059844d0c52103484740b387a202c434a82d523fe1c443918b8b263e4db417a8a5b156228b44528a1f05b902c6496936d1241026e00d90951cea439c02d817f1fa24abc882844d057e3dfa04bc39500c5011e0a280d7008d018e031801b016101ae05c81d1050e11ec23b82810a06081a032c0d506f1018e627814480bf41cc7d1909500be3b42023c59b0376006c55081a1073a10d409581e121ce425473a805b02fe4abc882844d0de20322019c0b7073a10440458085086a011c0998411011602141ce8419006610d436b8713008e078401a8220808f10440458aa1085e064c62c8135196e0c4434586810d1a09141b283b08067011c22f8435048a00ca023c23f05e62aba019c04702f200cc495812b0b4d011e557823f154210d40a980c8801f06a4561800f027d00760288f99007241cc14a801d008e018c7638113048e3f6c04b821700d600fc1358d9d00ca04448354097854a0362035c01b0379018e023803900a2443483a906d0a9a00747cc829520e6091c8b38167118a20fc7ed871103ee14a4891914b2376211c8ad8063246e3602023c05100721b74023900f00d6025c0ba81bc812f1b744dd4063869200ec12391671fb61c4403280250e46448c03182350b5a472408d82bd26c101ae83a854f0dba3b1c04c8f9904d621c412a404780a200e436e8ec7003a4ddc82e9071137606bc04b401d80a200e483a8f99052a41cc03586dd1d8e00ec00e8047042e47fc38c86e30136403c3be85d31fb609ac2948d9d001641c44dd915081373e6436e8ec720ea0074023821723fe1c6437180e6803b1b74763903320ea3e6414a907301361c4438c87150fda044c37191230dba3b1c00e82170166403c073c21920e102ce36e8ec700761df42e980b31fb609ac6ce8d8100a641ac01683990041007639986dd1d8e007413585d3201e153c073834d09a1039e837844b20ee20ac838401d8076469c807877d239e02cc7ed82f51b3a049c029801d20dd026e097907480d7014401c8f99052a41b40358ec70136403c11187110072006c39181e71021026e8198f99052a043c13a82170342006c0de803f024209ac13b814680d7014483a906d0a9a0d2c8198f99052a41cc1098d070076443404d812f0e221c6438a914b0dc6) (ReplayFast.packedGroup 6 0x91c009804506ce0e6403a817d015631a2033c0730027004c207801306c6004c0228083049601ec07d808d048e0d9c0a781531f6e03c4107839900ce0e0c00b84f1043e075c888889680cf03c448b8c7900924d3422a82f901e2451c436821f0abe0762024c2a505ae0be2009c247049601ec009804900a1004e022840b00ce034c017824704960f1403d8fb708be4d1c1f4801d01060be42158012808b092c022839b008a0264079807b01f6091c1cc8c3b010218840654099808a103c0228399122e01ec0e980fa810305ec7b2407f85f2097c04c4045808a01ec02882470093073c3b8804914d2060c6044045808a020448b89f1147210740418a39048e27c400d807f18d203940c5885b1049039603f8c69155a03944368321239e2a7a072c07f18d20cac180825b0bea0b5a040c917078a091c04082f914d23022040c07b0101032e08c889c808b01cc041804505de032a040d3470039011656487710042091c04080451b0604342fd806d0576044404185e1033a0ea407240818bda091c15d82b7031e020404181e901ee4ddc18783fa821f43640878ee682673b5c8d3901681eb03d401683670f5d0196550804b27ea10840548064825f0ff44ea412982f203ea093d20310921d7405b878f114e218a092c17f038d009e01380828247048c32c865f02d60bf2091cd3b0cb63f3c9a390d6823f30749a390c68237441460e90e880bf30d402f9347183a41aa073d34701cd00ae2d285a10afa00aa088c1110575045e05982c7146e29fc1008a608227027c17c40d98d4215b425780d882234d44159410fa34e4082084c5290249022e1f3808a820b0f6438640fd881e03ce003892a81c30e6429b4007800e02ca06cc22d0ffe20749044007800e036400d893281b3038406c80b5050e057491d893881c3001c2b68933003624e206cc3c5016a2a8414380b9000e24444ae801b029a258a05ac007126602d496c8936816b038430880071266006c49c856d050e249c0fe80d9124a038c10880b51259038e16f810505f103860038933003624e42b6831501b30e5c05ac4051251001e1438007016e03f41028109127215bc33c81f5062a4a32003c287040a0f1441b810912722ea42b681f309f21f1c3e289210f3e1e1c1ef83dd073e036408783eb0d860dc41bf892f076602d42b781d501c2038c28b867b0afe15f423186d1000e03ca087c287040a042449c81f30f921fec2b686ad258e24b206cc3c501b1042655880fd899a0a1c1e2807501fa04242b6893902ba24c40c68921102e24dc08783b707ee299495984170bde4772084c3c5099a0a1c55080b900e601d410e815d124212ac44d87c50f0e0f7c1ee8357073e1b0c1cc8379150e1434037876d0e36349c63740fd82ba0a1c4b287c50f0e1bfc05c849d130a1ab40c481b3036e0c5407e856d127224849a78937021e0e7c08483da821f0f14266807300ea1b0c1bf8cf4821315ac4b287c30f5a12741e491f5091903f614380b9093a0f1407e4105813e21b207fc54b0c6218d48b540fd95423bf2079c43324ca0eba048c63306620244079874d05822e7207dc041007103ce0fb81c081cf26b4835401b8be61adc333863b0682006c09d884f072a0d9420d83c7006308ec041401b8d6e49c4018801b00fe199c320862f012e093c0ae8a29016620ec50d4031803601fc35b84d703ba199c32091dd25b600c4073809f05b5039e073844908de3022073c8af08a500c635b897123ba0d042f883c709ae094c0ee8886803703cc22c866f0556039c07986b70cce00c428f841b0c7a0cdc1e382470035039e337840f07fe4c1407980e70ee2170422c40e787fe03cc35b927108b24a1c1e1406b9286210c0354041808201ec61d801c808301ec00e80e7042e01047d2851306be1d8c3b2876f226a091c7c28fa30a5247341cc8f9b22f211e423a8fa107a624ac207893281cf01ec00e8c3b00f60074073851307323e6c7d18527193a0d6437a87630f9e1dbc2258f9f0d9a091c7c240e780f600747d293090ec61dbc073824708963f8484686cd073241f2073cfa500f600749848765226a091c7f089a7212903962f585e10c0209a2066c6dd086a2672058ca4b045100fe32c803f0212138c1c640a78cbe197414740658106029c06680b106560c4c181829b03ae019206ec26b0105030638181870362030206cc4cd00e5035e0c5808b27d503567de9041158a434200dc01b023d032e00d82e68193006c35a40bf80360d6a05ec01b067d02ce00d81ec8163006c06540ad8036108a050c01b06d1027e00d84128137006c1fc409980360fc204bc01b0799021e00d828a8107006c0de408180360b2203fc01b040501d600d81f880e7006c056406b80362ce2034c01b26ca0f344a483d480cb158c13440638fb237da01ec03d1c3901861f38aa080031bdc36d8001010d011e163827306320a1201ecde307a2385a018c3272499006e0b482830b3606ec2088419006228b44fa8285146228ac102892700361f240f9847b146e1d7c51a40318b3606ec20c82c3082205a4141803d02ba00c452d829313fe293c00d875b008e2ac45e98cf714f201cc2728a20808f0b0c1a28943067a1a9453b8315269e29e200dc59b00361ba43c6926f22b64ba46d380b7079e0e9421d4031807a0574091859b037610440b48283008e))) (q (q (ReplayFast.packedGroup 6 0x12433780ab072a291c0a9836f0f1606d423c8553260e2102055cd270e2e1fd428781b50235020602882af015a009412280808117196c2da83428103349c38991350e321b6c388876f0a1e00d4337808107b20f44136808b03920e5487880cb0cb6291a045d0e51a9a3fe2040c66f1a4e1c4c89a87150fda1c6436d87110ede143c01a808104da02ac06281c901150146028802501c902b60568d270e2644d401282450092039415780d301d603d48018fd7201216d432e834281eb349c38991350e2e1d4438c87bd0e22448c287804905a64c6c9af86471b320fb42a99103058a187c23d87b50b06168c0d784b903720c7a075cfef05a64302072ca091401034e78282d31d69031677882d31d6102b602882af1a4e1c4c89a87150fda1c6436d87112296448c3b7850f006a009412282df0cde02b4069831b04da031406c90e5200a07249af90f101c71c748dd40d9a352186426f889c818b00d469387110ede1c4c89a87190db6143c136871506361fb438b87510fea448c26d81af0cbe03141919213148e4aa4271839526be24f47fe40d38a1e00d413680d30392032c34790bb1a9a3faa069d0ab1a9a3f9a065d0b31a9a3fa2056c66f1a4e1c4c89a87150fda1c5c3fa87190db61c443b7850f006a020413680ab0cbe022c1c681c909c624f477840ab9dfe3534759408b8cbe1e0c52383951dd9020675682d31dc10146028805d806a0e1a028c0250a1e030c60e81cb00a207240ae8f6d035e3a1a028c0c31a4e1c448918035048a014406e935f1e421a3c78f40519d122f3c745403fa5520c8a012c08b055a045415582450092004c88385c90e221c5c3fa803f010201446d6805d1c4639dc30b85b5004a15a4297405d8092004c6d6808100ba0f644a98e7281030124009828f1cea254c71b4051807e0ab41558013010201447034081807e0ab41558013220e172438b87f50e32017404084c515ce39ca040c2ab055a004c88385c90e2e1fd401f805d010204144a98049002638ca040c049002637ec30c89f280bb01240098df512a63792028cdf11cee0414737403f855a0aac00991070b921c4c89a87190db61bdc024803f015a0aac1568050807f00fc15682ab0026441c2e487190db60454122804900ba08fc30b836d00b6086c38c86f70e2202046a28f22810316d409591231b020094135854f0ad2174c2838f2e80bb00fc15682ab0026441c2e48713226a1c5c3fa87190db61c443b78115048a01741e880ab098a214c7ff826d010102ae024895306d9017615682ab048a032c15582ad0156091402e40ab809202ac2a940998e22448c04b403f855a0aac00991070b921c6437b8049007e0264056d0571a8a3dfa04cc03f055a0aac00991070b921c4c89a87190db6014612280512012214c26240518202014201fc2ad0556012401f855306ba131201fc099055a0aac00991070b921c6437b803f1a8a1c5c3fa86771ef100fe0248f3b007e414a04cc2ad0556036426280eb055a0aac06c84c5048a004c88385c90e321b6c3899135015a034c1f0809902f20fb480240d98556004c88380ad01760ab42e48713226a1c5c3fa82ab048a0b4c33b8f2081a70174065c4c510a63ada02ec0bb00b902b615682ab0026441c2e48713226a0914024855302020b4c78d40ab8092040473f409d812e3c9204cc71122461a3c7ff809781ba4d7a046d00f171641d2040c1c91ff901fe009828f1bea39cc3478e6c80bb0b4c73e405185a63c92027c24121e501260288049009e0174041807f05420914179804d0102082c65383e7067102065648363061205f400b407f80920144027805d0106004c12689b3047608dc0a9804d01360b3c21a82bb00fe0f2c2e3851d0996082c134865106c62b2203fc2bb022214740cc831080bb013c0308048809f014402782a103960124028804f05420914041801305da0bcc16f828900ce1ebc1b1836501e6017400d806d136e0c8423c829b05321f8c4ad81d7033a09641c5841480bb01240098289009e0b7c12282f305da020c0338363041e05f41ca80ad01ee025c055813101ea2992027c051251a014422f8013049a057402782a9022614c2027c04900a20aec22f8013049a0174019c08324ee013c115823b0472044c09689cb142e28dc53f8939148e00cc067406d83f6010a028c049053e004c12682a7054a0c54144862900da014410b8179126e02cc115809f124e248c07c938e80db004c31481130499012602482a305421162033c0b3027a08cc5058a29148a24a40fe873b16bd012604180490552004c1268c3b051a088c38b87f5046e019c01c9077036a41ca033c62905f101260418013049a08dc4d9826b00920aec0338013016601b44948927050e03cc48b839d05f20ff41b88607125901b661a8c3b05f61c6437b87110e46004c014832f00da1a4c01c821720ea469c5c4816d02e605bc005809d032e44c2036c5ed1429019e0098043018602142aa8c8a80930a94024405d8026027c1264049854e1162022c1bb046628ec4248a28805f2abc05c80228027004c022802f0736055a017c02f00ce10140418195002603cc125807b01f6023400d8247008a0d9c0a98fb901e2012412480b302ba0d3c071811705b20362017c24b002601142058425005e01b448b8247049628e402e807f1375019e0418067011a) (ReplayFast.packedGroup 6 0x18a418a836315e2294c12e80830006004c1268a53045600d467187110e4609ac11b89b31716283439f8a2b019e26b4808401180060ac43148a45002228e4578800e8023000c12b83e707c2097434786210775003e12e83d904ad0006001800f024a00d411080010e31003e0018013042e093422f8112800730ec00780130006398c01a8245186a43647fa80990449000e01d802500060aac0098011008601c438882af070600ac1e283c9023a013201dc011001e004c199802ba68e009600182ab0026004402180710e220abc00780491c5e39942338e270706004c008800f0666004c007801100060aac0218071055e399428a87170fea196c0248e2f0b6a17545d280b10d4e04e417682f305be00940564011987600d4001801102a61c2c00182af02a60d54155800f07064504091838c8023003c008804904a2000c155803519c61c543f6871122460abc28a82df042609146278b350cde00ec233865b0b6a02bc46085670a72013c3e8935f25764aa444f4011848a004451582df000624ac17981ff00d61d6c3fd82ab001e00d46718713226a1c543f687112296448c1578515007e014486d915f0d5e00aa028c515009201442ed85531dd6047c43a932f2049014628a804901b2154c7fb8eeb183a433c43a80e326bd00fe0428fe505a60c32008c0030556003c01a8ce30e2a1fb438b87510e22448c157851505be01241228011004a154c7fb90d71dd621d495d82fd035e436c9af803f131100961e285da80230fa433783c5009202147f28c1526be1d2c523826b025e405a001cc3b0026003c0128e5f001e004c0148ce30e2e1fd4008802500a23804156804300ae012471781a7035a397400188b31c4d015e00983e31cbe069c72e40518092004c7178e650b6a3bdc72f4025987600940078515009205e40288373207d01460128179050e004c007802919c61c6436d85150a5a040402a805700b201f44d58025002202dc00782451fee32ac15681a51fc900960078f65002600a467187112246091404b8f1c802330ec012800f002637ac70080491c5e0484008804303523242012c051001e004c0148ce30e22448c8a587190ed6004412280250022003c02e8049213a40f46168aec80bb004c007802919c61c640d583d91161014600780130052338c3889123048a3b9c04b8eae804b145402480c31e6a3a147b28875004a3074795826b0e3a3d7c8dd8f6107ee2752008c2ad001e091461d80130052338c38b87f500920044730851b1c5d0046009802919c61c4c89a804900a200441ae903e8023004c0148ce30e2e1fd400840519eca13141698f1c809f00ec7f9882b1d5d00ee53990d6804b4d7c78e8ae51719004601a8387036a1312007c245004a003c008805b0075013602480131cda38c42338e288077004c0218049057200ec0268e751cde1454027404d8092004c287804d1c6e099c085404d8a1e0134024801300e21c44391804f1c66399c50783771c55013e03887150fda0124009865f0f06380c0288e3080230124012800f006a0044042805d055e0e0c0a981150b92036c38887150e461fb4030902b0d12013a030c04900c2414c880846720510186095865f0e961e0c813405d804a01240078011010a091415c803b00ba415c1ae8f7e80bb00d40248ce30e2a1fb402e905306ba3de202ec5150092197c3c18f7300a2412a01dc51d009a012400983e501b602a436780a3194e111c09b838106a5004601d8d270e2644d438b87f50e221c8c0078025048a012400882af0706054c07580db036a154c8178bb521ed004612280251a4e1c6436d803b00ba1bdc3889123013a05e439580112005017606188531fdd00ee007803b00b7054c030403b9a4e1c4c89a87190db61c443b7850f006a003c026802500920ae428e803b00b60f145b1844704da0e1c03b8f371ed6078c796405b8076003c0128d270e2644d438c86db0e221dbc287803504da016c0bc83e71255016e02482b90a3a143c01a804d00260f9c03b8b6302063cb432f817680a306b4426403b804a0174061400f804a0124009800f008600ec71a8e750a2a01c438b87f501560abc4f38e768077004c012800f009218dc38b87f5007638dc02882af051e16d40218e71014e24f2028c0490026003c01d8e371be6009428780431192382201dc025001e18dc38a87ed05da0bcc16f8051015604e415780130086012401d8dad07b2022c739403b8026010c01d805b0b3e02b41f080d900fd02b6515892b03fe01ac3ac86fb030207540ac9205041902ae0128013001e2792028c025001e01240098de50c6e1c5c3fa8def0cee37d4157805080b7004c05884db1ce5014600989e4801f0094122803500a2088438887190ede1b6c371800f200e0164780808521fe224c87981c921ce1b3429690fb08923dfa007c035004a014411087170fea1c6437b87110ede1c8c0428245009202ac007836d07b204ac30b9321200240a4263805b0a56315a007c051004a021401a82210e321bdc38b87f50156145438a87ed00920c6c00782af068e40b404083e11165003e0128051010a00d411085150e321bdc38b87f501561b8c0e580ad02f2003a056c6131ef102ae0248efb1d8219dc78182af0ff23a32040d1010d1e43d2028c051010209140128d270e2644d415780eb0e2e1fd4388879305e6)) (q (ReplayFast.packedGroup 6 0x3b400d815316e5001e1228083000e09e40a982ab055e0bcc01a866f064226dc0aa814f04b211e4016807912b5001e1228083055e0aac150815302aa053c00387df0f65001e1908fb915d500160008085003e010c56f8fb5006e18b2001c001000602dc00382ed05e609140a4800901da302400d815b148e001470e80c907fe0f9c6a9865f0089001600080b302f2003478b8f07145221f45058a45046621e451f85090b3a14a407f80048013000400381490006020c13582f3048a0024036800b001e38746fb8e0d00220f141f383e30052385470b8e19074236ec0d6865f03e10046000817d00ea005c066842f0d8638541bf8cbd0db1003e000808304d605e478b8f070a1214a49af872122461dac3ee854308f201bc84d8f0d072a3c3a005c001000e0524179824500163874207800100362a8406b84cb002a02fc10586191c3e00641e5898a801700040a4808304d605e478b8f070a124d7c390876b081e2a8400a806f04160f2c786400380060bcc5648001000e003c0a48003010609ac1798245001201b49468001005e018c00081791e2e3c1c9af872106c61dac4118f0c801300040a4829f055a00247068e0f1c3e14a41f74009800205240bc800b1e0e037c26240038002020c008801b220e001c13582f3048a05240078003251a0b8c422829f055a002422c819307c20dac0168053002637dc7068e171c1e0484084401380162912001c08305e6302400d824516e601b4156832b000611647db845306d60b4421f844103ae02840ce8857060e099426a831c8023001c000801b05e6020c008818b0416103c9568009038601b40348cb706fa05e401e40098002052414f82ad0012387470f8619017d00260008149001602fc0044011881e003c1798003002201b2007c001001d0046000815d035206bc78940038002052414f82ad000608c40058d50800f091449480fd000e24a414b80b701660a1c07983e707fa0e741b88a6b1259001e179800700262b2494680f3055a2172003c2f300262b2400980070056004401ad34d16f900ae0798315004b0ff449680b3050e03cc49381271265004e079840f1251004600080111f0d00360008179001a3c5a008c001003e4b7c021400f82be39ea001c0010006378a005c001029205e4196400980023e4c0f28f168007000473d8ea91d2a02ec75240018006004c12680010072245c08940019876009401a8001001e0024158800b089600aa007c0030012009401a828d044a1c643b5800f0e2644d436d8049056a0c54961801119fa05fc882808905d615142ff852326e500460128003009200249618035051a089438c876b001e1c4c89a86db056a0c5400890d8801f41d467e9098801700240128035186a002c11287190db6003c61d887b218900ae61a82250e221ccc0018013049a012482090a101aa434417b86c520460af44d98cb4804b00240008003089a4b0c3148025072a2912012c0090006000422692c3006a172438991350e321b6c02482b5062a0454005800f002315142ff852302fe02249b982ea801f2864873400b806a000c1108713226a1c6436d87110ede002484a850f212a09b483e40099876000c00480b3078a003c000800b00962a841d680b502fe300a005c0830026002c00780010012000c12682b1006a338c3888723009209ac13b8133007e2e2c1ec901e801730ec005400d878a009400d80728017020c0008009078a02cc2b6804900060ad4578800f04a200d467187110e4609ac00180131366043c0058b8b011a409431088c08017000c775825d118100269a3800f006a338c388914b0e460004001804900260934059808304d626cc11b827d065e01341b880110562002c0258009075a0254052914117120c2c1c690172042403c80e864f0056167401d83ab04fe011a005c003268e003c01a8ce30e2644d438c86e30e221ccc39187150a2a01240878133007e0c6c046900b0c42266c0bf853d0016003417580c7062e0a42008c00f0006004c126808304d626cc11b9347000200d402482b50a3e00440a98af107c601948a0864f0719004600180b30c5204f49a3800f006a338c38991350e2e1d1438c86e30e221ccc39185150092043c2ce80111716023481280e92016266c0bf838f0a7a0b2c30d82e90016003402a80c701220a42008d347002100260049286809b000c009824d046e26cc13d826b001e0004024839d1472282c02782b1009a02dc1c280bd008a006c0ed8d18809b0004007800300260e74505804f05624d1c01a8ce30e321b6c38887230e2a1454024810f00be04cc026803f0636406a027c003002609341ce8a2904564d1c02482b50c520c5444c8a4520e6033c073404d806a34046118fc2807f3afc0838eb88077167c1c780ee8057152c329838c804b1aa40dd40118a2a3bac75c8ee50cb205da007c0030092269400880030026093401a8ce30e321b6c388872300020ac4314805b001e0d8c041826b046e26cc0128617047e34045c58a15202500963148a530e7e09745c59012801f00041588003002218a45228257006a338c38b87f500920974007868f14720f840408677209500460018049134a000c0008035056218a40088395004a0f14578800f016615b467187170fea14547e185ff0502021c27083290baa02e47784025800200441ca80030562) (ReplayFast.packedGroup 4 0x3001a000400580050022006c126800f013600c407e80071f720d9c0a9819a8003004c48b800d00160014126809f000217cc0048a988003000415d82b502a600ca009c91705f200a45324011922e044c005824c801b245c005819f01660934115809f145224a45058a4503fe210c97e92c48017245c005804105f2002c123801f02c2023c0118fb90056009c18280e08017091c03d80dd004202cc5148233125207fc48b8899148a005400e800b115a2b2429d875d00361bac523847922b628f484d8a3b14d20064012838900ce2f0c20582890022085c30c82b30242056c18a80d1012628fa004c00f0026197c0064001802e32b4007800d0012196c0008c3f09c6263a000c001193900ae0eb8082805334bc041402598d2020a011c0f10105007e8a38082803300047cd401780023e6200ac0011f45004e0008fa08023000474b400f80023e5a006c0011f49002e0008f84801300047d34005800609340418237000a1d2417c800106520574193801b052e1d2418a8039004617cc3e7893714ee28d4512812902e24604060875c800f04a410b40058006245c00080050562000c18a869501e6103c01240058002000c12687cf022629fc7d28fa70cb23e82001c24b00060abc1558005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29662 : (runProg 6 (evenMask 217) (s29662,get4 s29662 0) p29662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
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
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h84 h86 h88 h90 h96 h104 h106 h110 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R (R Z7392 u110 110) u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R (R Z5324 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2059 104),(R Z6091 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4278 u22 22) u86 86),Z7661,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5432 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6210 u82 82),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3248 127),Z6889,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4890,(R (R Z7850 u110 110) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1478,(R Z5764 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2537 113),Z6446,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R (R Z7034 u116 116) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z586,(R Z5034 u76 76),Z586,Z586⟩,⟨Z1798,Z5968,Z1798,Z1798⟩,⟨(R u63 Z2814 63),(R Z6592 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R Z7171 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7450 u116 116),(R u65 Z25 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5359 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2078 104),Z6120,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u44 Z3091 44),Z6768,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4574 u36 36),(R Z7695 u118 118),(R u1 Z213 1)⟩,⟨(R u90 Z1317 90),(R Z5606 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2352,Z6242,Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z6911 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5795,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2594,(R Z6483 u116 116),Z2594,Z2594⟩,⟨Z3505,(R Z7064 u110 110),Z3505,Z3505⟩⟩,⟨⟨Z671,(R (R (R Z5078 u22 22) u36 36) u86 86),Z671,Z671⟩,⟨Z1873,Z5999,Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6624 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3724,(R (R Z7234 u82 82) u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4072 u76 76),(R Z7595 u118 118),(R u1 Z44 1)⟩,⟨Z962,(R (R (R Z5378 u22 22) u36 36) u86 86),Z962,Z962⟩,⟨(R u106 Z2113 106),(R Z6154 u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3154 127),Z6821,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z265,(R (R Z4740 u76 76) u96 96),(R Z7732 u118 118),Z265⟩,⟨Z1344,Z5679,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6282 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z6968 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z481 u42 42),(R Z4979 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1629,Z5824,Z1629,Z1629⟩,⟨(R (R Z2670 u20 20) u36 36),Z6534,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3579,Z7108,Z3579,Z3579⟩⟩,⟨⟨Z714,(R Z5149 u36 36),Z714,Z714⟩,⟨Z1922,Z6028,Z1922,Z1922⟩,⟨Z2935,(R (R Z6692 u110 110) u116 116),Z2935,Z2935⟩,⟨Z3756,(R (R Z7263 u82 82) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4176,Z7637,(R u1 Z102 1)⟩,⟨(R Z1070 u86 86),(R (R Z5396 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2198 44),(R Z6182 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3198,(R Z6845 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4796 u22 22) u86 86),(R (R Z7791 u110 110) u116 116),(R u15 Z302 15)⟩,⟨Z1400,(R Z5739 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6346,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z6991,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5010 u76 76) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1737 u42 42),Z5871,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2745 113),(R Z6563 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,Z7129,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z745 79),Z5180,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1951 104),Z6062,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u90 Z2995 90),Z6713,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3795,(R Z7341 u118 118),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3845,(R Z7397 u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2063 104),(R Z6096 u118 118),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3057 127),(R Z6746 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4297 u22 22) u86 86),Z7666,(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R Z5465 u36 36),Z1235,Z1235⟩,⟨Z2304,(R (R Z6219 u82 82) u110 110),Z2304,Z2304⟩,⟨(R u127 Z3252 127),Z6893,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4897,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1490,(R Z5777 u36 36),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6454,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,(R Z7041 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z622 15),(R Z5045 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z5980,Z1809,Z1809⟩,⟨(R u127 Z2837 127),Z6598,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,(R Z7178 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R (R Z7483 u110 110) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2082 104),Z6130,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6785,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),Z4634,(R Z7703 u118 118),(R u65 Z227 65)⟩,⟨(R u90 Z1324 90),Z5622,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2362,Z6250,Z2362,Z2362⟩,⟨(R u63 Z3270 63),(R Z6916 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1545 90),Z5805,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),Z6492,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7070,Z3536,Z3536⟩⟩,⟨⟨Z688,(R (R Z5083 u22 22) u86 86),Z688,Z688⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6658 u110 110),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3730,(R Z7238 u82 82),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u76 76),(R Z7608 u110 110),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R (R Z5382 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2171 106),(R Z6159 u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3165 127),(R Z6827 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4750 u76 76),(R Z7744 u110 110),(R Z273 u22 22)⟩,⟨Z1363,Z5707,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6288 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z6973,Z3321,Z3321⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4987 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5831,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6539,Z2700,Z2700⟩,⟨Z3591,(R Z7114 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R Z721 u110 110),(R Z5155 u36 36),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1930,(R Z6034 u82 82),Z1930,Z1930⟩,⟨(R u113 Z2952 113),(R Z6698 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,(R (R Z7281 u82 82) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4255 u22 22) u86 86),Z7642,(R u65 Z116 65)⟩,⟨Z1075,(R (R Z5406 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2231,(R Z6188 u82 82),Z2231,Z2231⟩,⟨(R Z3225 u118 118),(R Z6860 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z4829,(R Z7796 u118 118),(R u15 Z317 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5746 u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z6411,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R Z6999 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5017 u36 36) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 Z1755 106),(R Z5938 u110 110),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2761,Z6568,Z2761,Z2761⟩,⟨Z3637,Z7136,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z749 79),Z5186,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6067,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u106 Z3005 106),Z6720,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3810,Z7345,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7425,(R u1 Z15 1)⟩,⟨Z811,(R (R Z5348 u22 22) u86 86),Z811,Z811⟩,⟨(R u104 Z2068 104),(R Z6102 u82 82),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3071,(R Z6752 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4306 u22 22) u86 86),(R (R Z7683 u110 110) u118 118),(R u84 Z186 84)⟩,⟨(R Z1260 u26 26),(R Z5471 u36 36),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R (R Z6224 u82 82) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3256 127),Z6900,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4910 u76 76) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1497,(R Z5782 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6459,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R Z7045 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),(R Z5052 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1815,Z5988,Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z6607,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3688,(R (R Z7223 u82 82) u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3986 u22 22) u86 86),Z7567,(R u1 Z36 1)⟩,⟨(R Z939 u20 20),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2099,Z6135,Z2099,Z2099⟩,⟨(R u63 Z3127 63),Z6810,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4708,(R Z7710 u118 118),(R u65 Z238 65)⟩,⟨(R u90 Z1333 90),Z5650,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2369 u42 42),Z6256,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3274 63),Z6923,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5809,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6512,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7081,Z3543,Z3543⟩⟩,⟨⟨Z692,(R (R Z5087 u22 22) u86 86),Z692,Z692⟩,⟨Z1899,(R Z6018 u116 116),Z1899,Z1899⟩,⟨(R u49 Z2917 49),(R Z6663 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3737,(R (R Z7245 u82 82) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4112 u76 76),Z7622,(R Z87 u82 82)⟩,⟨Z1038,(R (R Z5387 u22 22) u86 86),Z1038,Z1038⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6166,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3185,Z6831,Z3185,Z3185⟩⟩,⟨⟨Z291,(R (R Z4787 u22 22) u86 86),(R Z7757 u118 118),Z291⟩,⟨Z1369,(R Z5717 u96 96),Z1369,Z1369⟩,⟨(R u44 Z2467 44),Z6310,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3326,(R Z6979 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4991 u76 76) u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),Z6548,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3602,Z7118,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z730 15),Z5160,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z6040,Z1934,Z1934⟩,⟨Z2966,(R (R Z6703 u116 116) u118 118),Z2966,Z2966⟩,⟨Z3765,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4267 u22 22) u86 86),(R Z7648 u110 110),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z5410 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R Z6195 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6879 u110 110) u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4857 u96 96),(R Z7814 u110 110),(R u79 Z340 79)⟩,⟨(R u84 Z1429 84),(R Z5752 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2529 113),Z6418,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,Z7008,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z574 44),(R Z5023 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1765,Z5955,Z1765,Z1765⟩,⟨(R Z2775 u22 22),Z6578,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,(R Z7148 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5314 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1999 u40 40),Z6072,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u90 Z3009 90),(R Z6728 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3816,Z7353,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7441 u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2073 104),Z6108,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u44 Z3085 44),(R (R Z6760 u82 82) u110 110),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4464,(R Z7687 u118 118),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),(R Z5600 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2345 u110 110),(R Z6230 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),(R Z6906 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4916 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1504,(R Z5788 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6472,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7052 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5073 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1851 104),Z5994,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,(R Z6618 u116 116),Z2855,Z2855⟩,⟨Z3703,(R Z7228 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7585 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R (R (R Z5373 u22 22) u36 36) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2107 u42 42),Z6140,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3140 63),Z6817,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z249,Z4732,(R (R Z7728 u110 110) u118 118),Z249⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5672,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2374 u42 42),Z6270,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3295 127),Z6936,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z459,(R (R (R Z4951 u22 22) u76 76) u86 86),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5814,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R Z6526 u118 118),Z2652,Z2652⟩,⟨Z3561,(R Z7103 u110 110),Z3561,Z3561⟩⟩,⟨⟨Z702,(R Z5144 u96 96),Z702,Z702⟩,⟨Z1917,(R Z6023 u118 118),Z1917,Z1917⟩,⟨(R u49 Z2927 49),Z6670,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3745,(R (R Z7253 u82 82) u110 110),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4126 u22 22) u86 86),(R Z7631 u116 116),(R u1 Z91 1)⟩,⟨Z1063,(R (R Z5392 u22 22) u86 86),Z1063,Z1063⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6172 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3194,(R Z6837 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4791 u22 22) u86 86),(R (R Z7766 u116 116) u118 118),(R Z297 u86 86)⟩,⟨Z1390,(R Z5723 u96 96),Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z6318,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,Z6984,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5004 u76 76) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5859,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6558 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z7124 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z741 15),Z5166,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1944,Z6052,Z1944,Z1944⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6708 u116 116),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3773,Z7331,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4273 u22 22) u36 36) u86 86),Z7652,Z139⟩,⟨(R u88 Z1158 88),(R (R Z5414 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2252 44),(R Z6200 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3238 63),(R Z6883 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z353,Z4872,(R (R Z7837 u110 110) u116 116),Z353⟩,⟨Z1464,(R Z5759 u36 36),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z6438 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7024 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u44 Z580 44),(R Z5027 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1788 u36 36),(R Z5962 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u22 22),(R Z6587 u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3651,(R (R Z7167 u110 110) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5318 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2007 104),(R Z6087 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),Z6733,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3827,(R Z7366 u110 110),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R (R Z7393 u110 110) u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z5325 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2060 104),(R Z6092 u116 116),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3050 127),Z6740,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4282 u22 22) u86 86),(R Z7663 u110 110),(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5441,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2295,(R Z6211 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z6890,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4891,(R (R Z7851 u110 110) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1480,(R Z5766 u36 36),Z1480,Z1480⟩,⟨(R u113 Z2538 113),Z6447,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7035 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z618,(R Z5035 u76 76),Z618,Z618⟩,⟨Z1799,Z5970,Z1799,Z1799⟩,⟨(R u63 Z2815 63),(R Z6594 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R Z7172 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7451 u118 118),(R u65 Z27 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5360 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2079 104),Z6122,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6776 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4581 u36 36),Z7696,(R u65 Z221 65)⟩,⟨(R u90 Z1318 90),(R Z5613 u36 36),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2356,Z6244,Z2356,Z2356⟩,⟨(R u63 Z3267 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5802,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),(R Z6484 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R Z7065 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z676,(R (R Z5079 u22 22) u86 86),Z676,Z676⟩,⟨Z1874,Z6000,Z1874,Z1874⟩,⟨(R (R Z2883 u24 24) u40 40),Z6626,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3725,(R (R Z7235 u82 82) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4080 u76 76) u96 96),Z7596,(R u1 Z45 1)⟩,⟨Z969,(R (R (R Z5379 u22 22) u36 36) u86 86),Z969,Z969⟩,⟨(R u106 Z2116 106),(R Z6155 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3162 127),Z6823,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4742 u76 76),(R Z7738 u116 116),(R Z270 u22 22)⟩,⟨Z1355,Z5683,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6283 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6970,Z3318,Z3318⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4980 u76 76) u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1630 u24 24),Z5826,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6535,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3582,Z7109,Z3582,Z3582⟩⟩,⟨⟨Z718,(R Z5151 u36 36),Z718,Z718⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R (R Z7268 u82 82) u110 110),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4184,(R Z7639 u110 110),(R u1 Z103 1)⟩,⟨(R Z1071 u86 86),(R (R Z5403 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2215,(R Z6183 u82 82),Z2215,Z2215⟩,⟨Z3200,(R Z6846 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4797 u22 22) u86 86),(R (R Z7792 u110 110) u118 118),(R u15 Z305 15)⟩,⟨Z1401,(R Z5741 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6348,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,Z6993,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5011 u76 76) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1749 106),Z5882,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2750 u118 118),(R Z6564 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3632,(R Z7133 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z746 79),Z5182,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1954 104),Z6063,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6714 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,⟨Z3797,Z7342,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,Z7413,(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5342 u22 22) u36 36) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2064 104),Z6098,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3061 127),Z6747,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4298 u22 22) u86 86),(R Z7674 u110 110),(R (R Z167 u20 20) u36 36)⟩,⟨Z1247,(R Z5467 u36 36),Z1247,Z1247⟩,⟨Z2316,(R (R Z6220 u82 82) u110 110),Z2316,Z2316⟩,⟨(R u127 Z3253 127),(R Z6897 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4900,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1494,(R Z5778 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6455,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R Z7042 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z630 15),(R Z5047 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1812,Z5982,Z1812,Z1812⟩,⟨(R u127 Z2840 127),Z6599,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3682,(R Z7192 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R (R Z7486 u116 116) u118 118),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z5364 u22 22) u86 86) u96 96),Z917,Z917⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6789 u110 110),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4688,Z7704,(R u65 Z232 65)⟩,⟨(R u90 Z1326 90),Z5623,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2363,Z6253,Z2363,Z2363⟩,⟨(R u63 Z3271 63),Z6920,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5806,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2610 49),Z6494,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,Z7072,Z3538,Z3538⟩⟩,⟨⟨Z689,(R (R Z5084 u22 22) u86 86),Z689,Z689⟩,⟨Z1894,(R Z6014 u110 110),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6659 u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3732,(R Z7239 u82 82),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u76 76),(R Z7609 u116 116),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5384 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u106 Z2172 106),(R Z6160 u116 116),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3166 127),Z6828,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z277,(R (R Z4752 u22 22) u86 86),(R Z7745 u116 116),Z277⟩,⟨Z1364,(R (R Z5708 u36 36) u96 96),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6290,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,Z6974,Z3322,Z3322⟩⟩,⟨⟨(R u90 Z491 90),(R Z4988 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5833,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),Z6540,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3595,(R Z7115 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z722 u110 110),(R Z5156 u36 36),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1931,(R Z6035 u82 82),Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R Z6699 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,(R (R (R Z7287 u82 82) u110 110) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4262 u22 22) u86 86),Z7643,(R u65 Z117 65)⟩,⟨Z1129,(R (R Z5407 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2236 u108 108),(R Z6190 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3226 u110 110),(R Z6861 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z320 15),Z4836,(R Z7805 u116 116),(R u15 Z320 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5748 u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6412,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z7000,Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5019 u36 36) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u106 Z1756 106),(R Z5942 u116 116),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2765,Z6570,Z2765,Z2765⟩,⟨Z3639,Z7139,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z750 79),Z5188,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u90 Z3006 90),Z6721,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3811,(R Z7349 u110 110),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7431 u116 116),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2069 104),(R Z6103 u82 82),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u44 Z3079 44),(R Z6753 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4307 u22 22) u86 86),(R Z7684 u110 110),(R Z189 u76 76)⟩,⟨(R u90 Z1262 90),(R Z5472 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2342 u110 110),(R (R Z6226 u82 82) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3257 127),(R Z6901 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4911 u36 36) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1499,(R Z5783 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6460,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R (R Z7049 u82 82) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),(R Z5053 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,Z5990,Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z6608,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R (R Z7225 u82 82) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,Z7568,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2102,Z6136,Z2102,Z2102⟩,⟨(R u63 Z3128 63),(R Z6814 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4716,Z7711,(R u65 Z239 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5654 u96 96),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2370 u42 42),Z6260,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3291 127),(R Z6928 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5810,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6520 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,Z7095,Z3553,Z3553⟩⟩,⟨⟨Z693,Z5136,Z693,Z693⟩,⟨Z1905,(R Z6019 u116 116),Z1905,Z1905⟩,⟨(R u49 Z2920 49),(R Z6664 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R (R Z7246 u82 82) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4116 u76 76),(R (R Z7627 u110 110) u116 116),Z88⟩,⟨(R Z1045 u22 22),(R (R Z5388 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6167,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3186,Z6833,Z3186,Z3186⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4788 u22 22) u86 86) u96 96),(R (R Z7763 u110 110) u116 116),(R Z294 u86 86)⟩,⟨Z1377,(R Z5720 u96 96),Z1377,Z1377⟩,⟨(R Z2478 u40 40),Z6311,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3327,(R Z6980 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z5000 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5856,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2713 49),(R Z6554 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3613,Z7119,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z732 15),Z5161,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,Z6042,Z1941,Z1941⟩,⟨(R Z2986 u42 42),(R (R Z6704 u116 116) u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3767,(R (R Z7291 u82 82) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7649 u116 116),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R Z5411 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z6880 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4859 u36 36),(R (R Z7815 u116 116) u118 118),(R u79 Z343 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5755 u36 36),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2530 113),Z6426,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3415,(R Z7012 u110 110),Z3415,Z3415⟩⟩,⟨⟨Z576,(R Z5024 u76 76),Z576,Z576⟩,⟨Z1783,Z5956,Z1783,Z1783⟩,⟨(R Z2776 u22 22),Z6579,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3645,(R Z7149 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5315 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z6079,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6729 u118 118),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,⟨Z3817,(R Z7358 u110 110),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7444,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2074 104),Z6112,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3086,(R (R Z6761 u82 82) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z201 1),(R Z4470 u96 96),Z7689,(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),(R Z5603 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2347,(R Z6231 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3262 127),(R Z6907 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z406,(R Z4917 u76 76),Z406,Z406⟩,⟨Z1510,Z5790,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R Z6477 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z7055,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5075 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1857 104),Z5995,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2859,(R Z6619 u116 116),Z2859,Z2859⟩,⟨Z3704,(R Z7229 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7586 u118 118),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5374 u22 22) u36 36) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2108 u42 42),Z6146,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3151 127),Z6818,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z256,(R Z4733 u76 76),(R Z7729 u110 110),Z256⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5675,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R Z6943 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z460,(R Z4953 u76 76),Z460,Z460⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5815,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R Z6528 u118 118),Z2658,Z2658⟩,⟨Z3572,(R Z7104 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z705,(R Z5146 u96 96),Z705,Z705⟩,⟨Z1918,(R Z6024 u118 118),Z1918,Z1918⟩,⟨(R u49 Z2929 49),Z6672,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3746,(R (R Z7254 u82 82) u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4127 u22 22) u86 86),(R Z7632 u118 118),(R u1 Z92 1)⟩,⟨Z1064,(R (R Z5393 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2189,(R Z6174 u82 82),Z2189,Z2189⟩,⟨Z3195,Z6838,Z3195,Z3195⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4793 u22 22) u86 86),(R Z7767 u116 116),(R Z298 u86 86)⟩,⟨Z1392,(R Z5724 u96 96),Z1392,Z1392⟩,⟨(R u49 Z2510 49),Z6328,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R Z6988 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5007 u76 76) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5864,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6559 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R Z7125 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z742 79),Z5168,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1946 u40 40),Z6054,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6710 u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3774,Z7333,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z7656 u110 110),Z141⟩,⟨(R u88 Z1161 88),(R (R Z5415 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2261 44),(R Z6202 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3241 63),(R Z6884 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z354,Z4875,(R (R Z7840 u116 116) u118 118),Z354⟩,⟨Z1465,(R Z5760 u36 36),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z6440 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R (R Z7031 u110 110) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u44 Z581 44),(R Z5028 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1789 u36 36),(R Z5963 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,(R Z6588 u110 110),Z2806,Z2806⟩,⟨Z3661,(R (R Z7168 u110 110) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5319 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R Z6088 u110 110),Z2029,Z2029⟩,⟨(R u63 Z3025 63),Z6735,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3829,(R Z7368 u118 118),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R Z7394 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R Z5326 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2061 104),(R Z6094 u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3051 127),(R Z6744 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4290 u22 22) u86 86),(R Z7664 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5445,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2300,(R Z6212 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3250 127),Z6891,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4893,(R (R Z7852 u116 116) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1481,(R Z5774 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2540 113),Z6448,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7036 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z619 15),(R Z5042 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1800,Z5978,Z1800,Z1800⟩,⟨(R u63 Z2826 63),(R Z6595 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,(R Z7176 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,Z7452,(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5361 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2080 104),Z6123,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3119 u116 116),Z6781,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4584 u36 36),(R Z7701 u110 110),(R u65 Z225 65)⟩,⟨(R u90 Z1320 90),(R Z5615 u36 36),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2357,Z6246,Z2357,Z2357⟩,⟨(R u63 Z3268 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1532 90),Z5803,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),(R Z6486 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,(R Z7066 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z677,(R (R Z5080 u22 22) u86 86),Z677,Z677⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R (R Z2884 u24 24) u40 40),Z6627,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3726,(R (R Z7236 u82 82) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4084 u36 36) u76 76),(R Z7601 u110 110),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2135,(R Z6156 u110 110),Z2135,Z2135⟩,⟨(R u127 Z3163 127),(R Z6825 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4747 u76 76),(R Z7739 u118 118),(R Z271 u22 22)⟩,⟨Z1356,Z5701,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6284 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4983 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1631 u24 24),Z5828,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6536,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3585,Z7110,Z3585,Z3585⟩⟩,⟨⟨(R Z719 u110 110),(R Z5152 u36 36),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1924,Z6031,Z1924,Z1924⟩,⟨(R u113 Z2946 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,(R (R Z7269 u82 82) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R Z7640 u116 116),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z5404 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2229,(R Z6184 u82 82),Z2229,Z2229⟩,⟨Z3201,Z6847,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4798 u22 22) u86 86),(R Z7793 u110 110),(R u15 Z308 15)⟩,⟨Z1404,(R Z5743 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2522 49),Z6404,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,(R Z6997 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5015 u36 36) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1752 106),Z5890,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2755,Z6566,Z2755,Z2755⟩,⟨Z3633,(R Z7134 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z747 79),Z5183,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨(R u106 Z3003 106),Z6718,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3799,Z7343,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,Z7422,(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R (R Z5343 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2065 104),Z6099,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3062 127),(R Z6748 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4299 u22 22) u86 86),(R Z7676 u118 118),(R u84 Z177 84)⟩,⟨Z1248,(R Z5468 u36 36),Z1248,Z1248⟩,⟨Z2317,(R (R Z6222 u82 82) u116 116),Z2317,Z2317⟩,⟨(R u127 Z3254 127),(R Z6898 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z390,(R (R (R Z4905 u22 22) u76 76) u86 86),Z390,Z390⟩,⟨Z1495,(R Z5779 u36 36),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6456,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7043 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z631 15),(R Z5049 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1813,Z5984,Z1813,Z1813⟩,⟨(R u127 Z2841 127),Z6600,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3684,(R Z7216 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7487 u116 116),(R u65 Z34 65)⟩,⟨Z934,(R (R (R Z5365 u22 22) u86 86) u96 96),Z934,Z934⟩,⟨Z2095,Z6132,Z2095,Z2095⟩,⟨(R (R Z3123 u108 108) u116 116),Z6806,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4692,(R Z7708 u110 110),(R u65 Z233 65)⟩,⟨(R u90 Z1327 90),Z5630,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2364,Z6254,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z6921,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨(R u113 Z2632 113),Z6495,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,Z7073,Z3540,Z3540⟩⟩,⟨⟨Z690,(R (R Z5085 u22 22) u86 86),Z690,Z690⟩,⟨Z1896,(R Z6015 u110 110),Z1896,Z1896⟩,⟨Z2912,(R Z6660 u110 110),Z2912,Z2912⟩,⟨Z3733,(R Z7242 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4100 u76 76),Z7611,(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5385 u22 22) u86 86),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u106 Z2182 106),(R Z6163 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3175,Z6829,Z3175,Z3175⟩⟩,⟨⟨Z282,(R Z4757 u96 96),(R Z7746 u118 118),Z282⟩,⟨Z1366,(R (R Z5713 u36 36) u96 96),Z1366,Z1366⟩,⟨Z2454,Z6291,Z2454,Z2454⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨(R u106 Z492 106),(R Z4989 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5834,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6546,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z7116 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R Z723 u110 110),Z5157,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1932,(R Z6036 u82 82),Z1932,Z1932⟩,⟨(R u113 Z2958 113),(R Z6700 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3763,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4263 u22 22) u86 86),Z7644,(R u65 Z118 65)⟩,⟨Z1141,(R (R Z5408 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2237 u108 108),(R Z6192 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3227 u110 110) u118 118),Z6862,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4850 u96 96),(R (R Z7812 u110 110) u116 116),(R u79 Z331 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5749 u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2527 113),Z6414,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,Z7001,Z3399,Z3399⟩⟩,⟨⟨Z567,(R (R Z5020 u36 36) u76 76),Z567,Z567⟩,⟨(R u106 Z1758 106),Z5950,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2767,Z6571,Z2767,Z2767⟩,⟨Z3641,(R Z7141 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z751 79),Z5189,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,Z6070,Z1989,Z1989⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6723,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,⟨Z3813,(R Z7350 u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7433,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2070 104),(R Z6104 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3080,(R Z6754 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z194,(R (R Z4310 u22 22) u86 86),(R (R Z7685 u116 116) u118 118),Z194⟩,⟨(R u90 Z1264 90),Z5484,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2343 u110 110),(R (R Z6227 u82 82) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3258 127),(R Z6904 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4912 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1500,(R Z5784 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z6464,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R Z7050 u82 82) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),(R Z5054 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),Z5991,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2850 127),(R Z6615 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,(R Z7226 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4052 u76 76),Z7577,(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5371 u22 22) u86 86) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2104 u42 42),Z6138,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3136 63),(R Z6815 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z244,Z4720,(R Z7719 u110 110),Z244⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5661 u96 96),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2371 u42 42),Z6262,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3292 127),(R Z6930 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5812,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6521 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,Z7097,Z3557,Z3557⟩⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨Z1906,(R Z6020 u116 116),Z1906,Z1906⟩,⟨(R u49 Z2921 49),(R Z6667 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,(R Z7247 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4120 u76 76),(R Z7629 u110 110),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R (R Z5389 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6168,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3188,(R Z6835 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z295,(R (R (R Z4789 u22 22) u36 36) u86 86),(R (R Z7764 u110 110) u118 118),Z295⟩,⟨Z1388,(R Z5721 u96 96),Z1388,Z1388⟩,⟨(R u104 Z2500 104),Z6312,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3351,Z6981,Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R (R Z5002 u36 36) u76 76) u96 96),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5857,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6555 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3614,Z7120,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z735 15),Z5163,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,Z6050,Z1942,Z1942⟩,⟨(R Z2987 u26 26),(R Z6706 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3769,(R (R Z7292 u82 82) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z7650 u118 118),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z5412 u22 22) u86 86),Z1155,Z1155⟩,⟨(R u44 Z2248 44),(R Z6198 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3235 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4870,(R Z7816 u116 116),(R u79 Z344 79)⟩,⟨Z1447,(R Z5756 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6428,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7013 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z577,(R Z5025 u76 76),Z577,Z577⟩,⟨(R Z1786 u36 36),Z5958,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u22 22),Z6580,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3647,(R Z7150 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2002 u40 40),Z6080,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6730,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,⟨Z3823,(R Z7360 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7445,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5354 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2075 104),Z6118,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u44 Z3087 44),(R (R Z6762 u82 82) u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4548 u96 96),(R Z7693 u110 110),(R u1 Z206 1)⟩,⟨Z1287,(R Z5604 u96 96),Z1287,Z1287⟩,⟨Z2350,(R Z6232 u82 82),Z2350,Z2350⟩,⟨(R u127 Z3263 127),(R Z6908 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4919 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1516,Z5791,Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6480 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,Z7058,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5076 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5996,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2860,(R Z6620 u116 116),Z2860,Z2860⟩,⟨Z3706,(R Z7230 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7593 u110 110),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2110 106),Z6147,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),Z6819,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z260,(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R Z7730 u116 116) u118 118),Z260⟩,⟨Z1341,Z5677,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6278 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),Z6960,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z470,(R (R Z4955 u76 76) u96 96),Z470,Z470⟩,⟨(R Z1627 u24 24),Z5816,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2668 u36 36),Z6530,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,Z7106,Z3575,Z3575⟩⟩,⟨⟨Z708,(R Z5147 u96 96),Z708,Z708⟩,⟨Z1919,Z6026,Z1919,Z1919⟩,⟨(R u49 Z2930 49),(R (R Z6690 u110 110) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3747,(R (R Z7255 u82 82) u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,Z7633,(R u1 Z100 1)⟩,⟨Z1065,(R (R Z5394 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u44 Z2191 44),(R Z6175 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3196,Z6840,Z3196,Z3196⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4794 u22 22) u86 86),(R Z7768 u118 118),(R Z299 u86 86)⟩,⟨Z1393,(R Z5728 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z6336 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z6989 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5008 u76 76) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1735 u36 36),Z5865,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6560 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7126 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1948 u40 40),Z6055,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6711 u118 118),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3793,Z7335,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4275 u22 22) u36 36) u86 86),(R Z7658 u118 118),Z146⟩,⟨(R u88 Z1162 88),(R (R Z5416 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z6203 u82 82),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u63 Z3244 63),Z6885,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z364,Z4877,(R Z7842 u118 118),Z364⟩,⟨Z1470,(R Z5762 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z6444 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R (R Z7032 u110 110) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u44 Z584 44),(R Z5030 u76 76),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1791,(R Z5964 u82 82),Z1791,Z1791⟩,⟨(R u63 Z2808 63),(R Z6590 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R Z7169 u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5322 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2057 104),(R Z6089 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3031 63),Z6736,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3830,Z7369,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3843,(R (R Z7395 u116 116) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),(R (R Z5340 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2062 104),(R Z6095 u118 118),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3056 127),(R Z6745 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4294 u22 22) u86 86),(R Z7665 u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5462 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2303,(R (R Z6218 u82 82) u110 110),Z2303,Z2303⟩,⟨(R u127 Z3251 127),Z6892,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4894,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1482,(R Z5775 u36 36),Z1482,Z1482⟩,⟨Z2541,Z6453,Z2541,Z2541⟩,⟨Z3460,(R Z7037 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z621 15),(R Z5043 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z5979,Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R Z6596 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3672,(R Z7177 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7465 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5362 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2081 104),Z6128,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3120 u108 108),Z6783,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z4616,(R Z7702 u116 116),(R u65 Z226 65)⟩,⟨(R u90 Z1321 90),Z5617,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1533 90),Z5804,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),Z6490,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z7067,Z3524,Z3524⟩⟩,⟨⟨Z682,(R (R Z5082 u22 22) u86 86),Z682,Z682⟩,⟨Z1892,Z6007,Z1892,Z1892⟩,⟨(R (R Z2885 u24 24) u40 40),Z6628,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3729,(R Z7237 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u76 76),Z7604,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2170 106),(R Z6158 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),(R Z6826 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4749 u76 76),Z7740,(R Z272 u22 22)⟩,⟨Z1361,Z5704,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4986 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5829,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6538,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩,⟨⟨(R Z720 u110 110),(R Z5153 u36 36),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1929,Z6032,Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,(R (R Z7270 u82 82) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4254 u22 22) u86 86),(R Z7641 u118 118),(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),(R (R Z5405 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2230,(R Z6186 u82 82),Z2230,Z2230⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6859 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4827 u96 96),(R (R Z7794 u116 116) u118 118),(R u15 Z309 15)⟩,⟨Z1413,(R Z5745 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z6998 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5016 u36 36) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1753 106),Z5915,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2756,Z6567,Z2756,Z2756⟩,⟨Z3635,(R Z7135 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z748 79),Z5185,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1963 104),Z6066,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u90 Z3004 90),Z6719,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3800,Z7344,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,Z7424,(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5344 u22 22) u86 86),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2067 104),Z6100,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3063 127),(R Z6751 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4302 u22 22) u86 86),(R (R Z7682 u110 110) u116 116),(R u84 Z183 84)⟩,⟨(R Z1259 u26 26),(R Z5469 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R (R Z6223 u82 82) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3255 127),(R Z6899 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4908 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1496,(R Z5781 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2545 49),Z6458,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,(R Z7044 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),(R Z5050 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,Z5986,Z1814,Z1814⟩,⟨(R u127 Z2846 127),Z6606,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3686,(R Z7217 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R Z7488 u118 118),Z35⟩,⟨Z935,(R (R (R Z5367 u22 22) u86 86) u96 96),Z935,Z935⟩,⟨Z2096,Z6134,Z2096,Z2096⟩,⟨Z3124,Z6808,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z237 65),Z4696,(R Z7709 u116 116),(R u65 Z237 65)⟩,⟨(R u90 Z1330 90),Z5648,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2368,Z6255,Z2368,Z2368⟩,⟨(R u63 Z3273 63),Z6922,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5808,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6496,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7079 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z691,(R (R Z5086 u22 22) u86 86),Z691,Z691⟩,⟨Z1897,(R Z6016 u110 110),Z1897,Z1897⟩,⟨(R u49 Z2914 49),(R Z6662 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3735,(R (R Z7244 u82 82) u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u76 76),(R Z7619 u110 110),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5386 u22 22) u86 86),Z1023,Z1023⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6164 u118 118),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3177,Z6830,Z3177,Z3177⟩⟩,⟨⟨Z288,(R (R Z4784 u22 22) u86 86),Z7747,Z288⟩,⟨Z1367,(R (R Z5715 u36 36) u96 96),Z1367,Z1367⟩,⟨(R u44 Z2466 44),Z6292,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3325,(R Z6978 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4990 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,Z7117,Z3598,Z3598⟩⟩,⟨⟨(R u15 Z728 15),Z5159,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z6038,Z1933,Z1933⟩,⟨Z2965,(R (R Z6702 u116 116) u118 118),Z2965,Z2965⟩,⟨Z3764,(R (R Z7289 u82 82) u110 110),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4266 u22 22) u86 86),Z7646,(R u65 Z126 65)⟩,⟨Z1142,(R (R Z5409 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2238 u108 108),(R Z6194 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z6878 u110 110) u116 116),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4855 u96 96),(R (R Z7813 u110 110) u118 118),(R u79 Z335 79)⟩,⟨(R u90 Z1424 90),(R Z5750 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2528 113),Z6416,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z7006 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u44 Z569 44),(R Z5021 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨Z2774,Z6572,Z2774,Z2774⟩,⟨Z3642,Z7144,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z752 79),Z5192,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1990,Z6071,Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R Z6727 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3814,(R Z7351 u118 118),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7434,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2071 104),Z6106,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u44 Z3083 44),(R Z6756 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4428 u96 96),(R Z7686 u116 116),(R u1 Z195 1)⟩,⟨(R u90 Z1265 90),(R Z5599 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2344 u110 110),(R (R Z6228 u82 82) u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),(R Z6905 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4915 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1503,(R Z5785 u36 36),Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z6470,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z7051 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),(R Z5056 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1848,Z5992,Z1848,Z1848⟩,⟨(R u127 Z2852 127),(R Z6616 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R Z7227 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7584 u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2105 u42 42),Z6139,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3137 63),(R Z6816 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z247,Z4724,(R (R Z7727 u110 110) u116 116),Z247⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5670 u36 36),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2372,Z6264,Z2372,Z2372⟩,⟨(R u127 Z3293 127),Z6931,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z455,(R (R (R Z4950 u22 22) u76 76) u86 86),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5813,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2645 u116 116),(R Z6522 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3560,Z7098,Z3560,Z3560⟩⟩,⟨⟨Z695,(R Z5139 u96 96),Z695,Z695⟩,⟨Z1911,(R Z6022 u118 118),Z1911,Z1911⟩,⟨(R u49 Z2926 49),(R Z6668 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3742,(R Z7249 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4125 u22 22) u86 86),(R (R Z7630 u116 116) u118 118),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),(R (R Z5391 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6170 u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3191,(R Z6836 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4790 u22 22) u86 86),(R Z7765 u110 110),(R Z296 u86 86)⟩,⟨Z1389,(R Z5722 u96 96),Z1389,Z1389⟩,⟨(R (R Z2503 u108 108) u110 110),Z6316,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3352,Z6982,Z3352,Z3352⟩⟩,⟨⟨Z512,(R (R Z5003 u76 76) u96 96),Z512,Z512⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,⟨(R u49 Z2718 49),(R Z6556 u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,Z7122,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z739 15),Z5164,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1943,Z6051,Z1943,Z1943⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6707 u116 116),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3771,(R Z7330 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4272 u22 22) u86 86) u96 96),Z7651,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R (R Z5413 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2249 44),(R Z6199 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3237 63),(R Z6882 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4871,(R Z7817 u118 118),(R u79 Z346 79)⟩,⟨Z1452,(R Z5757 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z6436 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z7014 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z579,(R Z5026 u76 76),Z579,Z579⟩,⟨(R Z1787 u36 36),Z5959,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u22 22),(R Z6586 u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3649,Z7151,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5317 u22 22) u36 36) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2004 104),(R Z6086 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R Z6731 u82 82),Z3018,Z3018⟩,⟨Z3826,Z7361,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7449 u110 110),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5355 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2077 104),Z6119,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u44 Z3088 44),(R Z6763 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4551 u96 96),(R Z7694 u116 116),(R u1 Z211 1)⟩,⟨(R u90 Z1315 90),(R Z5605 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2351,Z6236,Z2351,Z2351⟩,⟨Z3264,(R Z6909 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z411 1),(R Z4920 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5792,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6482 u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3500,Z7060,Z3500,Z3500⟩⟩,⟨⟨Z669,(R (R (R Z5077 u22 22) u86 86) u96 96),Z669,Z669⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2870,(R Z6623 u118 118),Z2870,Z2870⟩,⟨Z3719,(R Z7232 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4070 u76 76),(R Z7594 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2112 106),Z6148,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3153 127),Z6820,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z262,(R Z4738 u76 76),(R Z7731 u116 116),Z262⟩,⟨Z1343,Z5678,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6280 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u96 96),Z6961,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4964 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1628 u24 24),Z5823,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2669 u20 20),Z6532,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3578,Z7107,Z3578,Z3578⟩⟩,⟨⟨Z711,(R Z5148 u36 36),Z711,Z711⟩,⟨Z1920,Z6027,Z1920,Z1920⟩,⟨(R u49 Z2932 49),(R (R Z6691 u110 110) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3749,(R Z7256 u82 82),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4172,Z7635,(R u1 Z101 1)⟩,⟨Z1069,(R (R Z5395 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u44 Z2197 44),(R Z6176 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3197,(R Z6844 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z300,(R (R Z4795 u22 22) u86 86),(R Z7773 u116 116),Z300⟩,⟨Z1394,(R Z5730 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z6338 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z6990 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5009 u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5868,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),(R Z6562 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7128,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z744 79),Z5179,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1950 u40 40),Z6056,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u106 Z2994 106),(R Z6712 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3794,(R Z7339 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4276 u22 22) u36 36) u86 86),Z7659,Z152⟩,⟨Z1181,(R (R Z5417 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z6204 u82 82),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u63 Z3247 63),Z6888,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4879,(R (R (R Z7849 u110 110) u116 116) u118 118),(R Z375 u40 40)⟩,⟨Z1471,(R Z5763 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6445,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7033 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u44 Z585 44),(R Z5032 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1796,Z5966,Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R Z6591 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R (R Z7170 u116 116) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5323 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2058 104),(R Z6090 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3037 63),Z6737,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3831,Z7376,Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29662 ok29662)

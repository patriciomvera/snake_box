import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s35998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 1826971) (lf 819738699897421848) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 127558315704424) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011597586640) (lf 1062963873617641528) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13624369291) (lf 878304191582781456) (lf 13624369291) (lf 13624369291)) (node (lf 1941645) (lf 100060390408232) (lf 1941645) (lf 1941645)) (node (lf 134705007206597) (lf 1044942874817134600) (lf 134705007206597) (lf 134705007206597)) (lf 16712130793)) (node (node (lf 12013723795) (lf 954870335600754742) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9297996782744185028662) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 990906277163663380) (lf 8389369885) (lf 8389369885)) (lf 2105595)) (node (node (lf 3959660571) (lf 864776900026007568) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 1004406080392364044) (lf 16980091037) (lf 16980091037)) (node (lf 16644907238) (lf 114361557778480) (lf 16644907238) (lf 16644907238)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 12953329821) (lf 9150666008041444212760) (lf 12953329821) (lf 12953329821)) (node (lf 14027440272) (lf 6936606350433440595976) (lf 14027440272) (lf 14027440272)) (node (lf 16309182643) (lf 1044949475376562236) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 107212584845336) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 117660629778472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150809) (lf 882798994848563212) (lf 14430150809) (lf 14430150809)) (lf 8389615675)) (node (node (lf 117108257235091) (lf 113262785462350) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719513) (lf 963875885856505914) (lf 106115288719513) (lf 106115288719513)) (node (lf 193522637176864) (lf 8560118003799113007142) (lf 193522637176864) (lf 193522637176864)) (lf 8658067577)) (node (node (lf 1286173) (lf 864786795630805008) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 122608701194278) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 115461874925616) (lf 1941613) (lf 1941613)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 100067236438150) (lf 864786796436111388) (lf 100067236438150) (lf 100067236438150)) (node (lf 133605361361107) (lf 765686706665242632) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980582645) (lf 115462681165906) (lf 16980582645) (lf 16980582645))) (node (node (lf 26939175837705) (lf 981891931620196380) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824083) (lf 1135023662652096552) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 114362363772940) (lf 121510733439179) (lf 121510733439179)) (lf 70926889558077)) (node (node (lf 10268893319) (lf 954876383787122766) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 1080977173152399438) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986815079) (lf 9003056034351061729318) (lf 7986815079) (lf 7986815079)) (lf 3219847)) (node (node (lf 103914386186381) (lf 954868683783176208) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575865442498) (lf 122610311200816) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960495) (lf 1062977062656868400) (lf 7449960495) (lf 7449960495)) (lf 3547567))) (node (node (node (lf 10201669766) (lf 3383707) (lf 10201669766) (lf 10201669766)) (node (lf 10994520702000933650442) (lf 1134992876326420508) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1531287651155091538) (lf 882806691161636872) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16577880247) (lf 945870284513755210) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 138551552344104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2007225) (lf 105564793798702) (lf 2007225) (lf 2007225)) (node (lf 6241869909) (lf 882806691966943252) (lf 6241869909) (lf 6241869909)) (lf 139104664527069)) (node (node (lf 10330428900450345598984) (lf 1117012567442522202) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139101174472891) (lf 1117009263874179144) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642343) (lf 990899681570291754) (lf 66528037642343) (lf 66528037642343)) (lf 3260685)) (node (node (lf 270363) (lf 9150287705672744402968) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 1004413780195098684) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 882808893406150712) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457359)))) (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 1564815) (lf 837753098406936600) (lf 1564815) (lf 1564815)) (node (lf 131405666967755) (lf 134153573490804) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 9003002001051137835064) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946263563) (lf 954870333050617872) (lf 1946263563) (lf 1946263563)) (node (lf 26941189349415) (lf 1116992771199516712) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 990906276358357000) (lf 1761367) (lf 1761367)) (lf 17249018101)) (node (node (lf 14161436819) (lf 1116999922186387510) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 963875885588070454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053717661) (lf 828753594659766310) (lf 139103053717661) (lf 139103053717661)) (lf 2105535)) (node (node (lf 6107127819) (lf 783705503087001616) (lf 6107127819) (lf 6107127819)) (node (lf 1581247) (lf 1004418175020449804) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 1062950674377408560) (lf 7315742763) (lf 7315742763)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 864779649611399312) (lf 819740897712603164) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 16107839632) (lf 6936642379230459625480) (lf 16107839632) (lf 16107839632)) (node (lf 68727597867109) (lf 909835989533933638) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956871) (lf 981891931351760920) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688745) (lf 138551351017512) (lf 62125695688745) (lf 62125695688745)) (node (lf 14363033752) (lf 990868890009862156) (lf 14363033752) (lf 14363033752)) (lf 16980599019)) (node (node (lf 117108525703317) (lf 131954281152547) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711688377) (lf 1135012671696896058) (lf 16711688377) (lf 16711688377)) (node (lf 1925351) (lf 8117414160427787976742) (lf 1925351) (lf 1925351)) (lf 1056889)) (node (node (lf 33537319477269) (lf 9150368766067990708240) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 860290894329774122) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 134153572876336) (lf 8389533805) (lf 8389533805)) (lf 3326259))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 40133852209159) (lf 40133852209159)) (node (lf 1035927981531652230) (lf 7822239228152575868956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092909203) (lf 846751500763267080) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 134154378838132) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436872716) (lf 107214061027368) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1515699) (lf 1135026961187029032) (lf 1515699) (lf 1515699)) (node (lf 121510733373595) (lf 1062957273595084812) (lf 121510733373595) (lf 121510733373595)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 1080980471687282772) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 990885382684278826) (lf 6912794663) (lf 6912794663)) (lf 3293443)) (node (node (lf 103914654638221) (lf 1116998270368808976) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 860288695843356722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 891820490304831538) (lf 16175194319) (lf 16175194319)) (lf 3293511))) (node (node (node (lf 5033271307) (lf 107214061027363) (lf 5033271307) (lf 5033271307)) (node (lf 12550791339) (lf 9150666010240467468316) (lf 12550791339) (lf 12550791339)) (node (lf 14295916741) (lf 8707691939896383438856) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 990907380701823058) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 107214061240366) (lf 1204243) (lf 1204243)) (node (lf 1098981675520901268) (lf 1080969475363045422) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241869909) (lf 7748479269057321205780) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345131196)) (node (node (lf 10268893321) (lf 1135043458626453624) (lf 10268893321) (lf 10268893321)) (node (lf 12685107357) (lf 9150666041026793046100) (lf 12685107357) (lf 12685107357)) (node (lf 66527500738633) (lf 1044949474168602666) (lf 66527500738633) (lf 66527500738633)) (lf 3227925)) (node (node (lf 221199) (lf 83567715876888) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 1099000917242314812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132188991536) (lf 9002857885863061717048) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3293523)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 2214830105) (lf 954868684320047128) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 1044946177043005514) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 909834889485434940) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 1116999919636250640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 954865381221548072) (lf 61026049810471) (lf 61026049810471)) (node (lf 1540295949585793046) (lf 9003001974662858768392) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 17249018089)) (node (node (lf 46731190542357) (lf 927848738104918074) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 963870381587365942) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 114360349753382) (lf 138553297944732) (lf 138553297944732)) (lf 2056383)) (node (node (lf 12550643867) (lf 79169669365776) (lf 12550643867) (lf 12550643867)) (node (lf 869299194305118368) (lf 1099000914021089292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726091) (lf 945859281344233520) (lf 15906726091) (lf 15906726091)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 927827290380107804) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 747672308155727880) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316500) (lf 1062958376864809030) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706443) (lf 107212853018652) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 131948912115752) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644735128) (lf 936849886958518284) (lf 16644735128) (lf 16644735128)) (lf 16846315707)) (node (node (lf 1237015) (lf 138551351017507) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 113262583201864) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 990899681301856294) (lf 1925315) (lf 1925315)) (lf 17249050817)) (node (node (lf 51131384569869) (lf 8855256889685120040976) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 1098983323848310826) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484331) (lf 127557308317744) (lf 16980484331) (lf 16980484331)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 954868684588482588) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929188018558074372242) (lf 945830694041813000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 1098993770953605202) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059469) (lf 4832165923) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220147) (lf 6863008546213539004462) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855771) (lf 882796796362145812) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245805)) (node (node (lf 7896026202252887867526) (lf 1080980471888609364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1135024766727454806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257831) (lf 8117396148228301717546) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 121508719730837) (lf 1134986279256653840) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477237857281687560) (lf 107764958822456) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911055) (lf 990899682107162674) (lf 16040911055) (lf 16040911055)) (lf 3457353))) (node (node (node (lf 5033517067) (lf 117660831105059) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422538) (lf 105564793585704) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510330785941) (lf 8117414143935113560072) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 1098999269317050460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 981891932828155950) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508531) (lf 1116988373153153070) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369941) (lf 909834886801080340) (lf 8389369941) (lf 8389369941)) (lf 9445872510601273245884)) (node (node (lf 101715094446217) (lf 6715299469142098378768) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 105012487651336) (lf 12953559197) (lf 12953559197)) (node (lf 62129453998121) (lf 846774590507466800) (lf 62129453998121) (lf 62129453998121)) (lf 3424537)) (node (node (lf 1319067) (lf 1116976278524985368) (lf 1319067) (lf 1319067)) (node (lf 6241738765) (lf 122609104093258) (lf 6241738765) (lf 6241738765)) (node (lf 141303419347177) (lf 945863686236028984) (lf 141303419347177) (lf 141303419347177)) (lf 3408215)))) (node (node (node (node (lf 106662426919046) (lf 3228003) (lf 106662426919046) (lf 106662426919046)) (node (lf 270361) (lf 1135012669415194648) (lf 270361) (lf 270361)) (node (lf 8781650092566125265038) (lf 1062972122370768988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 1044942878306795580) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 878297595049787416) (lf 10537279629) (lf 10537279629)) (node (lf 96218744414351) (lf 1135009369000722472) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650887) (lf 882786900220477452) (lf 16577650887) (lf 16577650887)) (lf 9445854497302812360888)) (node (node (lf 10182981046450943836164) (lf 1080971125435793466) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279021593) (lf 9298276005921082507318) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 6936804525309719674918) (lf 1827023) (lf 1827023)) (lf 1958111)) (node (node (lf 12550627467) (lf 1116971880478474256) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 1004413777510744084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 1098981670956531760) (lf 16846250187) (lf 16846250187)) (lf 3359023))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 1080949679992406044) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 8117315064743311228936) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 990902981850005578) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842263877932630150) (lf 107215269888028) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 1117005965339246632) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033349713947) (lf 8117414146134136815628) (lf 50033349713947) (lf 50033349713947)) (lf 9298289549712696230074)) (node (node (lf 5838675991) (lf 119859854393416) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 131954281152584) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 990906278371622950) (lf 7852597349) (lf 7852597349)) (lf 1157563659344281792)) (node (node (lf 85837127663780156267462668) (lf 8855274904083629555728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 13154902064) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211051) (lf 1098993765584617520) (lf 7584211051) (lf 7584211051)) (lf 3244349))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 1116998271174115356) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327672045651) (lf 1098953083654111240) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1062977068562481256) (lf 16712130791) (lf 16712130791))) (node (node (lf 114909770817677) (lf 117660831105064) (lf 114909770817677) (lf 114909770817677)) (node (lf 1548473) (lf 864793394713935918) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675162) (lf 107762072027156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 18143619751945) (lf 1080981571400237142) (lf 18143619751945) (lf 18143619751945)) (node (lf 1423205656064114716) (lf 1135039060378615920) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781927) (lf 891820489767960618) (lf 16577781927) (lf 16577781927)) (lf 3293449)) (node (node (lf 8117414157133615939732) (lf 6715317487938654404632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7181295691) (lf 1044940129259290680) (lf 7181295691) (lf 7181295691)) (node (lf 1974385) (lf 8560235103986494619698) (lf 1974385) (lf 1974385)) (lf 3457357))) (node (node (node (lf 13624254603) (lf 79169333821456) (lf 13624254603) (lf 13624254603)) (node (lf 12684976269) (lf 1116988373152940072) (lf 12684976269) (lf 12684976269)) (node (lf 14832803989) (lf 909834885995773960) (lf 14832803989) (lf 14832803989)) (lf 13872528070710259417144)) (node (node (lf 10134659219) (lf 878304194132918326) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150666020136072118318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1044942875622440980) (lf 8389369885) (lf 8389369885)) (lf 1007727)) (node (node (lf 12416458905) (lf 9150269686876188377104) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472861) (lf 990896930509520904) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803303) (lf 1098976173398310960) (lf 136905372803303) (lf 136905372803303)) (lf 3522845)) (node (node (lf 1826977) (lf 8855220865286147522584) (lf 1826977) (lf 1826977)) (node (lf 182525104832524) (lf 122609640964178) (lf 182525104832524) (lf 182525104832524)) (node (lf 1153054011731837160) (lf 1098986073566904376) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 8855256894083166552088) (lf 1237135) (lf 1237135)) (node (lf 1504262753983479822) (lf 129755526299711) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1990771) (lf 1098992670636671032) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 107215269789712) (lf 13624500363) (lf 13624500363)) (node (lf 15906349197) (lf 954863182198259752) (lf 15906349197) (lf 15906349197)) (node (lf 121510330671253) (lf 1062957273326649352) (lf 121510330671253) (lf 121510330671253)) (lf 136905775456441)) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 105565330669622) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 8117513229723985657876) (lf 139103053766869) (lf 139103053766869)) (lf 2105591)) (node (node (lf 6107144219) (lf 702640711539064848) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 107761535279116) (lf 516155) (lf 516155)) (node (lf 16644964585) (lf 945857082320945200) (lf 16644964585) (lf 16644964585)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 10805780625) (lf 9298239960631389061144) (lf 10805780625) (lf 10805780625)) (node (lf 131955422773392) (lf 882782501905465352) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224480056519836713138) (lf 1062963873886076988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 927848735823216664) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 119859653066792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868569) (lf 828739301008605196) (lf 16711868569) (lf 16711868569)) (lf 8255332411)) (node (node (lf 10537312403) (lf 116561320345684) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 981890284366020666) (lf 136902151184567) (lf 136902151184567)) (node (lf 23623368736) (lf 882808892198191142) (lf 23623368736) (lf 23623368736)) (lf 8658067569)) (node (node (lf 15944730714125) (lf 783705504831881232) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 105014769352746) (lf 1614019) (lf 1614019)) (node (lf 7584194667) (lf 120959433146416) (lf 7584194667) (lf 7584194667)) (lf 3227955))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 126456052433063) (lf 7822203199355556839452) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410819158163) (lf 882798994580127752) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 120960239304796) (lf 16712114389) (lf 16712114389))) (node (node (lf 26940249612297) (lf 1080971123422527516) (lf 26940249612297) (lf 26940249612297)) (node (lf 16308986035) (lf 1080981565829988392) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 945863683283238924) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366109)) (node (node (lf 12282175639) (lf 963883583041880142) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 1117005970171428942) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 828755793683021866) (lf 7047274567) (lf 7047274567)) (lf 3227907)) (node (node (lf 121506572230797) (lf 963875883037933584) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583311200390) (lf 127556167467056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 1099008059235991600) (lf 7449731119) (lf 7449731119)) (lf 3162439))) (node (node (node (lf 10201727113) (lf 3506559) (lf 10201727113) (lf 10201727113)) (node (lf 10994736881380318601250) (lf 8043735265026314502172) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1531274456545771540) (lf 936849886690082824) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577781975) (lf 990906280787542090) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233932) (lf 878301994572759086) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1548437) (lf 927847088032170030) (lf 1548437) (lf 1548437)) (node (lf 761947) (lf 882808890990231572) (lf 761947) (lf 761947)) (lf 139104664395965)) (node (node (lf 10330428900450345582600) (lf 1135026965952036954) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548475) (lf 1117012562409111624) (lf 1548475) (lf 1548475)) (node (lf 62129454243913) (lf 1044942877098836010) (lf 62129454243913) (lf 62129454243913)) (lf 3457297)) (node (node (lf 270359) (lf 783709901133512728) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 990896933999181884) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577312605488510992432) (lf 8117414170323392626744) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 9297996766251510611992) (lf 1826959) (lf 1826959)) (node (lf 114912858300559) (lf 134155385471092) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896979) (lf 8707908139066776682552) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944059559941) (lf 963877532305375248) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189349391) (lf 1135007169977434152) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 1044949471886901256) (lf 65426781003847) (lf 65426781003847)) (lf 16712114409)) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1080969475899916342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944788) (lf 846767993437683750) (lf 138553297944788) (lf 138553297944788)) (lf 2056439)) (node (node (lf 6107389979) (lf 819734300642836496) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1004423672578670604) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 1098979471933243440) (lf 7181262891) (lf 7181262891)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 837755296490520604) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 882786899952041992) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 114362498449478) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 1080971123154092056) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 113254932742184) (lf 62125695688721) (lf 62125695688721)) (node (lf 136353804877976) (lf 882803392895139852) (lf 136353804877976) (lf 136353804877976)) (lf 16980599003)) (node (node (lf 14295441557) (lf 131954281152579) (lf 14295441557) (lf 14295441557)) (node (lf 16711622809) (lf 1080966172667084858) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 8560136018197622521894) (lf 1990887) (lf 1990887)) (lf 1056881)) (node (node (lf 33537050976269) (lf 9297942718657935556624) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614018) (lf 107764958707754) (lf 1614018) (lf 1614018)) (node (lf 13429788193594314408036) (lf 114362497417264) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 9150404801462079504412) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361344659) (lf 107761266720776) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 990907379896516690) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035244966473436872712) (lf 107214597963816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416606357) (lf 1117024657037197352) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139035) (lf 1098986070614114316) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658419804)) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1117009268706312276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040927463) (lf 1098971775351783466) (lf 16040927463) (lf 16040927463)) (lf 3326211)) (node (node (lf 121506840682637) (lf 1135012668878323728) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 107764958773298) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 909834888814346290) (lf 16175194287) (lf 16175194287)) (lf 3342663))) (node (node (node (lf 5033287691) (lf 107214597963811) (lf 5033287691) (lf 5033287691)) (node (lf 11745452171) (lf 9298275991627431346204) (lf 11745452171) (lf 11745452171)) (node (lf 16443416787) (lf 9002839845076273135624) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 1044950576230367314) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 927848737299611694) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1116998272382074926) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 8117414150532183326740) (lf 51133398294557) (lf 51133398294557)) (lf 9445872513900345000124)) (node (node (lf 12416393367) (lf 5756068777307456864272) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 9298239996915272777818) (lf 16980091067) (lf 16980091067)) (node (lf 57731139051561) (lf 8707854088174666743850) (lf 57731139051561) (lf 57731139051561)) (lf 3277077)) (node (node (lf 188431) (lf 927825091356852248) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 108864806051910) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192107241) (lf 891820490707484728) (lf 132507192107241) (lf 132507192107241)) (lf 3342675)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 2214830097) (lf 963875883574804504) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297862) (lf 1062960575552520266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 114362364166204) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 1135014318145765392) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 981886979388424232) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134471) (lf 8707908112678497615880) (lf 14430134471) (lf 14430134471)) (lf 141303956185273)) (node (node (lf 10182728842672787832836) (lf 954870335869190202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 1116992771199664182) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297895580) (lf 990883183661023270) (lf 138553297895580) (lf 138553297895580)) (lf 2023663)) (node (node (lf 14698127515) (lf 927820693310341136) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151800) (lf 846758098034458644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 990895278289027120) (lf 15906726059) (lf 15906726059)) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 30239724216359) (lf 954848888546983964) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 6789149491433807593480) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798484) (lf 1098987173883838534) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 11745222791) (lf 11745222791)) (node (lf 1369155862660448272) (lf 136347495497768) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1794139) (lf 9002839847275296391180) (lf 1794139) (lf 1794139)) (lf 16846250203)) (node (node (lf 1677910035) (lf 138551351017539) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 116561118134344) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 1044942876830400550) (lf 1990851) (lf 1990851)) (lf 17249018097)) (node (node (lf 85837127537679366701088780) (lf 9150404794865009737744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 105015306240048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517101) (lf 129756331606064) (lf 16980517101) (lf 16980517101)) (lf 3506491))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 963875883843239964) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206032956583854226) (lf 990866690986606600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 1044956072983199836) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697059465) (lf 4832387112) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466517) (lf 864791195690647598) (lf 1466517) (lf 1466517)) (node (lf 138003407790235) (lf 882798995385434132) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245789)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1117012567241195610) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 882808892466626602) (lf 16040911047) (lf 16040911047)) (lf 3178761)) (node (node (lf 121508719730829) (lf 9150666003643397701648) (lf 121508719730829) (lf 121508719730829)) (node (lf 180326886875144) (lf 122608701341752) (lf 180326886875144) (lf 180326886875144)) (node (lf 16040911023) (lf 1044942877635706930) (lf 16040911023) (lf 16040911023)) (lf 3490121))) (node (node (node (lf 9597722763) (lf 136352529055779) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 95662343831592) (lf 1548459) (lf 1548459)) (node (lf 117112149942421) (lf 8560136001704948105224) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 1062977069367787624) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570224147) (lf 1080971124630487086) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 8855392014166615818286) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 114362363838484) (lf 6241820701) (lf 6241820701)) (lf 1056887)) (node (node (lf 10268876937) (lf 864774701002719248) (lf 10268876937) (lf 10268876937)) (node (lf 16980123837) (lf 860288693024784392) (lf 16980123837) (lf 16980123837)) (node (lf 66527500509225) (lf 107764085309488) (lf 66527500509225) (lf 66527500509225)) (lf 3490073)) (node (node (lf 1319063) (lf 1134990677302902808) (lf 1319063) (lf 1319063)) (node (lf 7315480589) (lf 13960249407) (lf 7315480589) (lf 7315480589)) (node (lf 132507057856721) (lf 990899682509815864) (lf 132507057856721) (lf 132507057856721)) (lf 3424599)))) (node (node (node (node (lf 872488965) (lf 3260771) (lf 872488965) (lf 872488965)) (node (lf 270353) (lf 1116976278525247512) (lf 270353) (lf 270353)) (node (lf 8781650092016033906830) (lf 1099000919389798492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1062957276816310332) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798154) (lf 878301993096364056) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 12885491752) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430036119) (lf 8559955859918876213260) (lf 14430036119) (lf 14430036119)) (lf 2056315)) (node (node (lf 10182981046451145187332) (lf 1116999922454822970) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 105565599105082) (lf 12953526455) (lf 12953526455)) (node (lf 23623368796) (lf 882806693174902822) (lf 23623368796) (lf 23623368796)) (lf 1958079)) (node (node (lf 14698111115) (lf 1134986279256391696) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1004423673115541524) (lf 1597507) (lf 1597507)) (node (lf 16846250155) (lf 108864805060656) (lf 16846250155) (lf 16846250155)) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 1116978477548240924) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 8560036922513145774088) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549875) (lf 1044946177378549834) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 927848736091652124) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 981901273039798312) (lf 12550856883) (lf 12550856883)) (node (lf 67626072629275) (lf 8560136003903971360780) (lf 67626072629275) (lf 67626072629275)) (lf 2072701)) (node (node (lf 3691175955) (lf 131954482479176) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 136352327729224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 1044949473900167206) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 9297996761853464100880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 14966882352) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 1044956066809086000) (lf 7584211047) (lf 7584211047)) (lf 3277117))) (node (node (node (lf 83572548509830) (lf 3506557) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727649128457) (lf 1135012669683630108) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132995624981) (lf 882803392626704392) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 1099005865581510760) (lf 16712130775) (lf 16712130775))) (node (node (lf 114909770817673) (lf 119859854393384) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685090965) (lf 837765193034842158) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029609626) (lf 990873288056373268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719069)) (node (node (lf 31337759285257) (lf 1117010368419266646) (lf 31337759285257) (lf 31337759285257)) (node (lf 173731159187484) (lf 1135043458425127032) (lf 173731159187484) (lf 173731159187484)) (node (lf 15503777959) (lf 909834888277475370) (lf 15503777959) (lf 15503777959)) (lf 3326217)) (node (node (lf 8117414157133615939724) (lf 6862891440528599253016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7181393995) (lf 1098983324787834936) (lf 7181393995) (lf 7181393995)) (node (lf 62129856946281) (lf 8560280139982768406578) (lf 62129856946281) (lf 62129856946281)) (lf 3359055))) (node (node (node (lf 11476787339) (lf 107212047712272) (lf 11476787339) (lf 11476787339)) (node (lf 15906201741) (lf 1135002771930857512) (lf 15906201741) (lf 15906201741)) (node (lf 16443416773) (lf 114362363740168) (lf 16443416773) (lf 16443416773)) (lf 13872528070710125199416)) (node (node (lf 10403094675) (lf 107215270101046) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 9298239972726016966702) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 1062957274131955732) (lf 8389369941) (lf 8389369941)) (lf 974959)) (node (node (lf 12416393353) (lf 9297843639466133225488) (lf 12416393353) (lf 12416393353)) (node (lf 1548445) (lf 1004384090159480844) (lf 1548445) (lf 1548445)) (node (lf 136355549880550) (lf 846777889042399280) (lf 136355549880550) (lf 136355549880550)) (lf 3359007)) (node (node (lf 1269911) (lf 9150368770466037219352) (lf 1269911) (lf 1269911)) (node (lf 182526178721804) (lf 120959433146431) (lf 182526178721804) (lf 182526178721804)) (node (lf 1085498367919587536) (lf 8117459206319666413624) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1564823) (lf 9297978751853001097240) (lf 1564823) (lf 1564823)) (node (lf 1504262753983447054) (lf 129755526979692) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7986913395) (lf 8560280143281303289912) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 107212047974416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 963870381587218472) (lf 129754989936780) (lf 129754989936780)) (node (lf 134705007206549) (lf 1098986070345678856) (lf 134705007206549) (lf 134705007206549)) (lf 16712130745)) (node (node (lf 12013756563) (lf 981891933365026870) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 927847088569040950) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 8560280123490093989908) (lf 121510733455517) (lf 121510733455517)) (lf 2105583)) (node (node (lf 3959644179) (lf 8855139796094808195088) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 107764958461964) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 990893079265738800) (lf 1925227) (lf 1925227)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 12953329817) (lf 9298275989428408090648) (lf 12953329817) (lf 12953329817)) (node (lf 131955422773392) (lf 8117197971152999383048) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 8560280145480326545468) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 954870333587488792) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 131954281152552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711852185) (lf 846753699786522636) (lf 16711852185) (lf 16711852185)) (lf 8255135803)) (node (node (lf 14295408787) (lf 117660831973462) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 1080969476168351802) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 7305757421183091310630) (lf 942183) (lf 942183)) (lf 1056893)) (node (node (lf 33537051025429) (lf 7895990169053459496976) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630403) (lf 860285396771553322) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 127556503011376) (lf 8389501035) (lf 8389501035)) (lf 3277107))) (node (node (node (lf 40133315338247) (lf 3375481) (lf 40133315338247) (lf 40133315338247)) (node (lf 126455515504774) (lf 8855220867485170778140) (lf 126455515504774) (lf 126455515504774)) (node (lf 133605361377491) (lf 801715503818473480) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549845) (lf 127557309071464) (lf 16980549845) (lf 16980549845))) (node (node (lf 10035172900632860393480) (lf 1116999920441557020) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 1117010363385823272) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 990899679557025804) (lf 121510733439131) (lf 121510733439131)) (lf 68727329366077)) (node (node (lf 14429659287) (lf 981897981551394894) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109995) (lf 1135020368680943694) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 107763548422186) (lf 7047274535) (lf 7047274535)) (lf 3260675)) (node (node (lf 88521223348365) (lf 981890281547448336) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 129757338239024) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 882806693980209202) (lf 16175194347) (lf 16175194347)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 9298113862040845713436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531287651155091476) (lf 8117396129536604045320) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16577781943) (lf 1044949476316086346) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233928) (lf 878304193596047406) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2007229) (lf 954868685796442158) (lf 2007229) (lf 2007229)) (node (lf 8389369947) (lf 7305757411287486660628) (lf 8389369947) (lf 8389369947)) (lf 139104127525053)) (node (node (lf 84122774184073) (lf 1117024662070427760) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107357) (lf 1135039055815114824) (lf 12685107357) (lf 12685107357)) (node (lf 57731273269289) (lf 1062957275608350762) (lf 57731273269289) (lf 57731273269289)) (lf 3522833)) (node (node (lf 270351) (lf 837753097467265048) (lf 270351) (lf 270351)) (node (lf 1053962173398212802) (lf 1004423675799896124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242032) (lf 8560136028093227171896) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3162451)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 8191210140627507527822) (lf 105563317403672) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967751) (lf 990900782491205702) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255332403) (lf 9003074058645175894072) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946296333) (lf 981891930814890000) (lf 1946296333) (lf 1946296333)) (node (lf 61026184060971) (lf 105565598990376) (lf 61026184060971) (lf 61026184060971)) (node (lf 47834326425623) (lf 8560280116893024223240) (lf 47834326425623) (lf 47834326425623)) (lf 136905641238713)) (node (node (lf 1220629) (lf 107215270133818) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1116998272918945846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510666338460) (lf 107763279986726) (lf 121510666338460) (lf 121510666338460)) (lf 2056431)) (node (node (lf 10537361555) (lf 837748699420753936) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 1044940126306500620) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 107764756480048) (lf 16040960235) (lf 16040960235)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 105563585576988) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 8117233999950018412552) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329300565) (lf 945864786552963142) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892722831) (lf 1116999920173121560) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 116553870278696) (lf 62125695639569) (lf 62125695639569)) (node (lf 136353804877976) (lf 6936804511016068513804) (lf 136353804877976) (lf 136353804877976)) (lf 16980598971)) (node (node (lf 14295474325) (lf 131954483134576) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184537) (lf 1116994970222919738) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892547) (lf 891820489499525158) (lf 1892547) (lf 1892547)) (lf 17249050873)) (node (node (lf 51129237020685) (lf 864791193677381648) (lf 51129237020685) (lf 51129237020685)) (node (lf 14228693186) (lf 122608701227050) (lf 14228693186) (lf 14228693186)) (node (lf 139104396091627) (lf 1098989367538040880) (lf 139104396091627) (lf 139104396091627)) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 105563585839132) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 909801896485978120) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 1044950575425060946) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244966473436856328) (lf 107214866432040) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16443187379) (lf 1135039055815114792) (lf 16443187379) (lf 16443187379)) (node (lf 138003407855819) (lf 990906276626792460) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 963886881576763476) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 1135023667215827028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577798375) (lf 882803394908405802) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 121508719763613) (lf 1080943082922901520) (lf 121508719763613) (lf 121508719763613)) (node (lf 180326886875206) (lf 122608701292594) (lf 180326886875206) (lf 180326886875206)) (node (lf 16040943823) (lf 114362364084274) (lf 16040943823) (lf 16040943823)) (lf 3375433))) (node (node (node (lf 2885902347) (lf 13087801379) (lf 2885902347) (lf 2885902347)) (node (lf 15772016811) (lf 819750793317302312) (lf 15772016811) (lf 15772016811)) (node (lf 14295916693) (lf 882808890184925192) (lf 14295916693) (lf 14295916693)) (node (lf 66528440393833) (lf 1044956073788506204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 954870335063883822) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 1135012670891589678) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 8560136008302017871892) (lf 8389369947) (lf 8389369947)) (lf 9445872513899808129212)) (node (node (lf 88520954912905) (lf 684626310882066448) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021021) (lf 9298276025712291807322) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 9003001993354556440618) (lf 66528037642313) (lf 66528037642313)) (lf 3293461)) (node (node (lf 516119) (lf 963853888912687128) (lf 516119) (lf 516119)) (node (lf 8634058124478159274122) (lf 122608835657798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 909834889216999480) (lf 132507192107217) (lf 132507192107217)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 270365) (lf 1080969473886650392) (lf 270365) (lf 270365)) (node (lf 8191291231262545068174) (lf 1099000918181838922) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 945863686504464444) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940491) (lf 878287699444989976) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 1080966172666970152) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650899) (lf 9003056017858387312648) (lf 16577650899) (lf 16577650899)) (lf 17249018041)) (node (node (lf 10182981046451145187346) (lf 963877535123947578) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136297) (lf 7822347328837284118582) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1044926379994775590) (lf 1827035) (lf 1827035)) (lf 2023647)) (node (node (lf 12550627475) (lf 954842291477217296) (lf 12550627475) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 107764958527508) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943819) (lf 1044938474622779440) (lf 16040943819) (lf 16040943819)) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 963856087935942684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 6936723444023752441864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 114362766884938) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 138546787188776) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 882808890453360652) (lf 51133398278219) (lf 51133398278219)) (lf 16846250171)) (node (node (lf 1677910023) (lf 138551552901244) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487963) (lf 117660629778504) (lf 33539064487963) (lf 33539064487963)) (node (lf 133056612319426) (lf 1062957275339915302) (lf 133056612319426) (lf 133056612319426)) (lf 17249018049)) (node (node (lf 85837127663781805736280084) (lf 864793392700669968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 105015708942384) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554573168874) (lf 134154378182704) (lf 138554573168874) (lf 138554573168874)) (lf 3522875))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 981890282352754716) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 1044909887320358920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1062970471492714588) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 113262784528424) (lf 88520417976457) (lf 88520417976457)) (node (lf 2007219) (lf 8855256906177794457646) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675210) (lf 8117333085738890510356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067180253)) (node (node (lf 13745439023113) (lf 1135023667417153620) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 1135026965750710362) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 7453331375972059414570) (lf 16040911015) (lf 16040911015)) (lf 3211529)) (node (node (lf 6936696433977169445004) (lf 9298239956233342550032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 1004413779926663224) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 1062957276145221682) (lf 16040714415) (lf 16040714415)) (lf 3375437))) (node (node (node (lf 10403029131) (lf 878285499884830736) (lf 10403029131) (lf 10403029131)) (node (lf 1400973) (lf 954858784151683112) (lf 1400973) (lf 1400973)) (node (lf 14832804037) (lf 9002857859474782650376) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 8707908158857985982556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570256915) (lf 1116999921649516590) (lf 5570256915) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 9150539919346505515054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1024093) (lf 945863683820109844) (lf 1024093) (lf 1024093)) (lf 1056879)) (node (node (lf 12416393365) (lf 684626313029550096) (lf 12416393365) (lf 12416393365)) (node (lf 12953559197) (lf 107764958429192) (lf 12953559197) (lf 12953559197)) (node (lf 108807456308923179341512744) (lf 114361155076144) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391773)) (node (node (lf 1319055) (lf 6715398552731947221016) (lf 1319055) (lf 1319055)) (node (lf 7315628045) (lf 13960249535) (lf 7315628045) (lf 7315628045)) (node (lf 141303419347153) (lf 1044942878038360120) (lf 141303419347153) (lf 141303419347153)) (lf 3473751)))) (node (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 1134990677303164952) (lf 10805813401) (lf 10805813401)) (node (lf 132505178595473) (lf 1099008066416705644) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315731) (lf 1098986073835339836) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 113262583201832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 8707529812508821061644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615723)) (node (node (lf 86321931657363) (lf 1135014320964337722) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639129) (lf 927847088837476410) (lf 12416639129) (lf 12416639129)) (node (lf 23623073824) (lf 936849888703348774) (lf 23623073824) (lf 23623073824)) (lf 9445859000902036996286)) (node (node (lf 14698373275) (lf 6715398548333900709904) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 1062972117538930708) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 111063828348976) (lf 15772246187) (lf 15772246187)) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 1134992876326158364) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605092925651) (lf 8707610875103090622472) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662549) (lf 1062960575888064586) (lf 16443662549) (lf 16443662549))) (node (node (lf 9346855575561) (lf 954870333855924252) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 1080980466318344232) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388745191374874) (lf 891820487754694668) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 68727732084845)) (node (node (lf 5838921751) (lf 136352529055816) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 138551351017544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 8560280133385698639910) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 86322065875085) (lf 105562780532752) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173319) (lf 122609103093808) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 1062970465587003440) (lf 7584211023) (lf 7584211023)) (lf 3309885))) (node (node (node (lf 83572548509830) (lf 3539325) (lf 83572548509830) (lf 83572548509830)) (node (lf 57728185999369) (lf 1080949679992668188) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 8560090965708674318344) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1099008064604766316) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 131954482479144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220153) (lf 8855274920576303972398) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956382669815962) (lf 882803393432010772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224653533)) (node (node (lf 10330320810210796666888) (lf 1135024766928781398) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953559227) (lf 1117005965339246664) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266164902) (lf 114362364018730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178765)) (node (node (lf 8117414155484147122316) (lf 864776900562878488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6107521035) (lf 107764958855228) (lf 6107521035) (lf 6107521035)) (node (lf 70926084186217) (lf 8707854092572713254962) (lf 70926084186217) (lf 70926084186217)) (lf 3408207))) (node (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 1548429) (lf 837769590141796392) (lf 1548429) (lf 1548429)) (node (lf 14295802005) (lf 945863683014803464) (lf 14295802005) (lf 14295802005)) (lf 136905775554793)) (node (node (lf 12013707411) (lf 107214598111286) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 864793395250806838) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 1098986071150985236) (lf 6241820701) (lf 6241820701)) (lf 909375)) (node (node (lf 6789122479188201341064) (lf 702640709391581200) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2072765) (lf 122604942131212) (lf 2072765) (lf 2072765)) (node (lf 136355549880550) (lf 107764488011824) (lf 136355549880550) (lf 136355549880550)) (lf 3440927)) (node (node (lf 1269903) (lf 9297942723055982067736) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 122610312052828) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 990906279579582520) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 1826967) (lf 864793393237540888) (lf 1826967) (lf 1826967)) (node (lf 114912858300615) (lf 129757338959980) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 8707854095871248138296) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 927848735286345744) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1080963973643681832) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 936857583271591944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303956283625)) (node (node (lf 14161240211) (lf 1080971125167358006) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 954868686333313078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 9002776811174164250662) (lf 139103053766813) (lf 139103053766813)) (lf 2105567)) (node (node (lf 3959644171) (lf 9297861653864642740240) (lf 3959644171) (lf 3959644171)) (node (lf 516143) (lf 122608700981260) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 1044936275599491120) (lf 7315742795) (lf 7315742795)) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 12953329809) (lf 783712100156768284) (lf 12953329809) (lf 12953329809)) (node (lf 131955422773392) (lf 8559919828922833928200) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867123) (lf 8707854098070271393852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 963877532842246168) (lf 9731956875) (lf 9731956875)) (node (lf 26941189333009) (lf 136352327729192) (lf 26941189333009) (lf 26941189333009)) (node (lf 16644751572) (lf 107761535156236) (lf 16644751572) (lf 16644751572)) (lf 16980599027)) (node (node (lf 10537345173) (lf 119859855229018) (lf 10537345173) (lf 10537345173)) (node (lf 12953526425) (lf 1116998273187381306) (lf 12953526425) (lf 12953526425)) (node (lf 106994141370981130044981282) (lf 936852087726637094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034801)) (node (node (lf 33537051025421) (lf 8855220860888101011472) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663171) (lf 860288695306485802) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 129755526299696) (lf 68727060930661) (lf 68727060930661)) (lf 3309875))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 22541666164743) (lf 22541666164743)) (node (lf 126456052375686) (lf 864791194482688028) (lf 126456052375686) (lf 126456052375686)) (node (lf 120410953375891) (lf 828737101985349640) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863572) (lf 129756332327020) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035244958226898321416) (lf 1135014318951071772) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1089973376620322962) (lf 1117012562409111592) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139083) (lf 1044942875085570060) (lf 138003542139083) (lf 138003542139083)) (lf 68727329235005)) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 981901279884951636) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986798663) (lf 114360618188842) (lf 7986798663) (lf 7986798663)) (lf 3285391)) (node (node (lf 121506840682645) (lf 1080969473349779472) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575395639430) (lf 134153237332016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 882808893003497522) (lf 16175194343) (lf 16175194343)) (lf 3227975))) (node (node (node (lf 2885787659) (lf 107212852977692) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 9298140883638609985564) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832804051) (lf 8560117987306438590472) (lf 14832804051) (lf 14832804051)) (node (lf 16577650871) (lf 1098992671844630602) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155217544) (lf 107215270035502) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 2007189) (lf 963875885051199534) (lf 2007189) (lf 2007189)) (node (lf 6241869853) (lf 7453331363877431509012) (lf 6241869853) (lf 6241869853)) (lf 9445872513900345131228)) (node (node (lf 10268893333) (lf 1135039060579942512) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 9150566961834990714964) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642341) (lf 1098986072627380266) (lf 66528037642341) (lf 66528037642341)) (lf 3178773)) (node (node (lf 221207) (lf 105563317141528) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 1062972120223285308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323209264) (lf 8707709980683172020280) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 927847086555775000) (lf 1318945) (lf 1318945)) (node (lf 114912858267791) (lf 1004423676739420234) (lf 114912858267791) (lf 114912858267791)) (node (lf 7718199347) (lf 891820490975920188) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946263557) (lf 1080971122617221136) (lf 1946263557) (lf 1946263557)) (node (lf 61026184060967) (lf 102259413696552) (lf 61026184060967) (lf 61026184060967)) (node (lf 1540295949585891350) (lf 8707854069482969071624) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16712114361)) (node (node (lf 15944596496403) (lf 107214866546746) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 1135012671428460598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763703452) (lf 891803990382477350) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056415)) (node (node (lf 10537361547) (lf 105562780270608) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 1062972117002059788) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 114361826246704) (lf 16846266603) (lf 16846266603)) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 85766739132444) (lf 417827) (lf 417827)) (node (lf 47834460741651) (lf 8559955857719852957704) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936103172250681444) (lf 990900782826750022) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 1369121227842846736) (lf 119852807815208) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16644751512) (lf 882806691430072332) (lf 16644751512) (lf 16644751512)) (lf 16846315739)) (node (node (lf 954848893111279762) (lf 136352529645688) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1116998273120780440) (lf 9298276008120105762874) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990891) (lf 114362363985958) (lf 1990891) (lf 1990891)) (lf 17249050865)) (node (node (lf 51131384569877) (lf 819734301850910736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 990896932791222314) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 120960238452784) (lf 16175177963) (lf 16175177963)) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 927847086824210460) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043744303020015894674) (lf 114358336487432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 1062964973934575698) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 13087801384) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548467) (lf 1135043453861691432) (lf 1548467) (lf 1548467)) (node (lf 120410684874907) (lf 8560280119092047478796) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672121417788)) (node (node (lf 14429905047) (lf 981901280086278228) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 1080981571198910550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257863) (lf 882806693443338282) (lf 15638257863) (lf 15638257863)) (lf 3482023)) (node (node (lf 121506572181645) (lf 1116971880478736400) (lf 121506572181645) (lf 121506572181645)) (node (lf 180324806475784) (lf 860290895269298232) (lf 180324806475784) (lf 180324806475784)) (node (lf 16040943791) (lf 945863685833375794) (lf 16040943791) (lf 16040943791)) (lf 3424585))) (node (node (node (lf 5033385995) (lf 116561319460899) (lf 5033385995) (lf 5033385995)) (node (lf 12550758539) (lf 837765192095219752) (lf 12550758539) (lf 12550758539)) (node (lf 134705007206611) (lf 936852085713371144) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393785) (lf 1062970472298020956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 1080959575597318190) (lf 31339772796951) (lf 31339772796951)) (node (lf 761941) (lf 891820488291565588) (lf 761941) (lf 761941)) (lf 9335178535360133824700)) (node (node (lf 10805780629) (lf 6420151563962208682000) (lf 10805780629) (lf 10805780629)) (node (lf 1581245) (lf 9298276037806919712880) (lf 1581245) (lf 1581245)) (node (lf 66528037642281) (lf 828760191729549360) (lf 66528037642281) (lf 66528037642281)) (lf 3375385)) (node (node (lf 10551816850932691550222) (lf 1080947480969150488) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7315628107) (lf 111063829307466) (lf 7315628107) (lf 7315628107)) (node (lf 132507192074449) (lf 114362364133432) (lf 132507192074449) (lf 132507192074449)) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 1116998270905679896) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125297806) (lf 1044956072647655516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 990899682778251324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 107212584583192) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 1116994970222805032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134423) (lf 666609713886167052) (lf 14430134423) (lf 14430134423)) (lf 16712016057)) (node (node (lf 10182981044251920580612) (lf 981891933633462330) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 9298122883533751631926) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 882803394639970342) (lf 1827031) (lf 1827031)) (lf 2023615)) (node (node (lf 14698111123) (lf 1080943082922639376) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151776) (lf 122608701046804) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943787) (lf 1062952873400696880) (lf 16040943787) (lf 16040943787)) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 981870486713860124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 882796795556839432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114419) (lf 945866985576218698) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 13892968591) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 954876376337989672) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 936852085981806604) (lf 67626072694859) (lf 67626072694859)) (lf 16846119099)) (node (node (lf 3691192343) (lf 113262784528456) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 119859653066824) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315726437) (lf 1098986072358944806) (lf 7315726437) (lf 7315726437)) (lf 17248952513)) (node (node (lf 85837127663781805736280076) (lf 837748700360425488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 105015977410608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1062964968028782640) (lf 1957999) (lf 1957999)) (lf 3178813))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 1080969474155085852) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 1062924286098276360) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 1098999268511744092) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697043081) (lf 116561319460904) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443138197) (lf 9297978763947629002798) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 846758097833033748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067180221)) (node (node (lf 31337759301653) (lf 981902379597906006) (lf 31337759301653) (lf 31337759301653)) (node (lf 173731159187514) (lf 1117024661869101168) (lf 173731159187514) (lf 173731159187514)) (node (lf 16577781959) (lf 8117414162626811232298) (lf 16577781959) (lf 16577781959)) (lf 3260681)) (node (node (lf 8117288054694580748428) (lf 702645107438092312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 990896933730746424) (lf 6107553867) (lf 6107553867)) (node (lf 8855513644349823500462) (lf 1098986073164251186) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391821))) (node (node (node (lf 11476770955) (lf 878287698908119056) (lf 11476770955) (lf 11476770955)) (node (lf 1941675) (lf 1080959575597105192) (lf 1941675) (lf 1941675)) (node (lf 16443482325) (lf 891820487486259208) (lf 16443482325) (lf 16443482325)) (node (lf 13872496543863466164280) (lf 9003056064037875679324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 1135014320159031342) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 9298113871936450363438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761885) (lf 990899680093896724) (lf 761885) (lf 761885)) (lf 1007735)) (node (node (lf 10805780617) (lf 8855121781696298680336) (lf 10805780617) (lf 10805780617)) (node (lf 16980123837) (lf 122608700948488) (lf 16980123837) (lf 16980123837)) (node (lf 108807751456828358694338600) (lf 990889780730806320) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490077)) (node (node (lf 1564833) (lf 864786796167675928) (lf 1564833) (lf 1564833)) (node (lf 182526178721866) (lf 14966980804) (lf 182526178721866) (lf 182526178721866)) (node (lf 141303419314385) (lf 1062957276547874872) (lf 141303419314385) (lf 141303419314385)) (lf 3490135)))) (node (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 9150539907251877609496) (lf 10805813393) (lf 10805813393)) (node (lf 16107839694) (lf 5460866824533992112136) (lf 16107839694) (lf 16107839694)) (node (lf 16846315699) (lf 8117459208518689669180) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 107215269855256) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260774) (lf 116561118134312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711868629) (lf 882796795825274892) (lf 16711868629) (lf 16711868629)) (lf 8389615707)) (node (node (lf 10268876947) (lf 13087801416) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 954868686601748538) (lf 16711622839) (lf 16711622839)) (node (lf 193522637176864) (lf 8117396146029278461990) (lf 193522637176864) (lf 193522637176864)) (lf 2105473)) (node (node (lf 8043618171440365453450) (lf 6862972500923845558288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 107764958674982) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 13960249392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 6862972507520915324956) (lf 127005875298439) (lf 127005875298439)) (node (lf 118211795902611) (lf 9002758780282980319240) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 1098989372907094090) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 963877533110681628) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308953267) (lf 1117009263874179112) (lf 16308953267) (lf 16308953267)) (node (lf 12765696388745191309338) (lf 909834886264209420) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 68727732084797)) (node (node (lf 10268893331) (lf 138551552344136) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124557991190806554) (lf 954876383585796174) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449944167) (lf 8707854085975643488294) (lf 7449944167) (lf 7449944167)) (lf 3195139)) (node (node (lf 121506572230805) (lf 927847086018904080) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044231) (lf 120959097602096) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 1098999263142838320) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 9664798854) (lf 3359103) (lf 9664798854) (lf 9664798854)) (node (lf 1400875) (lf 1116978477548503068) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 6936804508817045258248) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 1044949476047650886) (lf 16577880279) (lf 16577880279))) (node (node (lf 7674566190327676371080) (lf 136352529055784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515669) (lf 9297996778346138517550) (lf 1515669) (lf 1515669)) (node (lf 1810525) (lf 8117369114535909539860) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 10330428900450345598996) (lf 1080983770423492698) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953559227) (lf 1080980466318344264) (lf 12953559227) (lf 12953559227)) (node (lf 1908841) (lf 945863685296504874) (lf 1908841) (lf 1908841)) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 702645109585575960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829174300683) (lf 122608701374524) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722695729) (lf 8707908135768241799218) (lf 62129722695729) (lf 62129722695729)) (lf 3440975))) (node (node (node (lf 11476885643) (lf 878301992559493136) (lf 11476885643) (lf 11476885643)) (node (lf 1941693) (lf 105565330522152) (lf 1941693) (lf 1941693)) (node (lf 16443416725) (lf 990899679288590344) (lf 16443416725) (lf 16443416725)) (lf 16712130805)) (node (node (lf 14161191059) (lf 927848737836482614) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9150422830154240180278) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 8117477200926966628372) (lf 68725718556701) (lf 68725718556701)) (lf 14093889000144529899582)) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 1004403881369075724) (lf 16980091037) (lf 16980091037)) (node (lf 16108036326) (lf 909828284765110320) (lf 16108036326) (lf 16108036326)) (lf 3490079)) (node (node (lf 1564827) (lf 864791194214252568) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 127556503724136) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731804368) (lf 1044949475108126776) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p35998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113a1e3c3a5078d127628b849c860f0e34183430b871a0c2a1e2c3a507890f061d283c087870e941e143e9874e0fa21f5c3a707d5114e1d4845287270e241c9439587120e521c8c3890721137628a84dc89b3145426c44d78a2a135a26dc51509b53a261d38e8887930e941e44cdb864a336a7acc3a91eb13c8e1108f229da70e347694fb78b9617fa7dac0ef056e3c6408c4fb381ca00d41224fb182be3ebe405877190921dc2150c241048e15541504fad853a02cc055805a8fef20443fb47ad90921eb27d5cd890d8a362a7d4c5cb0bf13e9e11180e49f4b012c6244fa384420e5a7d0c225072d3e7e3b688409f3b00d47cc82449f3715642a886988b5b16b429a43c9807a156c1e44f99816602bc00c4cdb871a19740a1830a9953336c6c981ab19513e5e35585070dd53e565068b0306262a6a228c3a908a13e4e1c780ab1d853e460c081b49f1f11747254f8d88ba39327c5c19b014e08323f8c7291f0e10b43fd87fd10c2215c40387f10a3e078c2474f898e5213cc6178215102606d43bcc7c10ef13e1e0c586a51f0b10b425e4f83844605f27c0c517094d3dfe2a885809efb171c2e285349ef70e340a183069ef308542798f778e52147c3398f759016211e4248846985f0854279851e985b30b44f3831714fd30b618c831513fd309e04c81dc984b31cc61381ab185d30866108c1f984a06bc0d88c1e984b30b40d58c24985315442be4c21985230840d68c7088a318842284f679ece285a7b9c18f012e07527b8c72f0b661ba2228c10908a13dbe1d3859d0a693db62968011048d0d3e1c5834e9ed707c40fd817c9ed31624033852704ca207c3cbc7bf0f2d3d9e553831316193d960fc820702f93d8e07f84529ec3004402d4f5f9eae3d6a7aec51709553d6e01882469eb3145428b844c9eaf15642aa871c9eab09a41a642b7845e0ada7a9c21d02f93d46356834e9dc71cbc7714f4f8e620e527a6c3a908a13d2e2d885349e93150c013857700ae3d1e4128759900a1d627a2c17300c13d0e1868143029601827a0c3a50a9e0f1279fc55104853cf61c4822506e60e5279dc0a1052d0d461c583509e730e2c35683509e6f087c04c80e285470e3c1514f35871208841c84f33853e3cc62e985cf0a693cbe116806704cd3cb66628cc907de32fa795c7230d993ca61f88e548f3308b403882668edb20143b64791863218c23b1c5290a561ae23a8c55b0ea1194e39886ec8277086c39585bf070e02841988807101a218441a877b0f32217c3b188331e4e0a5c06480cb0bca179c12f8545004a019c00d85890a6e099c3ca8791100a210c3a488190f0e002c29382370276194c0f786ff02fe1a6c1a84f278b7e0e1c15580a105293c9605580e29e470de4790c731072d3c7e39585209e3b089c1cb46f18132025c378803500313c6e653827d1b193c6607387669e2f3c04396871c8d071a0c349871c8f3f01c413240e790a21e7a070c0e703ea038278ac2a913413c4e11180ad01bd3c4629a86350b693c3e084845485ef0e1417b4f0d80363302162c0191d2a0b141854f0b80f20f9a784c193031e0f9a783c8610f313c1629081b31e0720243bac8570ee93c0635486a70a693bfe05580e49dfb01e41f4439987121cd419183989df7391c7788e349df316641f286af0a693bde1c483989deb1aac28386ec9de7060c25f4ef187e63302777c5bf0552179a20bc519016e105a776c07907d53bae1c086ee9dd3391c1fa8cc09dcf02ac070480f9022203a772c38b0d6a3b8e2e2871c9dc314541c586b70e393b7e05581df844e03720eec1dd03e2077a76ec07f0a5a14a41388edb832a00623aac8530ea93b662e585fc9daf1ab438e476f8fde21843b7482b908620aa76ac6c50c653b4e333814f06153b462ec8422875700541d54ecf82da05941064ecd8be217ac38e4ecb88ba03c408c4ec9842a07bc28f877b10c2201a3b5c82f0ed51a1e33e86870e393b1e09c864f02c219e43b9c77310222132762c5c90bf93b0e2e582a29d830e1409b865105f219e43d5886110893afe2bd8ebd8d021a4438e4eb9874e3ae275dc55105fe180601c82468bf717ec38286009d73167404183e89d673acc6534eb78d6a0d3275ac0fb01f20832759c2811b4d105e2ea84169d630e3c2ea82a29d5f0e3c1504e798a32175420d46f1837a071404b820d01f239e2377c6ef0e021bc273cc09b003206f40e28e789d5b050c18e817c8f17146420b474d8e9a1e2a3e4c7890f8720143e4473d8e7a1f0a3ecc8350fb11e36428878c9d57051410647e78b12161c6ad47478e8e1f9a411c54307651d063a088228f4b1d1c3d247c58e821f123c2c8530f090a761c7829c9d531e14429878e9d4f1c9c33a4ea588fa0eb61d183ac8f0721443c14ea387460eaa750c7a31d3f210c3c84e9d8a8a15da74dc80d1d3320d43b14e978292053400c4e958296051c00c4e938a2a02b405480190886136426b859907d13a460a0813f00310e5e1c483969d1f1aac0c984d88ea300f4123474f8b7e1cac050821b0a42201c40687510e9e1fec3b18833097e03241f985e49d1b07cc0fd81da9d1737cc1f88dec9d13063c0c983ea9d0f1c1c38283a5074e106a742cded07e637da741c3a7074638441f98e1a9d0307d40fe81da9cff24b444182ab11cd39f638487071cf700d473cc0390419) (ReplayFast.packedGroup 6 0x42ce0c8836503a942c60c88350a0cb013483250af8baa02dc20c5091827a424282fc36d20bd3fee3528ffaa15b02341098f0521573a6c0644f3983223ce2854c0b304720a8a090c1210031429e10d901da03a032a852c1391ece148a84ac5d52129428e7e48422a1431a7c36748358556179209dc83502751dde3bb81b4a13f16a43bc509d8806426e3f0880c9f7b147c7de86cc8dff1ebc37f4fbf8e4a3efa84ccf990545425e1d483a709ad425605b82a2a12706440ec50918caa0bda815d02b0fbd1f8e3be87e2a11f065c10647778eee1eca3bcc1810d421de40db508d804a15147a1508b855a012c7dd508984d63aba843c3830f621d2c19d8131210b0ad418550838e82205a81cc35f20713f2605b8fc8a1031d243ca507f9f7a147a83ec1fd01c941ee2d985fc82c708540888163185d41e605380e2a0ef04440d95075843a076a3fec7fd101141ce05180c8a0e316a441c506f8e5e16cc76c5039a07a09a41cb81f103ea40e2836c70d10b941ae3f788070a4541a639b8f1c9e7309a479c4135826a04cc15b87a50e8940d60c09034a0cf06340c78018a06b0d5481a5065826e0582790c2271e41418e0c981daa0c308c418647dd8ffa1f7282fc1911e71417629181639f5e058a82dc7030e161bb282cc65f0e39415e1eb90558b86100a829c61b0e394146110904f8e6e0e5a826ce890835412e38282a2a077064481d504980660172823cda307e2367241cc0a10b7e20e2822c26910ba07f479c50438f9e0f42820c2131e0a40161aa9004a07f3a64406851ca07b09a4380870506a207f442e4835901a20cc74c88071e0e0ab405085bf1dde20d412a80ca82770aac09d503b84d240e642e90378e1a0d4281ac6a106793aae28b8eaaa0671cdc2ff50318fa22032817c11d003140b628284a6a0571fcc248502984360134813c523204b3ebc0b05023830240860db901f8eea202428e501d9d36148a80dc20302f9406635283d7097d405e136859ea02b3a541865013814a1012808c6b709b9403e088815ea01b025400c500b8762402632a9007827a1242802c18109f208544048775011a06da801c22301b940060a1830a9fff02a40724ffd815621761348eae8fa716a4391850103061a7c1eb86cf0fa612fa3bcc6cf0ef221727fdc18b097d3fe60558f369fef050c1864ff5806209127f9c55104893fc60bd80629fdf172405685ff1f8610627f6c19309b53fae2de84029fd3156c1e34fe78d3e12fa3e9c7d310b53f9610e812903ad3f8e7ea85e48bd304440da45e38bd21bd42f14fe1842a14827efc0ab1d5d3f760558fca9fb706dc7eccf030a413f5e2de83b108093f5641b85229fa70ec41e84fd19e92017a7e7c09d01953e160c1869f1f0920de40788369f9b02ac1348fcb8b963aba7e4c5d51d5d3f1e2e182969f8b15447ad4fc38a9e16023b2c0cb0eca179a7e0c69f09793efe28f86cf1f7b20bc4044fbb9d36032a760c80b02723b027c5c7970f013da640d88069ecf1d2c4034f5584423bda7a4c02d005e08327a1c7490efd3cee1128ef69e6707bc40e4839819217943b2c76510713ca62e484189e2b003402d4ef38d3e3bca782c7251df313e428f4ee98f661c9427c880f0a3d3b8e2e5829e9d831dc40b0413b871604ea749c0a71d2521961168f68858b0e34162474f89c61d3a3f8c64f0fe1218e1c68f4290c30e3c799485f87963d2242bc2151e092156394851e90a70c5c76048519dd2390a424c5151f15210e1f98f28907f1aa47714835870e3cea411c38f1ea920466168f66900b0ab478a479f8b161e7a401c39d10451f061d38ef8852b0e1c14a4263845a098a133c22d04cd09961168264876b0e741da42f9870a0be211bc22b046d08d61158234852f0e1c14b42f5870a0bd2130c22d04c10ae611782b8886b0e8421a43b3873a0eca1dbc39d076d10e61d084388efb1f043be47b58f821ed23d7c7c10f5d1d963e0876483df20440f7477790221dda3e9c81110051efe40887d280171efc005475b8f7e1d6a3d4c7bf0f511d2640287488fd320143f44833906a20ca3f0c8350fc11f4641a87d08fdb21243f647f390921fca3e7c8490f9d20be42b88548ffb215c3fe47d790ae1f5a40dc86110351d2e430874a8ff721843fd47ef90c21fba3edc8610fb51ec643087b08f5721843d5481f905e20fa3ddc82f0f751ee642187b88f3b210c3ce475f90861d7a3cdc8530f35205642888148e77214439d47e590a21f9237fc8650dfd207643186fe9037217c37f45279036149a40cc8190a4d205e40b8526902b20542934781903e149a3bfc81d0a4d07be3bf81ee8efb1e040f7477b8efa07ba3a5c77b03dd002e3a5800a8e931d2400547458e8a002a3a1c74300151cfe39f800a8e771cec005448389060eb219fc383067d0cee1c1833a867b0e0c19e4437874210da7a7c3891e9d3d461c58f509ec70ea47b14f3d864e3cf27dcc21b1e3d1e662c587989e130e9c7844f0b874e3c2a787c6211e1d3bb61d38eec9dfb0e9c77e4ec3871e3b0a75bc38b1d6d3a3e2838e8e853f0e3c14f42a5871e0a9220dc5190835135628a84d487db0e9c1f643e7874e0f9a1f2c3a707c9105628c84148827146420944198a321062184c38d06110c361c6830c861f0e34187444d875211321a6c38b06990d2e1c5834a88ab0ea422a444f8752)) (q (ReplayFast.packedGroup 6 0x1a625b3c5170a2a2d9c09584aea3f300c403051eba3d611f45fe51f782ea12ba8fac0bb1da147ae1d68bfca3bf1c1c38a91df23d547ce17391f0906f145c0b984a88bcb20dc2f251f197360fc45cc51ef8c0e3e7c76551ed81ae10820e9c47503a547ae28b84a8a3d31ca428f91e79eea19e2014c0290e75479609c82190e4a3ec428f4ec786323b1a8f1c46d236d4786012873a83a71c3c38385150a1614340e986e8a3bf05d434c8f80a3bb11a41d651db8a2e14648d651bd8a2a46f2242c6e10a2a121428551d983f2080428a850d235e07528ebc473236d475617186eca3a70b9c37451d18a2a14648e7c0830b3a0fb2246c0210e751006246848b08020ffc79951cd88ee1ba28e5c37f0dd11bd637a8520a393145c28a91b4a38f145c25751c5822e3e7e7cf863298033a8c60051c38e563ee48e0c8370bcd46fe1448234a37b1b8428551b78a2e14548db51bb8c2a3d628dcc1d50a1946de07f844ea36b0ea478751b38a2a14648d8c59107c946be28a86e50a1546b601983c2a3571adc0ce8350a3530d545035047a08e329a306c60d0d420ae28d3c225065a3bda7f4c03d1fd14696278862b10aa3dd433a4f5186ce3d4276bc72f1dad3c6678c82b89827096c60951a3805608d28d0c57f0b021724341519f8d2e16028cec76b0ec145d68ba87e90f4d466e0d58ecaa3331aac26a51978b220fa28cac5290489464e2ce83eaa3231764214518f89624614399871ca31b05e40b5820ca317142c0c98512a313142c2899187832613728c2c4b10cb612a28c1c6ff05f146062a183cb004e0eca8bfced5035621043b68eca8e9b1d343c050cf8cce433a137c26f03320d2a8bec23505621e743c3517b89823d8a8bcc3550c6545de0098270a2eb03dc3078436a28f451c40e4007800e0ae28b9c81f105945c615c87a90f0145be07387b6a26b153c89a516d8e761d9a8b5c2c917a22e1413a8bab177245562bb824b071e0e248aa51698026026a8b3c4dd0a2145961aa8afc9dab11743038ed4a2c719c43185155851229c27a3c407084515d602a8f470ae944961999124973f150c2ba4577973e0e341c78f3f0aed4526297827093b717cc21445779d462e7c8878b7507160e3c1c682430a52090400682710a7a00848a4857717fe276c8a18beb17a22f2c5d5839d07960b7c17082d9045e2e546048bdd01de18241998c2d05722fbc8aa87a69f171f0c3bf4c2d8b163e2c3cc480386662a322bbcbff221e2dd412e914317d60f2c013854313b60e2c1c6838f0482090c8a4800d0a522f2c138822f1756458c616857710be208400e801b172a2e141738281181218244014c2d862208140fb838d071219c46168c0905ce05f28b1c3110e120e3438b838902a6056c4088b9505ce1a624edcbff221e08141c581f703fe0e341c785370a7230146048b750482090c17391490502003429482e105ca2e540be8bcb170a07541388bd117ba056c0d58bab0666276a8b0c5290b69457e323915d8a5e16d28adc77302bd45660608067012145563e1915507d116962d28814a2930e2c1c6838f0482090c0079148a2af009c0ad8056a2ab0ff41d9515381ae10a28a8c38b071e453e2ce808304e1304e2ef85749007150c1ce873d102a200c2c5858907fa0fa4609514d8a520fa28a5c38d071e3cfa8a4c52b058d1d3e0c586a50e9d451e05281eea28b1f1439f5143871a0e3c8a0c55b007a092289fc5911dd944f602e913b801a026a89cc4071d7144de2608eeca26b124c899c033078d44c623a83aca25f1854323448189020eb2896c38b071a44ae0848621058d44a62c885b4a24f20ac2d551258002000c1338ea10571448e0288b1aa2431074072511f82b6279a3c8c60901de447c15b87a701ce1db441d8791022d447e1898315223b045c7cf8630973f3a8c5cf4f2f86661624797511b88ae0eb21dac3cb0a86009c1da51198926445e2a783c6a22b183c07b8434a22711ec1d651118c1218c2887c38d071e44360188240906b16fc41a4f29883a3ca2885c3830d42206a884c52b078a112424e50538c3e414a883c6a10d9d422600c8f9921111d3e155874ea20b16fc15585e6a0ab029482a47478e8e149a881c7030e2617e2880c64f0272124284ec21b0146427429150ff81461fd43f787e1100e101437a90e8a1fb08941c850fb833a1adc26c4fbd8e4a3ef287cc219009a417287bc0a70152006287ac18f031a43ce02c8018a1e30604350833aa1df199418750ed8e4a13942904e6389c60f5c73150eb86ea0e5a839c21b20e543a610d8522a173195409e82f89dbf089c0558edf21723aba873c4f9036d439609c864f091d434611390d0a1c70ca439a8ef68ef30d543bc50e186de41a284fc355213d437e405880d108e20cc33c86fb0bc1437629190dba1a643663d78812a1af3a5400c82bd061542e638290b89dbf09d476f50d588d6127285dc3172175434e18b81370ca20be2868c36f0721433e0a7849ca19b0d547df50cb84320582864c64f0ce942ee09b90b49dbf3b7c85d80ab0e0a0a8c018822706de0e441938060a18f06340ea50c59e5a210c71c4103820e040c10650c388861442860c43b095d299e27a84f709c6299a85fc41b083d42f609681d494cb13d427b84ef14c942ee11390b986de0e5a85bc00d00c142d639490278432409a790c3731e41) (q (ReplayFast.packedGroup 6 0x6e60dc81e1037506d60f381b4a4b71eb48f6525989f23c1478181baa4af493401e85d521d9495624484aea4a712c425784670939348618c8a1498673484633824f1865348612d824d1a414946017849ca49f194491b524d807a09128cdc6512335492e01d849b078d1e7e00e879ea493177c72352478846423a922c031005e0c3a921c72924830864291523f826e409a754cea9046948f6206923b807a0f12821d0430fbd3f4e1d88fd3247312443f787cc892f125c1065031a062148a91bc729245148d67d88522a467080c06e5231879638c2917c1811d9148b61138ef69ed31a947b4522b82061152914d1e70a45489e2048eb8a44b11dc25852238ca219e2910c2cb03a9487e0198f40a43b175420f4d419eea148a64acd41049a3252418c7271061486e206841e906319442f08679108e20c290cc0ab0539485e40688330bc1485634b8582a2db45b408c519da33a02428f5c1f103fa03723cfc02523d61e7c02a5213843e0752908c4091df9483e01983c4a41b182407782b8a417087c06e4b9981de2e628f7c18d02153a4e0fe8e92a34b11748f74c2d873e30b282ec21920b9429610c90a490730aac41c42c58a660b128b1c53922c52f162708bc496fb116c5be519b8e4246928bfc53b22fd304e29b8c12a1cf08548735065842e41927afd10f1ebd3c3e10a8f0e982b086c60a4ed787163b5a82bc01f233540ee0529056a0330da481d4f8583164062275c4eb1f09214e3948852a4131cdc77b520786aa43c279cc36b1e713c1610a8f049e5302b47944f3d8e623cf2747c5151d1d35a66b482891a7548160f881fd01c5480e033858904c9480626083eaa3fb00cc7a251f78d163dfa8fac54b0a9a1c72875c22121d546f628291bca3db194417b51e380ee01cc75751d78a42426c20251bd887646f28eac01301b2072c04d51bd832613628ddc0510626432a8d9c7130e1a188c7be51a78a5a15ea8abc03b078544260fd81f303ad052600781492211446e2c68534a1db154c1e250e5806e0832855c21f01520832847ce2b18f60f2c722506b863e090a7aec54504693d6628c80ad04193c3e273851e914f229c29a4c1d9c2e0fbc7084c1b8b3a020c28383ea9833173429a4c15855602848558fb8981f028c5f4c5bd08092f9e04084c907d52f96111884921e62f8628a908e97ab1cd48d34bc59f0e1ff428e4bc1842a06d25dec21b21d92e8639490c8973b0e7439e881507b246025ccc609056d2e46394821920d643925c5c7e50869217e15680ca906f14648f64757a226157c0e9885f021a2e7441b8b9117162fe40788b9916ee0f2c00e82e117a6056c8ab87570ed6045a5cec83717220b9c8898bf917322ddc12d8bba97371fbc4224b919d462e825bfc5170d1e05ec255485fa236157c42f8b9b1722115c28b851517422fe42278f59001e14ac5bf4b9188ae043410385170e2a14545d08bf907523c3c7ac8b91061614ac7ad4b9b90be446c22b91bb17f1217e88d8457021a2e2c22d845d1742302c5fe8b9905c2217c29b91bd180d217e5bb801d021a3d945e98f5d04ba056c335885e973310ac38c820704021c5401882e105aa0c2c0858f6d211209025c8c7070a2e1c547b2869909552e2e7518b8a971f0cac2544b8b8a2e14648f14b8988ba18c25c0c17b00c12dfe123831d063e12aa5bec1af0d8e47ba5b6c517095e190c2544b55821a2db23cfc7830ea51d6e11682890f3d12d63ad87ca83a72db425a81d309022e5a0e9cb6d16aa074c1408b9c83a72db42d08b9716aa074c25a4b7b88f214325b6c4b516aa073c28a850d08f212d25b5c6e90a212d5625a847d16f6120c5c344b58e1e1c1c25a8b6d23aa2db425a8b5505ce2dac60e8c1b0d922fa25b5cb6b0d861b1c1718be696d7306436282e317c92d5625a847d18021c6438381f90bf22df45aa84e31716306413e85df072e2d625aac70703f214545b585df171e09f41cb8b5496fb145428c8b7d178a2f041f78f0b17792db65cd84b5173a11f45bd85150a323c2c1f78b98896b11f425a828116f512d625a8281171512d617382e30e1e1c1c3758bd518021c5428a82df0d320a045c38b8117222dfc8eb86c70ce22e2425a8b6c97ab46cc1718c010e1e1c1c38a8515181e2f8417382df0dd6305434c8bd50d8e19c48efc4e316d920de23591ba88fb11f48d9883723be47d423a8b96a3eb0eb45cb51dfa40220dc1fa8b9aa36f11bc8dd48379802480423e8ea523be46dc29b91d10a2a14645d691fd17f208b4033858908f20e848fb875d104e2fdc41b850b0a1a2ddc35d81a1003616ac8fa8090a3bf3a948ef5201973a3a9460351ff851245f28fbc589102a183c3038bcd05ae302a8efc3f517f92d9e20f8bf6890b11e441b447d88fa2d9c242862508f2477a8f8c6e50a21121623e8b6723e212148fb4be985c62fa2242c483090a302a8fbc2e7183947c68f883f3075a2fc28f9c1a10a1947c623e847916cd47ae2a2802504aa08d28dbc471236d46be28b817b095d2d9e23e8b99010e07e41008b6703aa2e5c23a91af07e62e725b3cb970a2a11d4286447da3e247cc5b3847d23bd2d9e8f591f316cd1f8e3f18402a14f028c8534b679802145c5f88c0b16ce19ac33891f717a547f628b85190a8a150c8f1cba107922fb25b3cc0b23c62fe422c84b50e0e1c545b391fb85be) (ReplayFast.packedGroup 6 0x51424e53998e1a1c14374863b1ef94e5e2e68eed267d4e5634784b09a1f009c0128d0ea71712c411192f4a6af0b3437452b78c424d5a222c4a9088a143224bc71b0e321c4c254850d2716125c95b53938e1a1c14374863b18314e4610a9022a71f426c82a538d8e363aac26292b6a5eb4bd40be538b83f612a428684c5093911a62588469095d4e26081844ea70f1c6c38c81e0a60b4c14497532b942a4cac52b4bc18306139c5e053858e1a1c1416c82e10dd54c1e3868713260d4e0e24e84aea5170dfc386870525154e0610a901ea6ff1f3c1e94fe38e563f8a9bec5e50a3941de1089076a6f71c1438993798c821a6206fc1f30406037a9bbc4b1087e12ba9bac26926e706441b4835096a73e145a9537181fe188a9b7c37d0e1a1c14374863b1e614cf60cb933ca2fb15248be44418882144a77ac3811de932ce63580c1196535063948d4117414db69b189caa6d707ec10180851d214d162ca840907c9437638d87190b2e09c49a2807b0419431610d90dc9e5b0854774903490873cb4862884307ea38f29b4d03b2136147286ec08d21b932c665880c118c508de0158236a10f421c403536788f212c29b2c12d03b917a627f85e89df31c8477c536393020d544da53618b52441a616c33318594d7e1088980a6bb16342da535b86c60d42951c21b25454d6641786caa68f4d1c00c5263a4c61482993c70d264e3df28f3c72923cd4d5e0848452a6ab049c7a946bd90361af4339530d85764c341a753538e4a475a329c3770ca54d4610d9236a69f0eec01f509f8e46427a9a6c37b0246075295bc70d0e264ada9a5c109219d45f6015917ca0ff13e483f534986c60aec1375221832248841a753478e361c640809270a68b01fc99b5031a0620f429a1c5a924f14bc61d292f0a3bf13d48ef534181fe04ba711c70d0e0a140c32286ea85eb04dc17a4e219c46177c710533da67a1372978c3a725e24cfe0568414a67b136c2218512a67702a401f5339842a08644ee53378b2e09c299acf59083d4cce10f809901b94cc610c8a14a65f154c1e0523383e648ca996c0a9029600fa815cb4115d20294815532b82222d22994cb5914ae0d5459246f38e26127437983a918314c9e1be863b1ee14c96142834f04e14c8e3158e56a4b3085492c52f18a5a4bc2988c71b0e1a1c643829310a64316541f4502b96822d3c585902b16714c7e056841ea63b1444243531b8e1a1c147b884770dd94c6603a807304194c5e0bd8ef6a62b00dc1e253138ae62a92988cf5704914bfe74892ff00311116222849ca61f08548cd507d83e241f2986c1fb06154c2e009812ea5f31c8427a851e836b044427f872503694a860f992f8a1cf13cc9504f699ed23c3a86ec4f71fb53f6627c8fd921cd20c618b8830a01f084480746f38de612723cfc2192546202c4238729026e43743cf90baa61313dc42b4f899f62079c7c453078c76188a7c4c1111f114c1644f831711f5479e951864f23cd48f62a9923ca6030ec49808522a607152c2bf5301a136404a97fc11f02f94b4618e92d0a5fb1114311528b8c8a4a2a8b7d16f06b14bee18583090296091292dd25b0ef54be610180e2a5ef07c41cb52f5828a129a979c10d03654bc629885d6a5df06441b282bb069d4bb67ba8676836b084428f880b10121dc43ba81b502bd472e386870523954bae16786e8a5d3152c2bd4c198ba2306225dc4bb08054b9e161834ea5cb1c843158674a5c73ebc0ae52e18bbe0fea96fc1911ea14b7617086e8a5b71c34389843d0c7a188a3cfc79f24454b661d486210a694b5e1b98392a5ab0afc18552d3863a400233dc655027a1c3438987f30f5a19ea968c2bf20014b3e10c92a32522202a966c56f25953ec610c81111f6230ba379c43d096119ee247909108560ad431146778cf61bcc33b52cb8c9e19e2964cd6914e14b1e0c98452a57b1c9495e52c58c561b32961d2a50bf54b0605c820ca57f08544c052bd89ea146a95dd09b20754ae67c287dd8fba40ea95bc4dd03f612728ddc13723754ad610c813725414ace052902b827a40aa83fd07f220d40ae1d8865520554ac623384dca55312bc95484b0a55f04dc956c725204d11a6234849ca55715cc1e952a98876433a7d9cff51f654a9e27d83faa107420c5cf4fed8a0e3fb28add15b0ce94a962e48420a5471ca4291503fa07e031280fd01f03654a867d8851ca53f0aec769529d829e0c3a94dc4f30a394a6626e84670a254a5e1b89050999b13dc0468ccca52b0c9c79d5293827a123a948c1370ee2211c0b0825b244542e602590ba8f3f1e7c91a4a85826e04e454244b5804e0ed402ac4b500a920c62b688308dff0e1432a86ff21714a3e39284f10a3d40ae8158404a51b13a41eb8e388edf1dbc0b0528b8a121baa730c3d71cc14a2633890b4a50f086493951ed83ce215a3aac13723d91cfe02a87550e7d4a16394928384324372940c72b0a4549fe09b815ea4fb1cac28d42f98f5a0be293dc14d049149e62b69272a4ef3ad40a852758ca20c5c33c52738e56485c2915271820a0832937c72b204d49b67428cae9c131b243628e08a4d71af440d50c1a18212c2934c19d032a114a933c14f06194996394821b0a46498e74d80c4a34715248d15261890e129a3d5c7ab05f1497e20f80e0a4bb107c07141e18206114a0ddc7fb1f09)))) (q (q (ReplayFast.packedGroup 6 0x2aee5168aa906aa2a3252ac4451582139455d46038e561c945ac454b89e6138452a444589e64f2a0f0c24b04b234aa06fd3b501be05a456287050e1a0df430186e90c76191437684450a964dec02c82230e361c64389828525d6165c94580d325c60834253939b17ce4e340f0528b81c6481405580a7264948767488be4958b487406f80d7012a0df42a586032056033c382870d0dd219141d6844526f64ed402c822327921c6c38c85b70e2605a41068def25163d7c9988d9f26de4bc49c9801904ea041c24e8ac4a6df1114301837d0a961c1438686e90c8a4dec38993cd26dd4a2e382870d06fa4f9c374521d8c06037c1d293930ac9388e111812721ea0752301c4450e264ed406f921d27663fdc111871b0e32388c0698169041a05cc1be80d700b24b8c75185b10b6616842a5937b279216dc20f84090ba2180c998928b274e43d49ee938584960964699528b8a964dec2d08713208e1b8417492d927364a2c6d2938527a5180e71185b3083e17442228713276a037c90e93b31fee088c38d871901a605a4106817306fa3a8c2d885a10a964dec9e4870d0e0a16dc9d58d7d274e2f9487a85350c761bac17484df0a1a0b0c250860327b94eae90d8d7ca43b388c2d9921c9c474ed406f8ea30b661684222837d0a964dec02c822327921c4c0b48281240a4eac711830d27d52b169f28aa5158a15b496453eb84464eac2db8def2662367c9ee93e58496096469d53dd954a4f4493c8aa69dab14ec76a517f803e45fa3f8c4e10fe14f6e0e793baa6bf085c9af52e98bd64ba296ac66125a91d5618b8754a027170c80941498cbe0522968c66125a13fb63558feca4cf199c933524d8ab64932908c59524212e762a18b9ca2e308bc8b851a18a32468209ac13702694f361d493b9874a4e6a9dac37d2772152e38687050a964b749da86e8a7730df422280df26f61c343828713274212c425786eb08ce4e1e0309251806649429c2c2531a194cc654d932b96760c5458152578aaa495a971c40d21d94b762f59302a4df154c29a50ab84324b8a815c0d70bf5111622292dca04b003c03044458b661112711c71b0e32484c8558f44888b111496e4c2d9e420cba33dc95912be10b44a846038cf607949ee93e50ae62d5a2b5c105033d159601990ec892f3d8c2839340888b037c0bd83110e260b2416f938505b23c840308277248a0cbc386834d01be00c490c8713248a00bc01980a9001e00448988f21216e1684020871b0e3216dc222928b1c46119c24f819f260e3d2460c80db1b3e486c937856b20551116386834d2432037c89884df1e4242dc981858d0b4201042db8713095212749008497043e141c9c38603088a49bc2b2856b142a2c2c9988137204a14722b5c57105524a1c4fb45659b4a15ac2b28d73045e36346a28c2d1b3949be4f38a7f026e49bc5524445a436111224bd13109be3c842d085b7092e4ce499f8d9f24364f6c9dc932b19e54ee62b89272a4372a6c59c82a915c1125e06f80d301b6486c20f8409092d4ece01893c494930204267819e948729241198a42a763117466153ab9e4a4f129c5d3b919b14c6e66c845f1b51037e9d880df256a4eac9bd922f0e1a0df488d931b27154eae9d880df245e4b7295ac5ef01c148be2f680e0a2370df47b84ac595722a2456292b314f13b9e164830e9527060c0c08a9281bf4ec406f82230e36485a33dcee70cf60aa49ee821514813b9e2f2867b96ae2c2c5a78a57164a1ca41c2813d245d179639585e524f9175e05580dc81bf0df4386870501be4eca222ca0d167208649be40dfa6060df49d8870d0e0a1c4c9d086eb01be4dec07092332436494a06fc70d0e0a0df49d086eb1e420c4406f831f279a107c2ea85d1088a4a2c24f84670bae4e9c88d82c9260d175e99c870d0e0a1bac26f85a10b6e175c2d085b70a3a4df44058b0b169e19ec88d444586fa4e849e6841f0ba202b42ea921b0e1a1c143758f2127621c4c77393a724664ccc222911a9dcf0df49d080df063e0c4438687050dd6137c2d08f2127621c6c2db8ee7043e485a773d3392569037e386870506fa4e84375858d1e424ec425893ab074a154c92b921b1dce037a9f4c55504854f9e38982d506154f962db851d1e26202c585867b169d4f8e134935aa7c304e458453df96160c4c50a52b59fc62c2c50a932b25694f761548f130ade2baa2ebcfe31259037e06f85d6a6fb1cac9be53db93ce29fc5388a2d154a2a3454e8385026e1cac0c080a51d91485e07091eb24664cd2789c72b242e148206fc0df0e261744789832f061e0afc29a53d9988e361c12a8d08a7af014450a52eb8e1a1c1416a92eaa5bb1c3438282d925b9439e10a811121cd4f562a9840d0bad4f4e2db8aa51fc64f4610a8a2ca79f01440b04b698ae615c45b453cda76203829e5c4e1146d4f2611383731e9d4f1e7488f82a78b155412253c388da4d029e0cdf908ba37c29dfcc2b190a117463e53bd893a12aa9ddc47126814ee66d4845d1b414ede3038632a76b19042c053b38dd24e8632293a0a7631c34382828106fa1ba4320864505c24e2e173938aa7270df49c953af9d464e729d6c4f72043085481053ab88ce4e929d4c2a913ed4e9e467892d0552239a9d2c32f2747433c25753a18c8212c29cfc49d09514e766258da50796366a9cdc4b1094e) (ReplayFast.packedGroup 6 0x19f475183f31b960fd46e893b70a1a07442858dcd268a0ac45e6949d1d9e1c749da91d3880e4e6a767c5a10e16474a33ec3f51d4637449db850d03a2142c2d0872d1d9e1c2c33e86e89d9f3a8c1f98dcb07ea37445e682b1276e37349a2850b0e5a52746e783a1232635342c480670a1a068411583a70e3a166436993b507d6375c203840b001a14ec3038dc928c61524214881501763b3c3ae8c5b00360242a4ec61922f5525e75194971ba5526e26393b4a92f3a8c1f98dcb07ea37445e682b11b9a15449db85810afe17dc2f794970b321674a1c9499848e3cfc01a8eaea92f17bc2fb8551074e195c29a94630e3a1abc28553b79d460fd423c8dd08b4b14ec30385a5276d52561fe9180a8231974a0848398426023441c41b783020d540db432d8e6a0cb2a31c72d0bde518a970c4ef0a3e202c40487cf0fae4b841e9549395520ab44e554918512480aa47c5f30b6952362978452a62f089498b50598a2e4162a45c52b0b0152261bb904e9003107475c47e1a0a60b1a25fc3d70d4a062c7c284bf100207943f08402a23b181c078911ca90f065c22184d6819b350c6b783331af5031e06381e501994f061c281370ef94ece31485a70d954d860fd834e8ffb198415f830e897f14843fe84bea5670ca493b4a1f86de4acc50f873528194b9e12882550cf14ace33584b0a4ef1cdc1c952718d624b9a914c3772879438e11390e2a3831c8c9b04f478e6e48b2768c31b072130269f48f3f0bfd301615585bf0e564704a054bff898611325fad3c119c12fbe95b90ce856f03dc15b4beb8e264ecc1864bdd8b220faa5e8d27704192f2e385849c975714c42da4b958a5215ea5c2c38d028e49c45bac65d06152b4615e8306947f419c0ea479b9efa17e2158c79b056245ac5e58b8517722b449148bab07160e3c13e8bdd066629ba3cdc2b122d62f2c5c28bb915a248a45d58a3f180a15dc388838b0e120e3c1258bd104fa2f74170833318121ba43628ade85632b4451f8bb90aee021c14282b104960b645e842b195a22eac51f8c05177248a4901878f0f361e140438577041207dc8d18beb172a2fbc5fa840717fe2dd406e80c11da20ac25ffcad1175628fc6028bb92452480c3c787850aee468c5f58b9517de2fd4203879b0e361c2490f8bff0bf2177c7a382b0972b28fc1f98c0495a30e3c1c5914f17de28fc602827507e62e1251fd2b306a62ee40fb81ff071e0e2413b8281175648a45c28a3f17960b4c5ca81d50356290251fcb8506a615dc1c581f703fe0e341c7833315a20bb45e882df172a07540d58a3e9e8f02ec7a38bf4a56709fc5ee52298aee0a245d54cd78d161602652c31d1fed21162e192b28f571ca42b983150466488c914884503c61eaa64bccd7192e06bc6524bfd9d462ff22bac0c10ae9521628b851928e5520e078845d086f181c21b5481832e042a754cea904c951fe39b85f8a8fb493405b942ca8f713e410a8fbca8f3087c04c81daa8ef3df42ff4fdb842a3f6aa3ad3cb1e6d51ce2a783c0a8e31ccc3978646a8df089c1c8546d882651943c550fb8a2643eaa35c19d0d6e0d3a196c32d044a0e52a34c54f2265519e1888394a8930e9ca24546583fa104426e54638eae1c72a30c373072d517e20984150e265176101849ca8b707f426e54598d561372a2bc19b032e0062808c19d2021515635786b30a69514e0568418a8a302041f5544f8a9a197c29a544da3ea1602a25c49308ce1304900852f089951262c88534a88f1fa4420544580660182a21c00f025d51062388f62a87f01e400c418589460182036c78d00da099c0c2873a856f183c15b543d8e620e4a92dc6c50a7616aa075c0ed01d603bc92d543b8062017aa1cc38d0cba1c72a1bc5af0a693b1e10b804b1d8d464e0419192a86b10740558ec3285b00f4a1654338af214d2a18c65b0d3139ee73d8248a85f35646b183cb188550b62ad83c4943b27440258a1ca85714a42c05429848e0c0438e49df945e012c4ef4a09951e012c504477783021ddc81a5427801a02bca12c2471d85186630e86190e39508e32f871d0c3a1272a10cf410a9e4c5401e8ec2a83f1544123541d8d2e3f0a308c6130c221c72a0dc1231f3150663998ed89f8f02947e354178b6617ea32bc6590cae14d2a0ac73506523d522d6c7330b5a195c31a8698a8270cac2c15411864a3fdaa07c73524593f567ea8eeea5af1cc419492d6a81b0ca41c9540b8e5643a2a04c3e3083519ce39390e91016203442388330ce61bec2f3540786f241a2767c06121ea3b3a9ffd3ff15494f369e68aaca80b0f0499794038aae1c72a00d1f50af54ffe53882ab131d4ff67f482a30baa4cba9fdc11d071e3e64106818f205d4fe600c8f9900620a8a9fbce5b1f1a33e29fac37b024e07729f9c14302f94fc6389830ca7df14ac2bd53ed8b7e206a9f5c52b26294c6e98d8da2a7cf017c016803308314f761e380370f154f4e019805ea79b2afc2b68abca79707d40fe8099269a43da9dac59907c94eae28486eea7271c3438085f8a71b19049bdc37d0ddd4dbe38687010bf91d5e2bc8f0082371d5c60041158e6617fa001c11b00060452978c54f0afd15d601385df0a6e096c2a183cb0ae94bae07880ef1b9d4a2e12c824f1a3549be8c592130a25335e0d681b119ad2c761d2926e958b293c58e83551689)) (q (ReplayFast.packedGroup 6 0x298e27184f709de298aa66c7cf079d52ae056841d01c54e165f2906707ca1444421502b89f6390a5f0c28120552e067e187f5a99a4bc4019806106562e04396803300c253345f080d7249a1fd425191ad078e101c2948ea30b6a4e149364b8180660184a68924d17021fd434c8625222652aa803c4f9042a3efa3fad4cd249a01041d7941117aa29fc90d84a31542195480387f50fa20f3aa68c5570cb644caa67c4c30d7153365f0841d0309532e755871d03321d8aa1fc4f509de2b025f0c185015a00cc1d294450946088c0b483c701c614a42a9943f1d4640343c583eb05622f82a64c4cd090d061601981852359531e5389013153915962e48564a98b16342c7871ca19704dc18b90caa3af02942e191d6a87f004ca1f52c1a6324b02a61d1ab0a2153064f182ab12d9412e0f9820320960e5aa5fc9e7055a25caa5ecf310a6a164c75754bb86f60772a5cc7010c4552de2c685931fbd524684a932129211dbe32a81390ede401aa5ac1f50e0a3abaa48ceb9053d50fe01983a5003250fca4854b38c2a114a31ac6350a6949269248e44a963425475c54af855a2a7aa56c2d90509099653c82ab1331001614485891eba001413254aba956092c1278df505c2396aa55cd331a6e0b84945549f864e527aa54cae505522d22a53c73328ed529657282a71381430e8618512a9434cf4288467d8a5e19f2402c80529422ba2a51c1f50545528615389c6a93f0dbc87e549d86e23cd2a4bc0ad014e0fa2a48c0730f15518e30482b89a3b093c68e544d812e4c2a50fc1a501da0462508ca1f14214ede38187130bfd0a2e1458f32800f0ccc0038266879349343a88fc91da60f229dac6e10b694c4e05582a2a5d702b42e4841d0f153f5e0518fd72137426ca054fd58ae21cac7ea529d8ada4c4a8cac1430c013b3e333929c9b8b130495b467d84da2182217c2e105aa3b4a0e8c0270a860e8400d8537045a019c2c488170efe1f143a4842f0769008675183f31b963734010807d01020ac45e6867d03a2371233ecea30cfa37241f98dcb004201f40408dcd05622f340138dc598b61e3c1068169216d1e3e06d81771e2919f67518dcd07e6372c010807d010200341588bcd080e474c21083c31a2e19f424d8025041a036c62d4683a3a637220e8cea303a219f46e484551ae519f67518dcd07e6372c01080831a9a07448e98d170d0635ca2bac4770cfe129a010cea30aea345c0e88dcd07e6372c6b9802118b6009422a86831b9244e46a6402183a23a8c2ba8d171ae6093c2ef83f31b960e9c6e680210032017c030813f0cf900867518d731a2e0fcc6e583f51ba24c54010802d0d0635342ce8dc51d711a0e127949105121e3c3c28f5c8cfb35cc1d382b101a62f948c983e71d6235342038f29051229da2bac1d107e63a8c6e583a71b9a0ac48e98dc91ae6115462d80310aea50ec8fc867d01a62f9233ece9123f115d61f58eb12329115600d857483a33a8c1f98dcb1b9a115468b83f51ba2374c0e8867d0aa21a0c0068083048a3abc3cac5ef26051a0e7518dd307e6372c6e683f51ba20ac45e686830f2a3b3c9758ebd262b166426383eaa5d750ac2c1841d07d11a0e7518dd303a2115468b83f31b9637348e983f51ba219f42a883a7010e09141238eb10982132434190cf25d63aeca408018a5d70e9c1588bcd25d6036c74a820ca5d748cc7c18b75095d474e203942c8f2b1e5475184551a2e0fcc6e583f51ba237346e98551074e0ac45e682431d62131c210840907c210a42fb871d0cae1602758d1931f920f9a3cacea308aa345c01c83f31b96374c2a882b10d060f9c1f58599285646845ba46839d460fcc6e583f51ba237346e984551a2e15445e684c70842102421485f72872160233ec3a703fa080c01a807d22f61304085801888ab3a8c0e88cdd003e37341fa8dd107e6372c115845500fa102c8bd83e91d7213042948d4d25d6373c98a80670742372401587490f2a19f222acea304621a0c22a8d4d07e6372c1fa8dd10b3a464c2638dc597ce3ac48a78363069d11567518dcd07e6372c341840907fa474c6e4802b0a920e7411581d119ba007c6e982b1179a0fd46e8806708aa17dc6b994910f2a1f0c3a483b701d24bac24484c1276911560338ea31b9a0fcc6e5868308120ff48e98dc9005615241ce822b03a2337400f8dd305622f341fa8dd11ae6524414487950f1e1f0c3a48785076e03a497591a30912130412584550b0637143498618a76b186422a46839d4637348e98dc9276e0fcc6e58eb91a9a019c015839d0456074466e801f1ba60ac45e683f51ba235cca4882890f2a1e3c2c187490f0a4bac8d184c104964d149da86831b894ede75183f31b963ae46a6806700560e7411581d119ba007c6e98dcd05622f341fa8dd10bde35cca4882890f2a1e3c3a4878525d6468c260824b07ca4ed46e286832855474e7518dd31b9a0ac45e683f31b96101c2a78f410f8200349908ebd0b0107467518dd3292e07428bdc07d08160f9a33ed4911ae507467518d171b9a0ac45e683f51ba20fcc6e581d1098e3b3c75e8ea307ea37441f98dcb1a2e074426084c7276e37341588bcd0cfa5132767c5ef0812107a33ec7030bee474c20f41d1a76e3a8c6e683f51ba20fcc6e5867d03a21c0c2fb841f080e3b3c6e793ef22f53b3e215939a83a3) (q (ReplayFast.packedGroup 6 0x537449087d507fe220c00883a5123e1084467805f009e321a3eacccd09be220ca6e892104364dd449a87250a42201c1d483a70faa249c808890d01464d4c88594e3124a0ec448f54e3a9c624bc66684df1106086c9ba89350e4a14844058771074a0ea486784a311f6227c48f91bb119d538e1d283a90ca2193c47d90cf12494dd6a6e94e3084241ba37ac88329ba248466684df0146086c37a83f929ba248444180a30436333426f86f507460e9c04383f70b4253aa3eacccd09be220c10d94dd1242028c1eb93750b420fdc37ac7d50fb21f6c40686f508054dd6a6e83a3074e4dd4a75c4211df54dd6441821b29ba538c00a809b26ea108476c4ccda9ba24842108ccca6eb138ca6e89210e3e1c042909375100e06ec4864ccd910600541d38e63124e4e1445c809b199953a69c28926a9c724b4a6e89210b7a0e8c212872b29c6539c49a8bab0b52391aa73d4dd12420ea47478f39124e2434a72c4e3097d538e4418015074622e404d94e1811a3302a6fc355220d53762ea94dca1ff243434f9011124d402e1d890ff201553761d283a7016e106aa38c883113e012c4674bfb914a2fec828928ba51651c425454db8746395aa38d385024e4c5c0fe94d928e14a2e27783a50752433ca6b84a3251553661d283a70b92106a945c3a329b231fc94586971eda37cc6988251119d53660088060a9af12c41d283a90a5a051424e87030e26049c0ee8581299b0a042fc4bfb914a0e9c1d48bfb09e213844639199118138be2e4841297f72294a6b88770436147440394cd07460e941d383a91c9638bc71c8bfb29b222ec2e4841b03ea413c45c54d9874a0e9c1d483b107fe22fc86784a3116a23149cd87290ca21c2c40d84d5096e2302a6bd4cd07460e941d383a91e5222ec2778e2f1c720ec41eb88bf1182128c26a94d58e164e6aa66c4ef074a005c09794cd1e5222ec1d183a7075238e48c284a9093a07ec1eb90971181533644a8011074621dc02e804d299a31fc22d8c2aa99b0e8c1d48c7ca8e30e8c1d49471299a25144a184e9085a392aa66c3a3074e0ec49468956a8e30e8c1d283a91c5e38b422d8ceea70b064c84b529d89f613a44b1528b87460e947b3ce5318fe0f2c71748d787460e9c2d98842914b22f494581dd11ae064c4a7819112260e0c0fe81f102fe51c4444821b253a248c791895509ca049c82788a512a24e147b38fb8a9970e8c1d38842a8e34a2c1d183a71086248c8348f2117554a2e491905111ae07f40c9894f074a0e9c94584151cc62502945c95111ae07f404c88890322244c0c9894f074a0e9c212874f25154a761d283a70142028c94e48d7a62e229410c9385124650546b488d712a6043418c872924694e161d283a9026e04e44804e79816e39e298bc21d024e07624a6c2bb16e9240648090cf12994a764a0928b9cf223b291cc323072543b629585790f35436632e83091f364bea821c18d0246076276dc61d089935a6110837103b134ee2d4937c9823086477c90d90ea92fa61b7831b24ed2f663a89094971b51f47574321844a1cdc1908ef697030c6450c4b4f951a2aa45a0d0051459063e0c7803327a602ac5a0909521da0a8a5a0c38f006601849e980ab27fa088c75583a5285a1d447e481d7063a01fc86b4ae98e3a13343fa4ab78dba1b5438e4a55863e2dd20c7c033031e017a4d1c2a913451fd630c84528f573f0c2ff456595620aac539418f8066063c030455785760c3a0f2c41d0bf5075e2ab86672265063ea4f81d70e52063c0f280ad0aca088c02083af074a486c5748be9168229043d58ae6831f075c0c781e5015a15941118041075e0e94154949f24361ca4a698b41042a2d3c52b87aba1ea3a8c1588eaa87a319443d541d78fea15940c7949f156d063e0f28a55080e035c056856504462e043fa8041075e075ca4f921b154a2a9c94e872917b20f445a093d10fa22a840c7880d1d56146c60883f117192fa610a8bd98e5615b481841d7a93e295406b856504461fd40198041075e0e9490d8aa7253a1ca481883d127a21f4487a902f03ae203426f851a9683193c94e903107a2078c91c4a55a93e088c0f280ad01c615945c087f5249a486c5388aa7253a09d46b441e58aca2e043fa924d00820ebc0f280d314aa527c5ec4a55a93e2adc90d85731a76092c0bd8dfe83cb15943fa8041075e2954a4f921b156e1ca4a69857303ca0f443e687db17d22ba48098b4097d30aa45f48ae2956f2d5c1548aea94ab00cc1e2852b235a05142b2822317021fd402083af074a2f641c48eab17ca419c7a2817b092612841d693170e3e1cc4323850f14aa146c40387db156e2fd49fb8e570ce229e48098ab897b3486c5388aa7153a4a7436bd043202515965c091db006601041d783a50aca4a2c069841d235a0f142ab86d717b229c454d8a9d202653343ef46d78a560e2439b8fa10e3a3b6c36b879a97b300cc945841d078a155c29491ad028a3a8c06b80d30aca088c5c091db074a2f642fc87090e5e4e147554bd981a617d42d98edb0aee092c5ec4edb828a088c38e8eab17ca1d8ca658edaa517088c5c085fb251602b414080e2a5172e043fa924d00660f1429591ad0aca17fc397903302f612841d6947125162a9c5548a9f0c563922945d28b1c892f662bb824f02f62f6255bcab7202629d2a69c5732061) (ReplayFast.packedGroup 6 0xe6419080ab29ba176406f8fdf04f6497225cc3990b6624b4a6e8921064622e427383210b7a1cac25f837112190ffe254918509390e661908371121a0c8c45c821529ba24841d183a7075213dc48f851d100e1fec7c2892723321aac28184dd12460ffc496841f0732021c77d43ff864622e427b821506420dc448694dd1242147440387fb1f0a249c8cc850312460df406f86ab0a2a0e3c3978fa91ee21c742af86250d0e19247bc892e87331764395841f20fa367c02092e086e3037c7fe432386423b7c0559019121a0e9c1918fed124e0dc4a6e89210132532c26f8f850ffe1f3c10f85d700823fe448f841f0e5e3ea42af83d286e353741908edf12420c8c2d9892d0b7a1caca73432386423b7c49a83231ff2537420f432386423b7c10f80990bae0104a6e89210a5a0e941d48f93123e4af440587cf079e0ec449290cf1eb50c861ff83210f6a1d941758323002214b41cc8371252e231c392824711623b0c25c81f5112a0c9c90444b980960c4c91f437185d60e6419184df29ba21dc1b888bb118e230c39188cb11610dc619184df06e2505409b8217070a0baca6e80110a5a0e941d383a91f46538c38187010e0a091c8c3904b0546127404e8521100e20343ed874b1d3212e446e90b912c912e642f88d511b2236c46f8feb09722e4242fc2170096217a43bc32309be53748439415214a228c45588ad0b7a225c156908a87333cf41cc8f2310ee22521ccc3730e6200442968399072d21de19184df29ba0dcc3988ed1072d1d963da83ff06420c8c26f8fbb0eca1cc41b9887729ba0c6c5f48ed107291d961d283a90eca433c18d8be91d8e230c46e8959282a3d54025813912ca1c7c18c90269d8f537486690db1176250c46a94151d8e252286dd0cd1196527445848cb8146085c02588caa19b1c7c3918f55118d3b4610b8221117622c446180a300961cac465ced10a411d9610b94dd116a23fc4858221282a0dc448487211196012c3b2904f120d1d9605185bd055a15bc3b24fbb87fe1ed47dd88b5113642961b883271e69422e2b791c29f770ffc3da8fbb210f527c44a4fbb86820ffa487cf23118921de79188b48f6b0ffc190832309be21dc3da890f207253741d283a91f76252c48e890b01460e0c0c090cf17d225744b3872b21493eee7dd836f06aa1a8410990071e0a3cb42d0880904be1dd41428087036d3eee81c821329ba244447c80a317d2233448c908b1e093b461568fba921f1ed481c83230426137ca6e80110a5a0e9c1d482eb070a04dc1b7890f1da224440518f05100e1d2c0bf8183122e1374380870d072e091ca514ed18426137c39290050a3d2ef63929106921f0dbc109894b123a028c0c093c110263ee49218967256625a23dac32329ba1ed4051949f11451ed681c83230426137c3da949f115e226c44e86a106aa06041b78be906360e4c4558703210e3ee23dad0390f6a0604a4f889c8f6b1ed4409949f1e0a22ba3dac38505d640e41098533002214c429683a507521ed43be8131027a091c487949f113a229c81a849d04be1c4c14f490fa93e22ba445c3a70752243c808893890ef0ffc398837724520e5c0fa88771d860c6c7b648778342005404d83ff06420c8ca6e83a3084a5382191c4df002214b41d283a9177a21dc10a90db111e1cdc81c88811da243347d4855f25ee224c91483770622413c0fa8ec3048e433c191888b23ce224297bd03911023cb412f8fcb06de48e60fa904ea19b08542d085b3219a224a86dcbbd10ee0854a6e888709be16f43958521101e436c4488735074a0ea481c888107063b4440e864906de48e41cb887f03e6195424e888aa1b71cac26f8bbd10ee0854a6e88870a42203c2de83a5075240e444083831da2414640e86510c9e3e8643f90cf11153b461d383a90d361a843528893111a1cc41bb92f709b9397e0f88394977b537444384df068221fc1c2941511221ca43289297111e16f4666880710362ef481c8880999b1ca428d4bbd874e0ea434d86a5230e22321a0c22106e23b42190c3ff177a0d046668e5f06420e941d493a29cbf21fc72f834111223334791919910ee22341b987290e6e413c7d081f510ea3b0c11890db1e1d397e43f83411122333439b889306de41448278fa110ee083c0fa88751df23b0c40582310f5a434a1a0c329199a0d04008852d24120e660fa942486831cdc2e5838f0a6614c4191865d073248e40f881f303ea07e484b8b751f961c741b983410d71221644788850ada221c00883a3074a109c72f908f07620174250888a999b2214a6e8011074614b41d2842700be15fc8474bbd87fe33347918bbca9c71ca43958964977b4a5c9c294dd074a0ea487590390e3e1c0c39a94e311aa237447088db119a237c05185bd177a1a7c1c1818b0436201c407881d0e96193c098849d11b1538e9c283a717561094a7194eb12be398c4a354eb855a16a46d954e3874e252c731896286f308841bc8f4e999b0ffc00a809b1999503639a836f281950a645a90cf117d4dd63808396a6a7139c4b14ec78ade3b1a666d4cb29ba0e8c9a991990b661094a708ccca3330e9c1d49198a6a72eac1b787370b9640e41c78533002214c4296904f24ee07c40fa81f9212e3b0c35c9428999b0e9c45d8e631181321e27c84e511811f5613482848deb02340db43ff8dea))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc45c8fed124e0e661eb8e3485e7247c1d280f3074e4cfc490832111ce02942e1805b126a0e1c299801700220e8c29683a9042a13dc28e88070fb6101481d83b1124e24948088463219e0b1c0bf824911f61d2c69782f31b990c8ea2e841a81e7016c49a83992332249c1918087064203cc49688e71106138c60a43998646021c079892d11060c8447384df18290c8e079892d11060c84473832309be3054441805b126a0ea420189271d1e0e62201c883080612cc19088e701e624b444184df1f72201c7838f2704be016c49a850d0e9e417c486440380b624d42848399811a22e2191c88304360c8447380f3125a16fc73f94cb0b423f8a079c05b126a0c844738883014203cc19184df04360e6449094d903fa07d4101891f0a3a203474c84630872248c28488b9011a100c0624463874e0ea4a2c443980b624d426f821b0a3a202c3f683d908ae0e941d489270a1a122c0ea8439021a1c2c231849d085a2492245c50d00b60dfc49a443980b63dc449a43d988ae137c1d383a90c4a1b4c371846509ba04348dc43999106086c19184df01e60c84473839926d2249a1ccc05b126a16cc10d84df0642005429883a7075240447478271121a22e4046828506a6408a191c0f300b6235c49a40f380b624d4441801501360e042d980f31246142407ac6450ddd03ce079892f074e016c49a8fed124e13a4043832111ce0284394839881e7016c49a85b30642239c1d183a9271a19040e788cf054e4e2a02dc32111ce0c8c45c872501e6168421c83d90d8a146c406837b1d32233c741805b0f6a220c050821b054e032202dc323117203cc25f80f508720f64282892306f618ac49783a70752461c380870b0326404431285a10746016c77d40f581e60e9407a848b12423ca4302448b924e0c8424588e681eb249c21c87250642239c441821b0a42201c3ed80f52076248207ac6cf01ea1792367c60501e5179625f832311721aeca6c81fd03ea142c1bd90bc81eb10e43928883043614844068e990642239c05080f4897f03cc21c83d90d8a0c8c45c83a3074e0dec60e4439864622e426f84e529d10f6607985a10e4a0c8c45c84bf0642239c1ec89230872532c04387b51106086c60a8521125a202441786cd06a64a2c48f44398e4a0c8447385e51106028410d8521101a3a6421c80f5810e03d2316c271050918162d4892c8bcb1ed421cc3d901e6168439284bf0d760c8400a8531074e0ea42859011257a09c44048285105e0d4c36643d981e60c8c45c832111ce0e9c1ec8505124e16a4496843911064bac490848ba5764af221cc0f3064622e41ec85a9125a14144938725097e0c84473821b0a42201c40487db105e40ec366892106a653640fe81f5217a0c8447387250436247c050808724c6100e02788ce87b303cc2d08725064622e425f832111ce4e14a658927010e1ed4441821b182a1484496880710121f6c41786cd06a640ec49094d903fa07d4a6d847f03b103ce27a85e5125a1c9419188b9097e0c8447383a501e64e1449392bd100e20243ed882f20761b3c49083531e525364441891f013a07f40fa8e8104362fec0ec80870252498c026889e81e71aec07984b30a160f6495e84f50bca24b43928323117212fc19088e7100e20243ed882f20761b3c490835329b207f40fa90bc87b30c8c45c808707b2026444143d989ea1c9419088e701420e6610d8521101a3a6407ac399019103ce27a8725064622e425f83a70752249c80891870a0a064c3858701124603cc07a85211f7e20241a987d7105e1b2c312862b125e016c04383fa80b70c8c45c86bb064200441d183a907b2484c0ea821d00b651c49df43d9802a14c41388285291e47ea07ac4f50e4a12fc1078219113e146c40487d7105e4a9c367808701e903ce19188b9124e141449183a70752461c386870109ea17944968725097e0c84473886d074a104c490876501e6083c10d82191106227c07a86cf01c217fc42c891f0082157c9bf40f5864622e40c98353024e0752079c0a50b8613d4392838707360e8c1d4852123ae201c40487db103620bc20185470d960f64302862d0efe1fa4720848b087203cc07a874a8ecb0c8c45c84f50e4a021c04c88830436148440487d707f517962f285d906424e9a2f2c76509be0c8447385bf0bc91ed6191809911711d962ec832311721aec9c2892709ca1d945d5809929951d9619088e70b7e17644418e7f04364df225fc3a707521a8487f43238d760c8c5d5832111ce0e9425f8f2929b2220c04e90ad07330a9c4674323874a0e6425f83231e5224b225fc2150e4a140419088e7074e0ea44908521100e20243ed8775105e40ec82a8927202224340db83f329bd0e6610a87250a02068435d801507460e9c1d488830136210c2908511101240443ba86f512190c8e10a87250a02068435d83a3074e0ea42d48f1f101220bca6f890d2022144472a432186420c8c1cc8edf117224d425f892d0eca1ed448686a10fa716a480347b58eca0e6419083231dbe24d425f892d29ba248445c83a7075240443e989268ecb0c8419183991dbe24d445c80ab06a60d544868ffd04d20a74386834d05763db225fc32306420e6476f88b91fba097c49a8f2d1f9a243225ccc8726a6231a1ccc3211dbe0e6425c85b3125912e625c89270d560e9c1d484dd03e2) (ReplayFast.packedGroup 6 0x137c28f880b100e211c01187fb2196058445a886b0262079c0f68139026614144818905093a1a7c7f38fc10c92206c1ed81890cea19e429f84350c521d1a076c10d025a057c09b88b480470864392839b07460ea43d68023031203b409b86510eaa49d4869815f0cea08bc077853904aa1514012810d003a3b2c243876709be1e0c07388150a3e3d7414988070b82442a076c725004606243f9821908ae0e6c1d183a9116a21ac096848709be141428f890510121f5c07680f1003a04643b3876d0fca210421a910117424b2c2a186290b4a2e741fb41898c16189c33a40ed84321c9428f88070ff60e941d383a902be479409881e712063f9c24e83d711fa1c4c47f804d083602b443f40238f5a08641d183a90046057c09b88b5025a33d2011c2190e4a115c1cd83a30752043400e848709be147c4038813004603b408c876701ce08d4168818b03120a4c435873b009223f2149c6510eaa518c33a423587360e9c1d490110a0a22dc43388b5030e478486940238ff6137c00e8457074e0ea47e082d12022141445b8859116a442c33c87552782434c149853f01de008c12a823502321db43c442d187460e941d4890524ea0b4449c41a587460e941d488af12d2086439482f309be147c4058771108e12e425790cf121624fc8659275034a0b461e58e2c834b0b443948219062e432c93a81a502be0074306c539234912e6457821912d21ca417984df0a3e202c42387ad0ee2115c1d183a5075212e408784af0912433c485893f062e1d5486592750ad2069430483cb0c6638b45c5883a8973086439484df0a3e202c3b882d10c1a057a179c8af05a225a410c80f707460e941d48487021a04b446384b910161dc40af83172746242a168c3a5075204e409b82f281ef03dc4b488af0c4a0b4442681a50c1b0c6447044b98e52086427b851e85a3203c92141a58e520e941d486751742055e32882f281ef0c8407b82d108ee0e9c1d4860f09aa12e402d83a9074e135439286250c1a0d4c43d87030e6e055c45688a9112a2264455869f1e1e0d541c385bf100e206c32786511166226a0abc73706a60ea41d384d50e4a086428f8807101220bc4438355034a055c4b089650d3e16a436541578432147c40588470e6e1c0c0ab8ba10cee19d432888b3120e15b447e48b3874a0ea4867831b261a2452458c3a50752238c86788ee82af1c0c188831702ae22c4472930d11c522c638183871d9202740528e8712224c3447f4887918a22cc46088c310b20e1c34f93ec90f7189430683a9074e135439288bb0432147c405884710f6231442c8675063222c243dc3a9074e1354312860d11760d4c39281a51e3a3d8445f888710f6232405083871d91221e7b088bf0432147c4058771110e23d443e831900960582443c3870432147c40588470c4a3d8445f8ec9013a02840528891110e0c6433b94d90ade223a45fc10d002a055404d8c2091770d4c39288a9112a2264787821503563c74406889710ea3a6445f460f8c1e425c25c88ba917f0a9c05080c89177189434d890d06a61c0402d82e1072521661d283a90c9e1944a14460f8e1a1a6c3858725074a0e9c1d4817f03f607f424e841b10b213e444a88c5116622fc45d8219070e04e4327860e90b307c4380869b0c4a243402d835305c20e52307c5c3228d18361d183a70752243434d86a10d3e135448b835d1c2d0b4607b847709ea04341bd82d11ad2016a168c10d184e07c41d18e430852413c02d40f788ee03dc09682d109ea0dec675440192ae433c48242dda6b22022168c2d506a607741d383a909ea340c67f8cdf04ea183c42c8cd481ef189422b83a908fe10041a982d105ba23ec25c8d0319be03dc486869f22ea1832486d47b1f7a086444a48fb8e4a0e941d383a9212e13540fd870b0d361274185947b117e22d444a88c50272193c18b821922b5100639283a5074e0ea447d8ce719ca2e4c6748ceb09f2321c44a909709aa08640bf81fb03fa1c2c34d870d093a106c45f8401117523ee31283a311f612e467b48fb8e4a0e941d383a92022425c26a81f103f61c2c380849d121a0d5444a88c511f622fa486c7251236227448a88fb8c9e04e410c915b28ce016a474cf2300b5239e398946091bb183c42c48d9874a0e9c46bc41f08522356056841a919f1a8434f891691970ec480948b9a93e016a441c08d182921de1eb8ef290db080438e485f8cba0c2242cc0f705730ccc15c8ea10f311ffe0c8834a80d70dbc93b402980d600a23f4c21b207d1cd639a8f1c8f6b4a5c02d47658e4a3f62367c0df1fbd181619088e88bcb1cd41c944bf85760c24183870b26c1122e2df85bd1292537447a440389be13d427189692332258211bc549046d0f6638586e885e7242c867895c81e70e141c388e280b70f6445c821501e6016c49a832111ce0e941d384f70a3a201c3ed82f3124e40ec201892085e70bcc079805b126a14b41d283a70d56118c0fe80df06fa106c20f872f0b663dc432084398b0217e21ecc3a501e60f6449083a700b624d4201c0ad01be106a1ecc3a700b624d47f6892701e6087c179832111ce0ff421c890d0d5a0db40c88403083e142481d80991ee2248c3ef87ed07b110e619088e7074e016c49a8fed124e101627192b888070db40c8947885e703cc02d893507460e941d3933f1242)) (q (ReplayFast.packedGroup 6 0x541d188910ad204cc462809b0a2616960468cc482672244099802312a613bc10d851d101a20cc19088f50ad225a439288350f6a25922b4c05b112215a4448832111ea04cc011895309de005c00a8c1512ca016c2d992971e7a231404d88ad025e044464e413391221694099802312a613bc10d851d101a3a641d183a7014203241f98d9c8b4b224419088f5054e237a21ac3a7075213748c584d487370e6c10d813a88070e1c09942f38c924e6a062c9650046254c1d18969175613ec2d48e548087008c4a983a3074e4a32011c04305e622440628949064223d42d288ad042e008c21a896108064da2062c0c529c6016c01194d903ea5222062c0430b4a22b41798891042e148c02d804305e62244011880d1d3203142b4c08d121d031602182f311220c8447a80a10b4a22b410b80c5009a24f225dc0df26250bce01182939e42016a0c3c72f0b6603ae06f85f8808716943028023086a1aec22b83a5074e0ea425790cf0086183c1799243100e1f6c3fd862701d602ec97584bb0e8e490c40588470f5a1ca41d183a507520c5c32892750eaa19d42b483cb0c1218cc716883b0fca4452075d2431016211c3d6881304321cbc1d283a9219e1ca435d84570c5a04dc18b92830c5208ac012801d08421d5493a8317074a0ea4867851707365374a6c85c90de603cc04e82090e3a19249e0867501d6182429c86331076039c39d8187052518b647e804d10fd189e0118605074a0ea425790cf0086183c1798627084218b4a44805a8c4f10d485d89052486201c3fd87db074e4bac3134747920a189e47f84e320763e144588fcd11f10bce0118435074a0ea425790cf0086189c43a82f31136228444b86cb8ae60c549a8462791521ca41d392eb1146138c28d88070fb61fec81d8f8511323f3444e460f8a5a16040119417008512ee45084bb2485010e1d283a9095e433c3028023086a0e9c8d3862728be010c05d8729086a183c921851b09c622a2307c729086a0e8c1d283a70752202c40387710976423c020860f1152226c17988ab11460e142b685bd1cd6399425b881a8c1f10d41d390cb120a241c30788fe8977201c3ed880b108e1ca445088fd126e04dc18b8651250649d485d862925ce00743cf84b52025010e394801107460e9402e86cb110a423c403821b114224ec49c804311fa24dc3ed81370ca216f4051874b0976206a37ec3730dd51bce1d283a707521c2c38683228d97490c95188748c5b0e941d381f303ea1bcc20d4629843248d2313c0230852037c46c460fa486201c3ed8e6307ae3fac23b8e6503d64a24733460b8b9217e2302d2550b4b008c29fcf3d00b5147e1d283a711a912f63948f0e89733ebc42a44358a064662219c21f0132175a218c5b30dd9055e1d283a90c9e055a1edc375044200542988099216618b2179c5330a6214b41d283a90c9e194445390cf11350b4610c92f8846b170c98041a58ae23bba099c32111e9008e45c802281ef1cdc7aa40ed86ca424a021c3870c09008e1d183a7075203dc0d28023034203b409990110a22121c0868043046a2582099c0ed034a008c07b805b09f21c9410a851f10121dd440587ad06420b4408681ed12362394179836f026649dc440888312310b461b784f90e4a085428f8809105e1dd440588470f5a14cc00b83a507520b4448d82f305d20b1c8678915119a49dc18c92cd12310bce19088e5063623e4466823321a50b461aa81b729be1684741423589f21c9410a851f10161dc41d283a9046a057c8f28137080108d618c88da83db0d547c841898fd6445205ec3a5075223fc867894281170e941d48fa08087060c27c8725042a147c404877510260e6c5e0832100b60d4c1aa804310e623d448d81331122028409d93c112ca2fa4484404389f21c9410a851f10121dd45e0835506a6016c190869f10161dc40c48043011604dc18b815e8117085428f839b10d6238c47c813b120e49dc18890f911f9010e39284f90306085428f88090eea0c845e0869f00b60d4c0c481b30116201c3fd8ef300d20d5425e882f10161fcc3b8839b074a0ea417590cf17d207b409c9101086210cc0ae8043018202f476483870dfa21a447991c326fa1d249d985430b0e1dfa0f6c39b10e224544ac813b11610626392851f10161dc40c48133111e49dc5f4831124fe21fa0c4c7250a3e203c1d283a9026621f41c385bf20a104ce11387250a3e202c3b883a507523c74381839106220c6c0af91e5026204dc24e890281db069401180f7115a13e439282150a3e20243ba81a107460e9c1d480ed10ea1bd4046889d202222a4288818325e6121a076c215074a03b445194dd1e52226445088ab0b7e4d0a076c4f90e4a085428f8809105e1dd440387fb0fb61ec41d383a910ee22a4808889d06aa06dc81a94df2382097c1f988ab20aa3f7444c4023834a1c9407b83a30752008c44a812d090e137c28288a90d3e03b4451851b100e1f6c81d8321113103b6a6e8899070e22b41d283a7075212bc867851b1136201c328881b0b6e106c101849d0e0643ac44f4023834a1c9407b83a3074a0ea410c8023118a04b424384df0a3e202c3b8925512b6433c484893d2376237a011c0230ee2202c9214023834a03dc1d283a92746008c1888317260a527445a402384321c9422b839b07460e941d480ed090e) (q (ReplayFast.packedGroup 6 0x38dc28583d7128e183c21442f7802e538c09980bd07520e9c04589192022257c274804305ee146c40587ed08c10bde32783a9074e40444af862b12ce1ab41b692df25de0ad4483813d05261fe43f787af100e0bdc42a831100b6083c7a74133802e0ea41d3808b123240444af88c3017a13a40218023002a0e8c3948c2f0a1a201c3ed87fb06c223cc81d89470266026c2d2888e86c30ea41d3901112be53744a388771cc6259c1b8842485234b7c356873126ae0de2062c3a30752392a00bc0bd011603142018291002e466448b84e907350a4620180c5017a022c02180230a66191c5d582911239005e26f8403018a02f41d183a908264e2c1b0810d00861c9c0458023002e0ea47478463116e04bc0bf81f103fa215c043808d110205cc06e44138db61b8c1b0846303e2122a201c0c50826100c1d483a720220d82209c40307520e9c80880230a15100e05e84ef07370e8c6d1436191d2008c286432189fa368a148c62b0b52370a062c0c50752192401193b8818b010c39380bd018a0a44277851b0966202c4238321062248a402d43218116010c39386790ada222a148c0c500861c9c05e84ef0a36202c423805b0086008c1d283a90e623c8c286837724523cf41cb8311095607cc33a849d0c4a06ee38586ea818b010c39380bd004600541d183a707522eac0629011253a142c421851b1016211c0dd85df0cf20c441b1805b1e6a51bc04d41bb87463952062c5330046191c02180bd01160e8c48e862b0b52397205ec0230116244c05e8955037625440218727052222f41d483a72022253c43783a5097a201c3ed836b064223b481d839b1282031444443218046022c48980bd12aa06ec4a880430e4e0a441d483a7202214341b5894f29ba41144a08e6301be1092148c2911e7223b2148c36d0342229426f851b100e1f6c1d483a72022253c437903b07362504307888883a3037c2fe41bb804602f44aa808b12261ab402d83611ee20b8493b40bd8046022c48980430e421aec05e83a9074e40444a784ed0d3e07441d2850b037612f440388090ff620bc43b90a112820d4ca6e805b11da0e1c40d85b70b7e106c91c89508377008c04581bb122502f61d483a72022253c27686bb074616842d489510a16210c05e81bb917a0da445240bd810e00540d081831fb6026c1a9906900b5022e05e80230806022c45e83a507520dec45285690a15022e0458533004602f43238043074618ac27d8e5700b6008c05e850b0a2610d438090ea82af397471f83f31995022e05e83a50752022c867895d0086008c4aa83210fe2258a045c29106a602f420188c70826010c0ab802312aa0e0c394832112c613843f8895d199a201c40d85b70376252c28f850b29ae022a0ddc4e1199a06ec4034321817a100c4638023074a0e9c1d494d5230d0a4605e8403118e104c021815707060a449c284df0e52189c4a5851b100e206c2e1832111ed189e05e8403118e0e9c1d4918700461bcc2534291817a258c0c58403118e104c0218157004625541c1872909c2333440387b110360cf419080110a5a23dc12482910a160dec6944413874e0ea434d86a5230e258a201c41306aa010c3908181042a41fc7ec85a1010e100a209c0bd0342008c313862d0706010c00a83a5074e0ea44aa815712c61ca425e87f11ed2201c4ae85b70ff63e144a5945f0a3e106c045809b082607d420183530bea122a316c50109fa2552313c0bd00460e941d485688c0b307470d448b872e016a209c0150342026c20185a1017a010c0c08729042a431483f88928807008c05e81a10a26532a200c5b30bf102f605e846303e2239c02d43db87460e9c71c41d18086008c1d283a903a10cc600a853106420f6c02d40bd817a0c8402d8015066214c41edc271002a3c842d9948906ee088414ac09b05090a4e216929283a3193c3288900817b0a4c045c04300460e941d383a907b602f4045895112be1fc44ac842928bd022e1ed80bd29ba538c0e886a529ba538c1c18043074a0e9c271851b101e022c40e85b70852104a045c64f0ca222c43a7808a83a30e0c021802307460e941d383a9129e23c4179888d09de146c05082ab180a16fc10d8c15100e20349be8f0710363a641f982950d46032c71481d11c6d0f6ea71802307460ff4212832107b616f4a72894f11e2223427782ab0436427460a937d010e3bc21edc95f080a23ca179c3a50752193c3288400817b538c1c18043004625044a389450fe2138435280bd0a361944407881d0b7e0c84475413380460e941d480c58a3e1c4c9cd404380460e941d383a912a6100c277860500862594a71848b24fa201c404882f018a246c1ed91c105e503160218023074e0ea480881330a160312099c3a9074e40444b0804312ca008c4a984ef24fa201c3ed86050266417c3078949207609a447a460f81be147a1edc04312ca008c4a984ef24fa201c24594e30c0a100c1d283a707520f6c179c9691fda258435282f310350f6e1a980430c0a04cc35d8bab0642016c1ed82df28dd010e1d286050752010c4b083a7230e1c2c011939a808704cc30280230966010c285940700b5010e1d281331e52010c4a446058c0a0a4c0994605918a0854099802312a613bc1d283a912d2144c94780c5100e3ca43fd894910ee25842b4d4d5086904ce011895309de) (ReplayFast.packedGroup 6 0x3e0247ec12d1ad123ee006805e87570eac28c8ea316cd0eae47d85190a2a0eac1f28ea317e123ee1f788fd11f617cc7518c0691fb0fc438c87070bf23a8c1408b8691f73a8c5fb43ab875614a4297889291f3181c3048bf923922f321d5c3ab1d46301c1f78bf08757145428c8f0b07ce0eac60383f5170d185622986150d4e1baa47bc4c7299123d6397907a91e71c9481448f1a3522772477c86d115914fe7c287fb100e4af2232c31b08ca4c3418587010a7d23b60bd8d7c91d70ca49e448e98c6e14d2473c72f0b66221c2fe48e586223d1c40848e38c1214ec36285890c6620ec3c680e7000d23860ad911c91bf086c06446f58426140437a488389ee220a3eec7dd09d9236e01d90e491b31cac7f046fd8e62191437e48cfa27e0fac2cc86ec919b02dc9fe48c9843a3dac0ea48c7816a0062462c37f0326141c98b45698a0a064c2b44417a49a105ca1643b39f160eca461c5510a9e230601f8018917f0e6c455819e917b1aac37448bb9482291c527884514a522e638987050d3122de1c081dc916b15442bf45538aa6500a3e4c54900560a241db87c92345004600894a69167004490e48b1802252f231ac0110c6922be00890ec915b004484c467d802219f2455c01128a922a6008944e8f3700443cd48a78022515a452c011147d228e0089476914300449fc489f8022419a44ec01127951d5e00887568b5b00442d646578022195a44dc0112835226600893fa912f004480a4895802250ca449c011286d22460088e22911f00449e3488d80224d1a445c01127312226008936a910f0044993488580224bfa440c011183121fe0088be490fb00448d9487b802243ca43bc01121e921d6008908890e7004487b48718022435a437c011205d0486008812090db0044798486b80224032434c0111f39219e0088f7c90c30044430485980223d2a378c0110de1215e0088f168ff3004478847f180223c023f7c0111d291fb60088e908fb3004474947bd80223a5a00cc011003114d600885348f6b03bc3d7c60922e11e7e38685fe8eff07fc436469f842a1a7a3b2c2150ec919ee394867a8cab1c8c32a44ed89da21da365c6510d951d3e10c8fd48e8f0c7c4a647438c3a2ffa379c7371db11b8e0a38ad08d6b00447cc46a586264a42351c21b24c51a7e392907e8cf70c5c9674655855641c209ac22f0269125e23884968c934e5ca2945e9842217a21b2c365244118b63948f88896b0f2c25a42c58cc20b12315c2111df1189e0c6934c80430084655460f815a1e2a2f3c82b0e85170e76784ae8b4b064c2828fe48ad3087409481d88a7f07cc1ca45338442418a298c7250a4514b62b785e68a3f35d41998d4689d30d2c0f89375069912f62e782a4896f004411184b700b243cc8069078896f00440708fa701524032245c2111dd2481a232c70b0e060d7472f834e88c752c490c44618e52488a21cc01128e910d62498fe8886302b489044138cfe1a2438e4403839e0fde03c809a87b7009c2a4824d23fd075e7f481d71fed0f5e32c855c8753129428543a78b920e9639986970bfd0e8e1a586b88737004435886b528650e6664b8ca886e3085427b808d24c50db640293fe86d7137426b86ab0a250da60a7866724a50d865a494af13810cc6a5f8a1480b731b41e58e1880230044a06805a85ef0f2c6f542f38e663ea2149c2751fb90a4632a829284930ec46d54133a86212a2079c72d26f10316802928e817b1c34375408b8b7e010e27a8d3a8047197418640178e061baa00ac35d21f9004605e84ef002202f40458043004614cc1d183a70752005432383db0a16404448e862b1c7d005600b82f700220f6c31286bb002202f4045804307460e9c1d486e31c6e384400a8cbf199a202c3f6846501e206ac00f83590f7a1db40898153026500560088043010e0fe43ec880d1999004605e84ef002203141d483a720223a3c23186ab0a2a005c05e808b116e0df47b886250b6607fc3978043002a14c407982710b963ea438e855f0c923de2079c0170b661cbc00a852d050a026c06f8438818b0ea40088023074a15a2008c0bd0086008c29983a30266004429f86470a164c8c4b14011802e0bcca6c81fd013a0e9479494dd026602f40458043004614cc00880150a6214b41d487290a36201c4068e990a7e191c285939b094e1924867824901e60314043809b05222474467888104e22394315881b043603241468d6c818b53741d183a7018a12dc40d90471cae18ac47b828f1a610bde17b86ad06d63dc217bc331002d0bce01182f306c2010c05e80230a660e8c17b86472646252a17bc08b1222005c39786ad06ce10c2179c13307ae0da429f804305e61ca428d880b108e005c05e896325ca016c1888f4705ed0da601183618a1a23a428542f7911a022c48b801507460bdc460809b0b490bde0c8829186d24c5a099c0230961005e05e808b0086008c1d283a70752005c48c901112be13a4a7182f70cf6433c48383850ca20d8428d8807026612dc40d85b711b104ce05e801729c60ea41d3808b12324044011895f09d2146c40487d702660e8c71c83f70a1616841b6829100b50d861d183a5074e0ea4a2f8399128d0bde00b83a9074e022c48c901112be0e9417b895906c2517c730894686c3005c1d480bd074e022c48c901112be13a401183a31c96)))) (q (q (ReplayFast.packedGroup 6 0x39ae289851108ce4042733c65d063e03ca732c5cb071e1ccc32b84809cc71c1c1234e61997a331c1e58c229cbf1ac429a4e39a0b2198c29a41e983d20dc2099c133096138de8c28487092a12ba711c21912e514fe27a853e9b57186424346358c6a22e26b6c543210535a645592fc8dbf1b7c2404d3b99c237cc22f8df89a0733e461583cb19dd33fe33286610a6933d63f6820c99d316642404ce7893e2452672d0ab2481337e22f8e5499ab040c2434cb78d0a1a542404ca9823e21ca64ec7f11781321e3f082e898df07dc10480e496ab499c257478f8f1e2d5260ec21d03a91c6e384871b0bf130667cf8118877f0efc2574c0b9cb248c46414c07a6ee4e0a600c73311d22ffe32b869897fb059c0b7820c80b7016c7074bfb8aba1fc25fcd1eb24252fde0c0876497e33ae477d4bdf97be32da5f6cbc117cb1c2c0794bdf818231ba5e9c1fd03ea226c0ea4bd18e5e222c2fc4305846215dc38c8305123614d25e6c5110a2622ac958436b86d614325e0c64117771cb43744bad832a08325d5c247113e1fbc1064b9d801e22825cbc49f1fd12e4e0fe8b9183ea07625c6c70b0e021a625c5c1cb038608320a8c15104192e1e10e8eaa970b195c3184b7f844e038a5bbc22301c52db678a8b6b82d205dc1064b6791d222e25aac16904192ba644f820c95a31b0c3648d9887db22ac1f64ab793da0c32529c7bd0939293e45384d8947f07dc10480e293db1c0c38985fc93d722ec526496980460c342a6857a902f161440b496785522bb24b2c87d0bf9258e39b929492c33fdca08895f8a9a160245fc00f001a15e445f43ed8b320fb24aec4d10efd256ea0885810a9a32924acc12b05d1255e1a2828492ab22ac26d4953869209c24a8c2a715cd0e6e1c5839b090121be16482d9264906660cc816d832a00620b2c16502da23fc437809b037a1c524a7c41d1d8925369c78f049297051c085494983ea406a4a3c38d028608324a2c7290436013ca694943875a394a4a0c11f0d6924fe11180ab041924f6a2993e692770f84359945b083524e618e935488cb0aec1ae846490df23fc437809a89ff120408d92e288eb13fc23a4937807200d4106493583fa3c24744892f8b9a1062496c5391d39249e92b8b8d249924960de820c924733dc67a845919f91dce39492750ee6432a490c07f0419247e350835528f5236e0ce8351069e3ae496c90108237046c46d45538236154a209c11b0825247608d92c09237046ca62491982362ba23fac11b0fe9245e08d8ab6922b046c5e8491182363af2487c11b23191f8608d87e0921b046c5c2490b82364e22483c11b2845240e08d94009133046c44c48ff82364c6230cc11b0c31184608d861091f3046ca024857823639ea420c11b1fa120fe08d9438906f046c8fa478982363b5a38ec11b231d1c6608d90528207046c081471582363d22387c11b107d1c1e08d8f568de3046c7af468782361bc2318c11b10ad183608d86868a33046c766451782363b9228ac11b1d7d121608d8eb48903046c38e420d8236083223ec3810326141c83a44758e424b12202c2a713850f1608d861924550eae5558a73151e101455742378236236c1e2422b9ea2191a100d1f90619074e0188ff28237046c1d5913117f9046e08d83ab17fa1c3c28a851917ee0804115841f03a624541bd891683a72fdc1008b8704562e5c00f811b18160eac5fe91d908ce2fe40e988410eda415c7658bdf034224320e9cbf704560eac5fe820123b2115c0e98519083e17cc60082370236302c47c863122c619ac8d78bd2846f2fdc28c841f0236302c29c853b180217cc603422b83a60eac2428bfc841714ac2bf42078a92205208dc48102362e1c5fb8201906e074a08dc3ab17fa11dc240820111fe11f400f811a840301a4033890282370eac5fe91b709022fe407881d323b62fb447f811b0056243c5e98c0104a608ac1d087490f1208dc17682d5179907e605093c083a7074c10081f907562ff423a8bd2840307e41d58bfd041611d4100825717750806100871503a61c1c3068699290a07e438c83ab17fa11d410385170a3227b44f589e907622fb238cc1f907562ff423c84750416056c5cb460d840e471a105c3ab17fa07e423a8b76840f07e40e983ab17fa11e47b241f987562ff428b851503f2082c25441f983a6081c28b81f902fa12a2105c1270a190806100890b180108060e9855f16aa07e4103817d16d9074e100820b03a6300416f83ab17fa1c3c383913105b20b844838c0717be1ba460585370d8a0eac5fe85150a22142c0d08467234a2fe2100c20b03a60b7c1d58bfd05b20a0489881f9040207546008907170e2f7c0d583ab17fa14548ec851108ee119c35d8c0b0c1a2fe2105c91105920b6417082df12320a0413a87070e1e1ba41d58bfd0e32082c10381f904021c5428a85191e161444285859f1ee6119c311810b1225246616c81f905be08040ea82e104161c1c1cb80dd177624541d58bfd0e321c3c105851504ee3abc1b68917a236144248ac3ab17fa14540fc820103aa1c1c3878b6a9227230c29a491187562ff423a85170d2e129a487c3ab17fa11dc5bf4481875612045fe490d87562ff428a91f092170eac5fe847711fd242613f82e8920f2e5c00e8b76920b14a47fa490397e247445d649018ada15c451d48ff8d16) (ReplayFast.packedGroup 6 0x2d141aa8b1a91f30ebc47c871f0a36201c3ed89eb158a2d1445d901306aa2b624f5cac520262b8229fcea306ca22348f59003014e13540548121044610c491984a10786038422b815301760b6483482c910e603a40858467088645ec29f8277108514fe1a589eb0a7e3984681942f003e06ac08b806723391e6e54d8aa1153a29fc4228a7089ab3a8c1b2817502d6088c446843113fe41442fd939322061c6c8298087013202540688e8f0a26438413e827505c23f74164834d09aa4e6c081819f099e1e6c55d86048f372994289879b263631fc12d8e52962b293459e8b03261e2cea3cdcb4b15ca2ccc1e88b0689ab4e4c1a68a650a26440c25383af0926188c3cd871f0a36201c40487db0fae0fe41ea84d5162a2a7c7c7ce571f1e248a58aca650a2614fc82b8b4b15ca0f448098b14a0af368c9df825b27ed4156081886aa0a741441b2817520a6144c4468365044610c416c82851d72210a829c37b184d41464ff8365111a0a04253817502d6088c2188e95245e400c8f585d71d220b24439810b0292124c3318892a08b0dec44849ff86560d924f5c05b0a7d1d965a2876513d522360bd836586ca43841974365a1c20d921d3d2990a210d9634b83651f6e40fc4ff868f0e663ea42fc93e90e360d947db83a7083a3a8c16c82c90f3621f4220904501b2034404a9211111a18148258b451caa1b1472b504b8f7a124c01f5045850a489c421503b82061fd24ffd03b0b5e195c1d385ed0b420d947db841d0e660b64834827705be0a041648e9523d612041a5869b207e4ce460f849f13fe412c5a249ffa6721474404882f10161dc45a293390e4a3efc47889ff208a0144a6f8b1a983f4ce42898c1f1552412e55d8fbe983f4ce428e880b0ee2307c50c8b0f23762cf260fd3391f7e23c48228c1f06aa448a822ca4d2376291a81fc4f509ee296a7dbc89d26650d9634b8364962f04dc09c8b1686cb0d941d390b701ae10743998fb70bf222bc16485c5264223a4751879b10fa11044214fb7874e17b47518fb720761ccc85b910d00c21ef401983d711260ac448342dd8e4a0b727dbcfb7207709dc7ee4fb7874e0d942f6841d1d4616bc32b8733095246b4886855d11260b7c7db8711115614446d54fb7856232da16ec2dd0a410d961d390b701ae036c399837b1f6e17e49c98fa9050a17141b282709f6f0e9c06b837b1f6e127c16f8c269f6f0e9c94b8041083a09dc7ee89fe984f49bc61343a7a0761a5c1d349ff862227fa1d3c439074e1ccc7db8ea321c2010418889ff093e144c81f49ff968a27fc39292ad247e4f8281fce4309ea13bc5a6503b8d2e401a818d0b711560faa7ffcf41243e3ffa817c28922f93d4615f88669813036c069820c8e0f08c42bb873318121e7c9db80110e0e1a6430b92fa9c7338e424043678e6622ba166c72f06ce1ab45ae86ed059a19147a8819d0a1940a61aa869ea047172c9f450218c62142a80dc7571221406604083e6a02b397c163501188ce11e44a5500d9ede210a803c5fb1ff30a040704ff59bc21b146fc4eab83263aaa7f5c4c30a153f9e3ab868b16b93f963568b5c9fc31c3437645ad8b5a2fb27edc12300313aae0ff877f03223aaa7ecc11f0031155e2ab86b89fab040c2294fd3928e020443d4fd1871606627e0d025025d16b62d6865901e52d9e2e285c716cd3ef611882431f7715dc38343c1a2ae493487783c09ec33d845064a1380c2284c00c4fb9956a13e4517419980c206645b54a3789c613dc51b4347868e04141634faf871a1fbc00c820d020a0c3a7d1c8a728a13e8692884a896a32aa41898b0e968b2cf45a28b0f16a2211457649ff93fe28327cfc7f320113e7615d92d29f3313dc2778a329f23184432346638cc615727c5c4db09ba119c7a6488d911a0064081887c9f13195c1cd4f81857a252a7bec4a3265d3de6554876514593b9e773830c9edf0da42574f6d8fde1fb41974f698a56191a7b2c07f16d642da470c01d11c13d8618c8b3a9ebf04ac4474d25804e00946924f5d87d23bea7adc38d0a6a33fc38c92fa9eaf2ddc85b4f55863e3d3e39988af220617e434c85c511d13d2e00682409e93199c0a7830d05923b3a79cc3f31c213cc645e85129e4f04ac1d64f1783f6128424e84d108a53c566ca8c4904aa342a788c2cf05b20c2a787d23305c60b647c1881124d93c2e2a6866896c7088c4424b5d8e5e1ba2596d2711edd14fe5988b3d163614fc59b41d18e5e0742578cb2d15e22d8c95c8b5c9e130c6418b898a9e031c6444a4ef999fe0c2a779ccff20013bc62c786b89dd31d8c772d0c109393b5e67f830e9da33f4c1d881e3206136ae3088daa9d9b167c29a4ecb83ee08140be444188821442764cf7f21dd3b1e0548ebf814e221275ec2270712485a591c0790835060e45d90212722060c5914e5f8716120428bc5171cbd33d60928018975b1c2c75e4a138fda2eb2049c0cf01aa21dc0498cf493ff27fc50989f7108a283a75ec59f19fd3ad689584869d57246c35c4ea18e5e17e274eced31fd13a5e30c8f4c81d71cbc0754e9583ee082406e479f8e021e7a749c11b078d3a4649b824090af3a3c47f819e8dbf1c1c42b46d98db21b7a747c0d901a208324a0c1f512823ab2743ccff09013a0e18f88e90d3139fe1c7829f1d5e00d47314e7b806a091a5cec00d1739)) (q (ReplayFast.packedGroup 6 0x16bca4b818516ee3ca481894d10a3106168cb94971ead05f60cb8f4702fa066404c809517c20614472834f272609d475191ab069a303440882d3111d303628889eb94ce37ca472c1971e9e0d3e1408199832e27ac0c2819923d64e4c0be834f050a3d3c070841d1d723a8c91982d31f06239493649eb8332038420e923323d605f40cb8f4704fe09dc75191ab06a20d2c8d88fb705aa0b4c5c68f831022144444e471d94ce31946c2825b1c0906660be838b032e3d1c606871d0bf6034c7a7819910211c767e6910d0716065c7a3827713d61c7440880d3033301640cc4c0d82fa065c60681e51d4606141428eb924d9309e3998698981b3f34886838b04ee1c7406985ed13d6066402c8ecc93d709dc38e80d304fe16bc1c58657181a00cc0cc471d8f3e48149ad418586c605f638e817d012a02640438185032e3d1c61385fb0e3627ac4088b150fda223c747810d02fe40fc9c08d0994b20c545234b1590222aec5548a2d24b2043444749eb82fa309c2fd80d922061c6c0f2871d013206140cb8f4704fa09d47518fdd16421d44748824103f6003c42b89eb1576016c54d49eb83f632a44f58235093a131421d8a651be527ae4f58b151dc932a66f28d7b04b6317a613c28102f91c765f0817c8d3f21fc3b1417d830a065c7a3871d02fa12d6600881082fb1c74919819702fa1a7c0c2871d1f6e3a8c0cb8f470bb202ec2578489184e2aec5168de1195e35f46fa8273011e3f7463084b51a9e37ac61991411a3530ce012854523fd309e25884af1d4648cc881871b032e3d1c3cd8751093a4ddc23590c1225611b443982e904e63f741508243001a14a41f58f0e8e3b1a7c2fd871b03ca06140cb8f4701a61c74408904502d22dac43f851120323a8c4214b459d4649b238ec1850d3e1c742fd80d301b6440c38d81e5032e3a8c521816916d621fc80c926c948742dc8128061095e1c549288891a182067a38ed39322061c6c1bd8891050a42dc8fc80611f2600cc01793370e3a494c9b2469f830a065c7a385af04fe09dc7ee869f245e47ac0708e95246617d47518fb714862c84408817d8446400c654817c96431e6c562cabb1bc1290e3a88e910486088c45dc4af1c721c2c774479b98664f6234fc2771fba09fc2d785a1030a065c7a3910d184e3a8c3cd88112662088c02c94ab117617b42fa8a4315762aa4516869f1519290e40881691d4644340f08a43046a40fc25086630a26224c6d18907049615da521c173221a063c1e1920f094214ac2898a650c8e0e6498d8a431a2507860f08d0b04a6365245dc79f16ee12dca4b94a11b3e384c55d903f049634e23cdcea3221a06140cb8f471d8e10742f685f501a63b3402c879b02d23a8c8868e8b1a122c5411a84a10cc6144c532889317ae241a11acac5168a22ec1aa8725042a2b6411a8b20962b27ac2508b15166534260b9910d031e0f0c6848bb51b0e128424984d50ae63e449c58b4a9d9b018425784b10066198c449865f087a4942763c1971bdd3a2e68c8d7b049e379268ecdff1a3a3602613d10d087222442f68061006600bc25784b10cc64d94449865f24a530061118ec720051e6e0b48ea3180212843cd4c01980246c460fc2b110fd3006289889d9d1632ba0c2c1971e9e0a0476685ed0b5e168439981971e8e22740c28e952466195c5ff84810c860b9c34d8f8314ca307a5a8cb511431061676685ed083a16bc0cb827718023f74886818507ad22762d7873306f6195c5ff8c01113a190c9998c271e8a47f4018855c9d9b1ccc0cb8b670bfd387e0538f649b5f16cc0e84d4185820d2a694c2c30699335696d886698df09dc7d44c0d8e6630342f683d71cbd3036902927100212ef65e6888d0efd2de637788bd0a192d4e388820c965b22fc7474b119156188a578d337001a4c42446c4cb0a211f6605380a900321f6422384a68d1b2cb48a7453f914e00642888cd48863219c76642cd94322ef45034197832e1cbc79085b3129e14fc04c888d030e10c434682cd13ff3dfc7c942cd8d1a16cc166855f0e5e0c4417088bd0dde143426f84a113fe22ec10a851d1016201c42387fb15e21ca48f3922316112bc65938b53168527fe5888af08d1b1d5c3468f708a7f14fc0cb85b31d2a47ac9198431200624fc053888d050a061c16f869717f250ac1668270911b0df40cb476581ae074229fc19702f610c226aca9b15c208cc58144318b663c84197836586fa1904075875716b9065e2ec80bb06ca088c4ff84d5285622342188d290132025477e87ed0a7e17bc2fb80d104ea0b242c0854f0a9a230c6a087650efe06540cb87628ecb05d4487810b0aee430c6068b79177e0f6c5d7453f89aa27fc1b28d29111a088c218942b1dfa026416c90690bb202ec7d3907d18de12dc7ff80ab1d223504140827505924dbc1a594a10a7e1d9455d4d4189be299ca438a649a5322344ff82d909aa50ac1b2822301c2400c2eb85f3014e2274a4b82851d4609c4735884296231ca4666880b108e488c33c864f16212c3603f827091f32bac1198b0c8ecb322469c824d1b5d14fe6c98e1f18e234a41ed8d5689ab0d9429f8099010e223426a8223086227fc18884a1200e4384751828104fa09d406893930e363f7448782c902fe0d343b2903f11f227ac6058b4511760d543628215164e350459049eb949a) (q (ReplayFast.packedGroup 6 0x1c6495088930aa20c32100c29301d616bc67f85b3071a0afc15d889310ce08042fa83e524660c342ad88ba87cb03ac8fc8862840303ac14985af19fe4a8410080e086cb2b64576835514810b066388d9304b63892149c0eb05f60bf42d78cff1dcd07462579377219d066e67f830c832f041443541839a9e37ac8178d1a82fb0a246a740eb82fa16cc0cd80eb13fe05f42d981971e8e060c0cd80eb03a22044149809501ae03443f682c1111d0a4e0be85b3032e3d1c0c1819b01d60744a15837d01be204425a82851d460164069895f0b021e2476e878f04e1066e0be85b306c9061e3ab818586fa2f020c1c17d032e060c0c3809503360a4c0c287ed111e36bc06882c18b02047c46141858526060c0cd8187012a06140688235846a16020cdc17d0b66061c0c1857903350a4e0be81870b661d920cdc27d1939061e0c381971802060c0c3819b285648cc25782931f8622a423442938336061c0c1942b256a3a540be85b30e5e253c0cb829309021aac1f2926c852712bca1588a88337061c0c192b51d2a406c0be4187830605f42d98fc51d463e4c0c285ef01b6034c0c3942b12be1e24158819b16d62c341be8284833742dc521827107020a120c3c7570d16446a0c2cdaf02f9060e0c3817d830a0a4c0cd817d0b8e060c2c0419b82fa3cfc0c18185012a026404381971e8e0b040cd8811087e2aa451684f527a2136c06b8f05111e2c5440487ed021a0e2c3ba8e8f02fe06ca26dc43f032e3d1c0c28099030628b44088095010e17f438484b7001e2d8c06788b31fa22a4c55d8f78887f065c7a381831022088c0c2809502fa1f6406b80d116a6223c3f684850747230c2c0419b82fa3cfc0c18185012a065c0cd80d701a216042a782350fda00fc5b142358a9a153c25884af0f7a127421f88c2833706140be82c1030602640cb936f1d4650ac2c0854f03363ca425b8efd267a52844f5419b82fa060c2c0854f030a3a8c4f680950132065c25787bd093a494c86089ea833304141064183830a02640be87330af2060c1c78fdd0b963e4c0cc827b0bfa507c3008b2d1cc9060e0c2817d1d4615e439980950132021c0cb8f470582253c0cd87ab09b617bc06c80d1046a1a041d18e5f1576060c25287c10a2629945f141838af21ccc3408e5f1576060c5f047c18902034406c80950132397c4558b7283071c4447287111f2a1ccc72f88ab16e2299c0c14235830a136c06880d902fa17bc3d5819b0e660b044a78ea30af2025404c81971e8e2d4c472868112221f0413e8e5f11562ef45b88605046a2dce3f6888f090a215a11ac2351f292dc624f87bd207612725a9c57704a2092c5b848e58af21ccca398f41046e196c45f877e89b71eac39982c1129e0614751809501324dbc2fe907d26420e9c26d8a671c851f6675183e88f571ccc16081851d4602640cb8f4701ae4dbc2fe83a310ce1eac13a8d291a711eae0c2817d01ae3a8c0cd8f3f07d3367c1258d2e874709f40c2419b8e6605f479f81851d4615e404c81971e8e0fa413e83a30bde1a0472f8ac50d3e2444455819a8d3f15dc5da824d16e5066e2888a67033510ee6bd8c5f049a34621d1c18502fa09d413e873305823cfc7518579032e3d1c2fe85c507450fa639982c102fa3cfc0c28ea30af2065c7a380d70bfa171413e8275074723a46f083a315da38043628e028747353c6cf82891a350b06140818582fa0b044ff817d1e7e061407082c1285617cc2fb92b524663a540cb85810a9e153441b933b087612c425788bb07d212741d182848877088c75f900287d3061474a817d01c217dc16085810a9e50ac95a923306c622ea160cea302fa0614070841d0af24ad474a89110f8217dc2f986811f6e2ef4421419b98ca36141268d1e833309b47ee418582fa065c7a38fc51f26066c0c282851d460b04a1585810a9e3ca475c81991022088c02c904502d20d3c4218edd01a62d4c1d34199832e06140cd82851d4606621d1c46d068a11ac17442c182fa06147518fc51f26066c2bc82c10bde0a1439986811cbe0e8c138859b17c10e8e0cd8185050a1ccc4a78eb91d46003485b8f45094a49bc42142c18e660a1451f92050bfa219c9388e1f266d06160cd817d1f8a3e4c0cb8f470b4216bc2f585f30be23a8c9508a3f240a10ec0c2881126621eaca4585811fde10e45bb84b70a9a20dc34d827707460b0455484f527a23efc6a08aba85830b0447243a387d212743ec810907450b0634f82c104692396693824b1b1d1a7e1a5869e830b05f40cd85af0bd617cc2f8843b147e4a847518fc51f26065c7a381850cae22547c4868b25d6186438c921f093a10e4174817311c934e655d8e1291cb3e5434fc2351c2510ee0be85f311c9066e0cd817d04fe3a8c0cb8f47087620441b18223295650ac1a785f701a61a7a606d37f10151a7e0b48ea30b020ac434f8836869f0d3c77d443b82fa15e4399827f1d460dec340843b10863bec2f78bbc887705f413f8733129e15e475187c1087617bc5f0443b929e17f42e2834e833705f413f8ea3032e239420e80d3181a50ac0cd43e98a26144421d84a1270d066e93683e907ca42dc0cd878f85621e3a606c17d0af223942f7841d04fe3a8c0cb926d0f822f86158891091cb065c400cea31bdd0d3ea4b8f5707d106666f7880124d906162bc85f3147e) (ReplayFast.packedGroup 6 0x1bac26085031f4130b63968bfe94d330b485b806300c247e40178a691eaa35f46ce90d11f262042534c061005e00cc8fc8c2d00c6367c06d80d3216e27ac13f827721a2361485f859117ba44a454991ab0d5620445da84af14d21c0c71c4c2d985a3d546ce90b705b20b248fc8f79295930b66cf90b713d63c742c8919717ba102461691290cae1cb435582b1090130b60318f1d13d60b2468c8c2d22513c76a2280631b3e034c4f58d85217d253e197894f1e393e9e203914d241d3e4e54983070b3a0c32743c38d1d0d3e468578bf09ef352447564f559eaa369a5eccbd9215d3d962d88cff1ead2dc65b88a569ec316d4894903f0a522f347214f5781be245a41cc72710713d561f98ca69e8f141c0ee4f45868645241634f3b9e5a2a3255bc26d156d3ca616782e329013c3e1be8bec9e0319744384e039142380c6934ee986fa180c50a923f161537162558ed31b8a433a690caa51a422d5a48fcab5151e247c5174ee58a5215fa76ec2d50e0d3b36139868c9d9352a454f4ec781be157464e486f85b20a14437819116193946728914e9d7f107c20d8eada32651ac8a74e51a8d6473a70fc8b90ba623a2702d1610afd2c1e54f8b0706262842701c6371171380633f86891bcb246c2da4daf9afa34341298da49b0b037c9ae4d2983ee075257dc63711612be689490be94d312c49299365148524064808a690ae628e2132c9a904c9275689582e893a70aac53649ab93a60aa415689aa93a727541538afa9353274c15482ad1351274e57c82a713a509961328aca9a4f21b41514d1980c212bc333924498cb52dc7ef80df0b6930be81287ef23f24fc44504bbd9ec22a6a5bbd0a910e92dce2b8856d154d2dc651682a914812d4e72d845f1ca52cb63b188ba962b443c018910d01560a8255bc23b0a692a4e67f889693ff1fbc18349eb81d6018a4afc8970ccb198433288932205253e1b7832e927f07cc0ea439b8e660e6a470c45d11c100a61ce80289133087444c469f96a61a7a358c6b11a5124ee2e6893a92730e3c49f48e5828624e230fc729185d0d1e30f8346917708c47dd48b38ab21202457c72721bd01b6116806c90ef03ac92f477786aa1dda42bc46b225d1f6644988670ab91f0619987b48f570c644e440b9817208323c7c1f3209d1d965838315169515ae39b8f3a896b529454f443d937a0a9c570441d91f6026a17ecaa314e22a3495c8a9c832f0184812819f0e29041623c8fc081d703ac0cb865d020a0bf404a831f0e0d0bf60cb80eb05fa04149198a5485fb03ac0cb865d020a336c17e419781d6065c082841d0b5e33fc969441d81d6065c082856b0969065e0cb8281032e03ac3b2878f083a04143d5843c89b717bc2fb877e887b0e3404a87ef1d1e026425784b109b63b3c0ca942d10d6433c11f843d04ea3adc29a47ab81d61e3c2e590a9286a074443a478f81d6065c04a87ef020a08042fd4765832e09e47ee8099020a03ac2b585fb06c6136e06c838d095e053c767924d03a2136a383c7ef061515ae0cb8095020a03ac3f7820089b74aa442b43e589b62aa217ed24500c1065e0cb82fd01d60f942d79233020a0c7477c419787ca03ac0cb8105096b440c96943e585fa038420e923323d60414075838d07ca16cc2d7922f0bea09fc13b8cff06960c3c240942d071a12bc95489070d710f9617e80e11d4610740759233020a065c881830f285a0c2c16c84b485fb0bf41f285af01d604140bd8ef287cb0bf40758197020a440c0bd900085fb065c08280eb216e01848fc87ef248a43bc88186611125065e08280eb032e48cc100cec90b01065e075819713fe074c4ad4197820a03ac0cb81d30b85065e0cb80eb0bde42a40304197a542041407589ff03a643bc2c0410581d60e3410081970cba0bf41f28099012a034406c87ef041a04144358f550e6617bc45f848087cb0bf40cb820101d619741c68f550e6622bc2f784810e3214d42cd830d859e0a1217ec1970e6608040758f510bf907968b985aa832f0804075819703ca0c3488182bb04460bf406b82d31d590bf611182fd200602a405382c911090bf60a1838d05fa0e8e7888284861b065c0758f7f12b50bf60698c0910fe01fc43b856a8527116c72841e5832e12dc15e80ea832f065c79480eb0402079420e89ed05260bf49268fc904d600f443842fd8a9e0c34933814b078d0a4e17d82fd1dcd065e14980eb057a21cc04a87ef04020b240cb83a307c9136e27a8a8d272228b20cbc0950fde0e3406b8197156d0f9616480eb052602543f7809904020e342fd91031d1e0c34082942d05760f92149c0eb05920a4c7bf8b5485270b2410080eb22060a4c919830d285a3a8c16784b5850a3ae48064293a3f20a4a1f2d2a9033d0a4e07582010592440c85b889684030f9414980eb071a16bc2348733040209ec7ee80950fde33fc1868bff0e0e185c06c80d11126243411f886a88d31ccc2f58f0087cb03ac1f2820101d602543f785af19fe16cc1c682bd057e0aec435889310ce08fc23485f10a9e22ea234c3bf0ab910fe2f585f10aa23d6a0cbc0d5019e00c40cb820c840303ac10083e58446050c2d78cff0b660e34968831d057a0aec44988671fee12dc11f85f509021ae4424887b16c5080607585af19fe0a4c1f2820105aa309a1f2c5af19fe0e342f585f10be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16748c9914f11523b82191c0b5269d08d66f780eb08420c8c03c840b04690c8e07584b1084250ac25785ef1bda119c2c088a90a9e0c8a0c1cf550305406e364899a932713d416e42f79bea0bdc630494d931225344c94a2994760c5c514501380fa0832803c7190c220ba2800c4790a25136628984d893ab11ac4ea4ded9bda37da5a0cb41151925ae10d821512d53ffe0358bbc9fdf003498a4fe381d610f46be4fdd812e225a6f6cdf307de37b27e6c8ff01353f066fb8df307ea32ba7ddc7f1223510f621e8a9a9f5b2a7c508831916951eae3d589729f4f172c5bb4fa19f42092c12b8c369f43312c1288d0c9f2f29c405092649f27048c3434f8f807a225a7b0c5cb11593d566be8c61049a346a7a4cf7f12c123069ee9472810b021444488c09e8b1b148d24f3791e2286278ec59b0d713ba6112873707293b3607584209d8f106c2104d81883202d47f94cb199623602701c8370a6936d69148d209b6736cc4f44b1386260c645894db395020c5c5594a1b8aa25262500ca01062a286a184ccff061135d697d8f3e854b07f415243438686067a6a3c9371fe534662df8fe299e311dc2894c9b95764ca42b78b1794b22c9c1aa8b5a95f34d240b6834a948706bc64d493f967615bc59c4415882a0f1a1a7c34f1c8517362e68cc5035e32622e6c1b1035633da20ac7630aa505862da8739123503560fd893e802f005c030cea30561005e00b806100c6035407591f9010e1c540bf8161021a06f417182df0722105413a8fad17722dc410884f7203d105600b806100c6058416980d505c60b9c1408715037a3f0422b80d704ea07220b0cea302c1065e20a94530b9a2f9a0b0c197002e018c06a80610e2a00bc07591f902c21a5c345802304fa4c0c1748347122105866788063002e02640cb8061005e00cc06b80eb23f20104140827d04ea1cd47d6933917722dc470984f70a3a33cc723880b02221dc4764849f0c8639243628161004637bc7878b5082c30c44342831f02c23b1c58b494f96e2044476446679f2a35f20cbc19700c6005c06a8af900c6065c00b809901aa12bc3338a43002e0d7c13a82c909d1199e3818667129d065e751819700c6005c06b91f9095e499c4088dee832f018c00b8099032d33c600b806301ae367a0cbc4af002e0184019806301aa47e485b832f25523b3c15d819699d3066417441c99b1e36d46ba8d4711c636ca0e0c1c9038208325d6c713175930bea4e809a97d72fbc2554bb993ce4ea450a419982020662491c31316310a4e7c7892308be0a4a157c79d055d2dce5b98bb896ff326467d83f319e12d4e58a921895f30e24a37922d293a0d7c3818a4294d322bc9214a3f8b2a0faa437cf551b391a3639686988c1f53044f7459796a633e22cac59519d10fc698d84c127150f86260844e869f33041f88e34834746b489985d10c1d036e41f8e62814b0e3432e891a802f3a8c03180db031e02944f583e11dca4c0c1a7855f0b2e005ca0790b7204a47e443981a32436018401780230082107c20d868d06fa0dec3018b71267213dc60685208d1b0a148a88f791e8a30221a7d453069d0f8605289eb0b2e018c00b940f01b647e421c841f07c222e431b888087c327ac06d818f0b2e47e40318017281e018401790b7204a21cc0d180a50872107c1eb841b07c2302476687170e120a141728698887337bc7228e4727ca04162ef8aa4814b27ac2cb8063002e503c06d90b7204a47e443981a300c200bc011818f0082361413f8277014a3b942da857f0cae1a44345852b020a2f7420d841f0871041681286ab23563e5c37582c7020a0ba221cca3f0872245c5348b70814b3614a07802310e60b342d08af901490b36320872d0b622ffa052cdef27ca02920d1c8a12606380a00bc061005e4094031887323f2165c06d818f216e27ac02085830346005c868886f102237d46f7926d1022160c20f84af0812198c16682851d7e3d1434642cd86fa0b342ef8ee890df063c7c98beb083621ba00bc9eb00c24094031887323f2165c06d827f21a2118c4088def00c636140c790b715f2107c20d8bdd0d5612bc25893a12182140c00b925088c73d2425741a3a3f2165c85b80631dbe30bc2319219102209dc93640a5a8a610e45528a9d16e24ce4940872b09ee29c44f38a7f1012204c05281370fae4f0467281a307f521be20f8efa8b2f036c0c79025216e018c4f58b7f05c20b6416491f910e652b47bc8efb10863464a5682c905b23afc20f87130e1a037c2cb888110de11043114d19a12a107a530c4f714c12dfe06d818f204a018c4f58b7f065247e44398d851a321a5c2d883d705622e1268cc18f15f2481479b8f60859b180c1a9836306f62dc499c84f70a42202441782cd247e3ba456982a914fd2dfe06d818f204a018c4f588731b0a34647908af916fd34668fc85c38592170c1974b738ae62dcc5ab4bb996e62a92534c4f71c85036e85b806313d6367c06d8a691a323d546ce806117723b9498183eb05621c5426989109773018c6cf80db14d234647aa8d9d00c227ac5dc8715083e0f868fc90b71f4e409420483d71e3a16741f0828506c60dec0cf4f1d80c647e423190b707d6195c47485352062133c0ce8623229e0c3268cc0631b3e29a406990b713d651146c2827f00c242fc2c88bdd2252195c320872d0d56) (ReplayFast.packedGroup 6 0x8ac095948b0bee0b9c0628f710dde22f438594411f864e6a062c0a50ad608ac095811f1ec23d242c0834501d60d9455d8d8d096a28b44c78aa9151a085406243659c0e0d946be4345814a04ac169854f0a9a522ca358f63273508ae052896104550c860758b4f131d08ae21d80a50bde17dc075822b06420df40528ecb087617dc1b189491ed6111a190c36306fa3b2c4a4948b2856128478584810d7216042a782e511ee3b1a115c0a5087615ac11589491d863b2c2fb855f01d616042a6854f106e0d1480482e90c4a3da436986ab25ea083c19084b50a9628b42798aa71eee194453f454b84ae092c2a58c3886433e845168321153d0d160528ecb087617dc2f98581106e1a6c2a6822b12923b0c7b5942b0ad617bc250834505d21894322846b161a09bc7038a2d157651ec5544345868a27543f08013033209c414282d523aa121a1a2c7890d6e46d416a931c845710ec05289491d963dac2fb822b06fa0d8c1a284478b0215342a788370ec609f413984a7273613342238084868b08ac1b1837d087602944a48ecb1ed6522ca1585ef0bee128478584810d7216042a782e511ee09f413980851112110c794422b887602947658f6b291617dc1a285810a9a153c41b900905d208ac7b486d30d5610ec05289491d8617cca1585f701d64e6c30a801304e20a52804d39b22561adc95b4345814a25247618f6b0ad603ac1a282e919ae19142358d7d1bc2255c1378b0d8fda042c461495786ca2aea1a2c0a51d9610ec2f785f7200e1284785848112923b0c2f9942b12ae0a141a28b0c92af10eca1580a51d9612842f785f7200e3c2c2408957129203ac8b484210fc2106c35b8eec92af17cc2f785f701d6445c006800f0136255c3f04f1d8fe21ba208dc11b041a08dc058801891171cbc44585fc887702942b5843b1bde38240758fa1131e53845164e0986f6382221dc0a50ad6021c140827d04ea239c78e936f1dc62b147aa843b1feb381c1f2cabb07c9381e70381f983f2095c1258c349eab049c6a74ac5a6b60d341698f6a887702942b580eb1afa2b141b2c43b26da0a9c1b24f1d9fee19842a6889313d93a4e67f8ff69ca340245504e0d84de0d2c0fe88c29c13049c4644e07962e0c546849165161d353e04b89218fda3d4a03dc07b12412d061898a4691c319c429c88e09233302c73083f51ecd1eae2288bf48bff1eac4c7417d892a2462052c17d0e6602946a785af17fe1ccc0758b6711d2190c5a085fe9a9f02940be8ceb8e6603ac673d2c30bf12d061eb8b41084132b6205820c96ab115c7a68bf48c6b17142e3863496830ee42544b239c1238343638e0695fb281c1898afc961b45dc3f04909868a3c720c5d46b0a150576675815b18e102960be815d0046080c1c6857903e607ec9338e930e66197442f80eb057e225443380a50b2a3b1c2fe415d856205f448485ef02ba2c8c340839b195a0dec2bc863116a23e84075898f0e4a2d04874415d964605f407589090bde15e42f986810c6232b45a88f9503160e6c488868b0e660a142cd8895200e04346a7914f161a09c403d8ce7025a2c1c4378b5509e21c9428d880b0ee2263c10d89e7009a057463f8131038e0832673c22919cd353e84a8ec328423d841018907024a12a2673cb0d04e2003403d8ce6995b062c0be80eb0af224242f785f3122222ac34086310d162c8c3998cad06f635f417182731dc649b42ca88950c322fd498e84b4995b062c0be8579121217bc2f989110d0218c41cd8b230e660a142cd8895200e32b40918f61229e49b2656c0eb1afa317c7aa8aba98bf32b462f843b0fd303044c7418b84fa2c8c0be87e9121217cc34085790bde2444455863107361a2c0c54d0b9b32365c3618d9283f3342c1288c48831709d47718b5101d6353c5aa92bd1026263c5468a7113ce29fc551821b031607e26a7cda71b5225363628d8c8fd309f40be873312121a0407585790bde24444558ded164618c434582751dc61fa41748d4f129937b62ca8eec9a9f025c091812d084200642548323829a0c8a4a6c5f30a2237b23f4c08702fa03ac2f785790be61a04318839b0d161ccc3f0912b05a62fd46be843d096a121c26f91d51bee06647fa8f55013a266c4f9804d0fd12426591817d0af203ac4a6828111ce16bc32b846911d214644558d4f205e24240968e50a05f2d44583850b205539461148511069e46c45ee800d01620204673cce72615353e65880eb1eaa263a4a6cb2302fa1ccc07585fd1d8a50642db88671a9e239c6f78efb16a20f54728837b1f422a74392909d129a25f2812c493265d3946142914f058639426a7c17d01d62c8c473827d1a9d407e1498b069a9f1a2c6f78f9516a2367c63d8b55131e30f602689e696ab095c1258c3d186a1b1461f4b23a81a05f6035817d16aa20420c1c073164505f60c18d7d050232bc7bc8d4f095e499c0c1879b01d637bc21090951afa262c4cc896d131209dc0be92849a9f060c075855f0be6407c6588d7d095e499c13b8ee31a9e3d544c5899912da26241448852a03f0a040c14f7981823182454c97d133640a44c6423581063de20c1c0eb00d6060c3cd85fb1afa108484a843d131e279c0268c60830708d413988a90bb216042a78d7d195e31840608182915309f411ac0eb046a0a146f785f70bde12bc210909524da)) (q (ReplayFast.packedGroup 6 0x34f25cdc2650c1e236c02690bb13a52c867e484271db6423a562c46f225d29164bb82a912dd12465ef8d8e85434854150446181a242fa09ec651027a12445cd846085432f341b782a0945728f451584f5238106b60d681b119d922c635a829c90730884452478b855a291231cc24f04b630fa1d5c2150a450e661608c210732096c56242a1979a0a841408ebc85432f3419382e1179a0ca416f82a122ba45842148bcd06360a0413b82c90b6a44a49ae84e90b1e12bc25886391c8246f43c588b10756090c7fa4639896244a42da84290c721c0c41c84871d8e390a41cc4b1095e16d42c7912922ba458421485a1074e119c0fd81fd093a22c44938ff5107118e62c78389072e246c0f883a71c6d0a865e683890b621cc41cb81f305421a3c25784b10e2e18e486a42a1979a1cc41cb81f503e616c42148389281a0c6c25784b10e2e0b7c140827705920a847fb925316413fde2d884931632121a150c5b1095e1c5c3a882a1093a494c00690c117ba0d3a7facd2f1b3e093c72249d393a62a1a522ca45054e28e27f1c7290ce93eee4418a789f3f28ec04689989b4336846d484591b45098619982609f27513404d4423a12a4c4c2114f8998ca09ec2eb4f7d9f92464c73c445b9b46116c6d049d593aa148a596cb2d16792f3613b8bcc9ef308c42bb852b24f6241a7bbc1bf28852f361408bcc9ecb45748b0944926ba106a7aac2310aee3e4a6aacb710c064c225e6cf651eaa0b7c13f8c6517f2168490d8d54965b2cb45264955a2c244a45e689549ecb3d947aa4d55a67235527b2c0e1246647ac74a8179266924de7e48876817324dc17f80b89eab3b2c7a4ca9b137a0ab459c4f29a6522aeca4982ad26c53c2e40589c31f3e26b2777c2551a193b6e7e4942d10c24fac14e4ecb8852367a763d0c114cd39060fe81f503a938d614f8861053a1c4c38686b501fa4dc2706c6b51d5d38268d5826f07d5381e59e8b1b06aa29326aacb391a322b826a7d24d04824fa401a841a9a730d2c0fd8e0c9a1316fc40e4b6f8e521c943958b6e918f02c44634d05825222da05ec7050179333e0cc87e083771c0c0dd48db91b625f2656d0ef065d2fee1dc866297c32f9c6564b4f8a26462c58ec175183906fe0e381bf0419187636a861d299d2c6648b9307163920e64c88ab1145e2acc41c8a7295ff153448b4a4b94962c641aa8afe96870e347b24b2da0522c6a590c6eb0e1a2fea586c5cd1c2d2b1668281ab199d2b06596824495233cdc55d8a4980a2012c4de4a33a3564adc1a6834b0c3a49a2507c56f1ddd27562b788ae92af041c52448db93360d544c648c9811a031a31cc6390da2154c42c48999aba373471a88dd1c811c5e38587130e2e38e2444c59128a1221e18e80168c2b2f74286834e8c1708e40a188991ea516b611885770396070c49b818686cb2d0c18c8a0e830f072c0e1891c823f320c1fa8c22818b353c46440a5814a09fc0c340a58c2a0294115811f0ad60d9406287330b5a2aec0c385af17fe1294678860b1c2e1eae27d878989ee28f230ac0eb014a08ac08f856b06ca031439983630b5a061c2d78bff094a33c47cc8da318fe263c14080c1198911165b381148737321471983cb1cb5061e0628f4f023f0314399811f0bd616bc7c480a50be616cc1158365094a144c2b5860b20562aa208fc187018a1a2c05284a50af208ac7dd811f0bde144c428411f818a1a2c2bc8fbb014a08ac1b281870d0212941cd860b0c2a0b8c08f88ad0889185634584a509463b2c48888ab1db6111a222c2850a261112305c0eb146626545609041152111168a7884286432a3c55a8f2d145d061e062818706ca031434080a5094a15ac2bc827504fa08ac30585ef07362aec6c6832111562f82190cee301d612d422283208c1702942b5822b26de2b1469c4321a7a20c8428e43659f42029407583650ad6182c30a44dd915613721b2c3650ecb17cc6f7460b85020d961b2860b0f560314052857919ae128c252876502de059c08f8f610f120b8c14282d30e1a17142e490dd10fa236c22747898eca0294062811f0f5615ac075822b1ec20b8c2bc8cd71f761a041cd8d7d12ae317a3b2c0a5045602944a487891d8615ac06284a50af2335c075837d0eca144c69d4789818a0d94052894901d61294251857919ae1e2476187648f570d943d5860b818a1ccc30547ab814a0314075857904ea335c2b5827d1dc6128c25287650f1205bc0b387ab056223fa3d5c0eb014a08ac04d47898f560ba23b2cb33153e270425a804f188d182e7d480c5014a1ccc2fc8fe30b923df417b40c5814a08ac062434599324ec466540c5818a0d14a0b85b30e5e182a37acd09145919963b28a9e8c1703ac30584208a9728b4046898e868b0294062856b0a960d140758665131e2aa451684f51e0a02344048e6119821dd421086f5080e2a347358cc48ccb3e8405280c50ad60d1407586158f3635f46578f79131d152e05280c50c2a15ac998854a8c2b19947fb454b818a0d14075879b145e26440468cae888f143c1494351939613e44c0434585020294062834506a21cbc06288870bf10d460528f6b0ad60314043827504fa4e4c88183511fee3fd4590443b8b12161c6aa43658ad602921a2c0eb013601cc03a871b17f9031605280c504573d5470440c584560b8c21d85f3014a) (q (ReplayFast.packedGroup 6 0x34c75185831bde39145b9933088d72564235810a8de32fc414241e183f6404c11180eb0942400c0b9816903c2038c378838d10fe241439c8ea310920ba2482cb430a211bc611180e303c2400c25080eb0de21ce6322841f22c244cc7b246f184460784809900303f601647e8816902e63a8c17484391a7a0ac443f8ccf0dba14420f0d00302d207ec8098223050a07841c6887f06863bcc136890483c307ec142825f0446038c80990d101d61294801858300b23f440b484a11d46302431e864505aa1ce478086f103c2349c64d90dd1b4a063c75f46f1a21e4434378887f04da1ae2604c1fb050a088c0719013200601647e8816902e63a8c21c8c09183e1442604c0eb01be140c20f91930836063c43744399d6a0ba2183c307061615647d941fb84fe3f4c0fd82230872251c4398169071a30247518851059e404221cd01321a23f4c0fd81691272016412080eb094a160c8098ea32056034c21c8d9ea0573f4c0fd853f9d460ac45b541fb84fe07ec09591eb05ca07fc0fe887f00b23a8c1be85110a7e020442148499092121a80cc4a50b05404e0bd8fd2a013132480c4ff9927e2dcc54d4ff7998e39641fa8e529feb1b146054fd384463e260758f8901c124167bd89051df13c060758f01151a2aa479686f486870e344a3819906853ebe27b8b70868701fc1a14f019e022a6a7c4d31f01b93c069e88f009e2f1ac429a4f0195422a9c5b991e6927f2dcc49f4d7790d648ca60bcab10b522ad25e1c38b176e326c5e141979eb202b40cb8be108352f8e1c58be31936305a424d12d236a088c221884910f5352606788ff14252be643580dc94df176c935434b869607f40fd8eb715f22d7c01f498d8406042c46343999b2636fc6de8d7711c635220d6c1ad07310c3e54a8a6f0556263205cc7ef01720c3a773c96b23d131666208c4918b2238c6224ec79aca019c6644e8b9d16386274ac39d1ad92f365e6825b049e30e2745ce5b1ba6358c4718e589d07320c63c83f31845388e10d8e229c6f142c8c5918909263e2a700cfcb1cf60a7a0b8c171002d37961ce8e289b771c4c75741e983d243126dcc2a715d5261e27a89869b5b08fc438478989ea1e22695cc73049a34aa562cac5021505b61a5826f02d9360e20289a4992f09bc04d48b384864fa43b188b296230b7c6c141ad835a325a535c4f509ee29aa2aec4810aba22aa220cdab0a2211045884d85860a3bca6c1c293153d1a1e08e8686913322646cc4d7f8cae309a524ca491e6d0f168d5834b03fa0f125c2c5b1170935e60ad8c8a9a9f38048af4d4b8b621b745ff4c33849a30ca002c24f000934162848d049a7b03ac6c24cbb863e3c020d2c72b0349314ea4f801697f717445fd461d8b1e187229fc1f10a7d04ee395813a8d7b1c8435e4a138716284a1d9c39d076530ce2ef8c32989b1c2c78b4bdd84463f4a476c65d1d05233e476939c8b7701e446741e183c23a2a2dcc5b90b762052273c4e7158d290e1c994b5072106b6610825b035a290c65d4a29989a314a310ca2913ad0426084862119d9275639489d4911322248098bdc8cc314ac33092fa99db1ad4632c86d1d5d147e28f8d8e98a3360c6bd8d431afe23746b74687846215dc34347178e061c5a626c25d1b7530fe10d92be92d708644b54bdf9882314462288dd18992e6e751816096c31d4473c8d4e96bf1ac457c823f0a692c861d6816094d3524c5ac48999af236e46a588dd1b59058615081608e6b437420d45d7853e0a8c13d8e4088c7231c20c443384d622c21dfcb5f0ade2d82150c17b002d05d624d84ae82c34854140889902c21a540ba86851d2a37920bac8991d2a05d415081610d0a0efa0b0c17502c205ac44c82811642367a0b0c28102ea0a849ce84af093210cc44c939d1d2a12bc24c8ebd02c110ce44c8e9502ea0a841dfcd9f273a16c458c841f27aa101c48b904682eb22647fc81750d2e160c0bac89902ea0efc13f8734877f09fc14083bf113205d474a86850d2a37921dfc1750b62195c44c8277126e3a5420f80ad24160b7c7ab823796e213dc5864175850205d20d8c323095d05d644c8ebd04fe0a0444c83bf044606c415085d702ea47ac1118e9524663d648b08236877f0a040d883bf11320a841978fb716e210cc02d8e6103560b7c6814433a49a118a1dfc281113210cc15085a1062247ac53483bf1632016a534cffd04d240da1dfcb1726523cdc2b68a6883630df41df8899054206c41118b9b050205d60ba8d0300b647ac58e8e6103562dc25cdcf89113106c61df889905420cbc5a18b9b0502016c8f58e6128f22dc40d88b731ca52e6e44c827718c90efe58c8899249a0efc0b582811643088c74a91eb26690efe2d8832f19fe2c8404a80d901a23db47d787fd077e2162590d2331dcd2c6613b8eda94f726ac53d8acd0556266a44cc27f11310f0676783c09133485444c43c3a7fa02cc05b83c2913310a46cf889916422f7a44ccb21054210a4709908f1b3e2c641b68f23293e12bc2498277059244a444c4b21854209dc5904b1996320a842148e13211e367c13b8b21249a2f7c1b6949f06360b242748ff517352c6615084291b3e09dc5908b1917bf50341b64b19854210a48478d9f04ee2c841b6949f096212bc9d0849309322c6416f848696330db41c485b105922c625e6cc8d049a) (ReplayFast.packedGroup 6 0x29e6d18e530bbe395203fc07f06860ac203fc07f0366088c07e80a701563c9407284b7121a09d45a940a78152029c067809502e6016407e807f0366088c069827b0d1609f467484b681a702a405380fd17aa04841d68169094601fc6cf80cf00b2048411180eb1d92352443f93d101a5029e07e8bd5024202a41d6817300b201fc0d9822301d6481407180a702fe09ec7729303292e24440a48efb0d5625520bfca9f09de367c6798cc11c862dc428981ab06fa384a0a4c50d0c2a2142054c07f0366088c07080e5012a02a207ec07f0366088c07e80ab1e4a039425b8169033209d405580e50e722d4a07ec149036601fc075858301fa05fa054c0a9110903f604a82230fda03f4067887b04f20664183910c81fb02543f68223111e41f413c84b71d2203f4183417f836643440758121036605fc0b4807f094e2da40e480590292033c34f866482ff052404a807f0366088c49c80e48293052449f816901d6160c03f81b30242129c5b48278829303ac03f81b30242088c2538145068624fc5b4920503923d640bf814921a2144c1df87ab1c85052625b81491e4203ac2c18aa51b3e492406f866310b10d0e09083ac84f709e465d910c84f334749f28db104a634420bfc18f075a367a069caa1151a2f14551407f82420eb415880eb0686107c0bf80d302d2128c03f887f03c101fe0758343083e05fc0b482231eb204841d680d301ae05cc5ea84a310fe242c2868a6304f219fc344827b05ca18dc142888100fd09ee344867f12361fe46a785d10da2104a13cc2931d92368a0bfc121075a0ac4075841f04463e240bf819784ea3f220bfc0eb083e02b411181b31f120254447848502ce1dfc0cb80eb0686107c05681b317aa088c7c480950242223c5fe817f010e0b9c16982e3050209d45c68bbb069a462c13c8e07275a293213cc34303662f5409083ad01d6107c25184fd119a3fa47d0419781d60d0c20f80ad03662f541118f89012a04841d6888f17fa059c25186491f920f0c2ea81e11cf2097c13c827b04da09a40cb84d3271a244455d805b0641192611183431f1203ac20f80ad03662f5404a8121075a223c242886b17fa05fc0b3810d010e2a6c324877f84163b9448946498c92144c1fd8f0e8c9313f420683bd0c922e147874649953e1eac6aa8da286871dfc069864902860e340d981210446129c0e48ed310fe2fbc1a1892689fb4e747648b7109fa3d9a3bfc1b3044619249f98121094e0b4c7694649920a048432480d302d2016407581b3083e250c33290d10efd19965598a2f15622ab45408a7309de1ca446c8fd10ca216fc3324905836643444824943871e3f2484a887f23262d82482c1210c920eb406982b10d3f05a40758583024221fc2868a6316e6250a324c1b301d6241434f8223083e3e2413a90d11f9219243bf493f8366300249cc0a916c524160d990d1153604840d9822325ea03ac20f8f8921a23a9425381450b0624141c789391f9242542ea827904f609b4134875116c2065c02d89571576416c9cd4905824206cc11192f51d4a0ac4324c2231f120254043812103664bd4752810d094e0514075841f015a160c747848502fe2d8c1dd8323273a307c38f86488eff160c998921b127d19964038a8f22162ad479e8a9a877f160c1df86651d92361a204c4090efd229e20d877f81022c543bf43fb8dc2352a0d9c32b036501fe03f877f0b36254a0d9c2e1024203ac5908327202609f409083ad02d606cc49c80eb0b060fec7478ff91c890fee38487110dd22f0c2898faf17c507ee4808a2f14be15bc52e41b3864e05ec8f5827520fa03ac20f8fc90242129c1d6858303f6021c0ff81fd02fe05ec090822301d602ec7648faf16e2085428e88090eea1f5c0d983fb07f20f5418e8b610646241443588a708ba040c2868e4a97bb15649cd43bf877e4f325b4c22316d202ac439947d221a4d2c1834b69a21e016443f8b69048e1d44295855918b212725b4d10f0242088c7698bef03322f7420b43bf96d20efa62cc121044621fc7ea493f927e361a5f7cbef1da53136075858298671b6c369877e983f49349f48fbd1ef23132604c68b0b052c5626983ea8393499ca0884a682531c5c24e41218242072402c822302520264509c37b114907861e18f7c8393048404c8fd28243088c0f08121071a050c47f81c900b2033c06b8019033209d40bd8739861636ec1834649a6122dc2235caa123ce2a9a0d1c7030e16473482d412181d640640f0827503c207245a98b1500b21ce404a81211812088c3f684a1019e284c435946f010e3a8c0d181ff22d611aa0d1c0d7019e016411180eb041a21fc0d186491b3e37bc7d793e505f930260bd81c88a73316462b45378a6e396c29d8e588a6f14dc29c8e5c8393078404a81c91ebd233607582f71afa23345a1cfaf1be507260f082751d461ce40758161168630241118eff05c20c9c22b921b05920722604c1e104ea03ac20f8b431d4612947e48327243607ea5a1c0eb094a3a8c0b081e10e7209d4170949f059203ac2c1845716e63a2a4acceb71e2d241669b8e5b190a30cc6b341a3a266068c2948fa29093255c230473984fa07820fdc5831ff236920f0c2232026078410180a7015202ac0908f8301a621ec0fd82bd060d07ee07581e10406404c0fd80a9014e04842528f8328de)))) (q (q (ReplayFast.packedGroup 6 0x15fc105858325e2024c32c8497040a4e7a074c37907023bac74080bd04ee3abc00b920b016f10a41b68d9e80bf1b6c36986111c0500ae075802b084216cc1c0888a8057162c2d980eb0bb20e0435d83fd0b9216ec28483ad0bae07f40fa82091c8202dc05880b5010e09d46a3801900be23d407480a5081e174420582e1059216045ae898d0a7a1d0c24483b70056369c6a28f1b189635cc6d48d9d0fce08b492d8d0f0c1244941cf80710bcd00ae30a87e70c3200ac63b824d1a591856641824d1a690ede1db8d651b4e38c43e48d34876f1f9c30a8619005638a47198e0f1ab237241cf853b06661eba015c3b7004e00ac61b46198f961f1c3cb882b0b5614ec71f8d370eb6359a30acda91b1a496c6258d9b104e343c39e83b68baf0e042c585c90b7617442d9872f1dea1604a15854f0836306c77682848ba316cc7f345c38cd211347c045bb8b9216cc3978ef507021bb445b87f10b76153c5c9841a8b170b9c2d983810dde2d74241875705be049c2ab457383fa0634461455781d63dfc2a9c063014912e60b9801688db035c420439781f23a3a16dcb8d0dcd077e39b8fa883633db4747417589de4f4a0b8c0590851057e30480ef183104e609c93ce81c3005c070414d843212e40af40e586520164258846d095e05c411382db024a21cc07281df072e1c0c24e814d10d5039602c84b1024a21cc0728171044e037476f924d00b205d42588227071223fc0d88cf481cb05c41138059065212c4092887301c913f62c4826689df016400b44e78cb6294a07ec54901f913461148914896f1c147f0444b9d36031a224c0eb089203ac9614449a8fe263a221c0eb254911060068409802e016402f43c58d260ef62fb858287773b3420f413d9d460ac409e85f317350c06007805e83a316cc0b0413d9fe20b84140813c835b39e420d81fd03ea080c5e586de82a3121c9cd413d85be2e6c2fa85ed0b5e3a8c0a8831d065605e40b5813d0ea210845b0840b17c2222448788a7099e1c5c930413d82a20c9c195831d1d460b7c5cd85b306220b64164813d297606b481f8b0d145906b60d681d1207e2f320e8ca4d1b46233c5358987075e251209ec421212a05ac0bc85af0bda16cc18885a117c22d3c250846703a2390420d83af027a263c55392a310160bfe3f98368827b0bfc21e813d054e2514575413d9b0627242b9813d13590bfe6258eef1b49074684a85111cd65204463841b075e074455d854b196907460e8843d06022c5c4a2936c83a3112478a8b17128a381a0a8c2df173617d42f685af1d4605441dd85b303a20c7c3428cb708422d8420482d904ee0b247e48e091d2222cc11484c72975074616f8b9b02a20ef42fa85ed0b5e3a8c1dd85b3065e3a1c17f84af2552074448388930d7208fc9a48018877b09dc49343bb86360dbc194904f0ea212c425781f50842106c71c88f71efa3d2c1f541519d460b7c5cd85af0bda17d42d98311077605441bd85d72976035426f8421077a0c7c65b827705921ffc30e83c509520f0428543c5893e0f144c78a9b1552279c54288f2878b035472083c5087a11041d7803f114a083c22182a712a227dc576813911e5110e4b98d830a3a0144760444188820a9c4a8804f13ee2b4c711876e888325cc6c18e2300a21dbc4d643c59e2a0f1426a8d0c878b4e741d78407078a013c5ef43c59c463c2c28e43bd865e11047438cff0ffa155a0a8c2df1d460eec5cd85af0bda17d42d9844b0b860c7c3428cb705b209dc164829f084208a40a884a914ca2fec449861916220a4ca528da282a316bc2f685f50b66121c6d5849f078a224c3ec86b9081e0ef422184d102a1112e18884210a2208a484a84410d0a32dc770855d111a103c106813105b2112c21e84b7196a0c042a544b795764db479b82a711e62bb2225cd8d1522312a224c8a926da3c52220c32f095e3a1c1e0cbfb11550eee5cd85af0bda17d42d98329252e12c421084af05921c5c5fd8441112505f63a88b6102fa12721b4ce5114fd0d2e5168f3b155102a6054809906f62fe2183c5371cba38f467d8dd51aca0e7c2c587c0860334ac12d824f186902a607583011d7a0c0416c8ea301520b2402c832f295a3ab4183836910850c0616c80eb01b202541808397083e1c0c3808705059209d41a683070f7a3a3c1a5840707720eec2cf853510d6041c0ed434b81d6212424e4301812a036406882d900b20cbc7b68e8f059209d41838ecf124e433c1a58103112102a602c8edf065e02a4164893723d621dc84a85d5156e2ddc4a5844908960782054c0ab01b209d490c8fdf06021c34054436986d24934767421fa49a0f02054c0a910d9076e38194b88293087c0ed812302910abe8df8289055e1e1a242c5a91a7e0a246b543c7997a38a41f98e30868716a44fe41b180b203ac0d8841e860f0164257427b8d8e2b446e142799b7a1b146df42238e32242424041b3835633220c5c39d004e1cfa07ec28900563aa203fcf310a19016603f812700b207fc03f80fd0132307207ec37b00fd024e2c18ee525ba381432b891680b301fc07e809301fa05cc07e80590446284c03f40fd81fa01fc04c80e081fb03f404c807e82ff4b7c0c5414990e606fa090c7050e1a1ba207ec07f01d64c7c90540e39c42363a069c553078d033e2738a3a81530bec11c90550c45) (ReplayFast.packedGroup 6 0x26cc5258fa485e3188427c833905e22b2c4cc8c1514f10ce64f189ef182a25b2178c3171e1229b460a8a8685df0bbc4f98a8b062e2b3a177c2ef12462892177c319062a2812066cd7b1b16362406686c514162a644dd8b0121722cba07cc08714f603e424e840327b6459a07cc26501f20bbc18c8a45062a0ab450142ef8c420d5418740f9802e03e43328a1b03f103e63108bf7061d028e16982df05da005c173816504ea0a0413e80f906ca02f41b683311f9206e47948a69074e028c63a8257131e01347a440a381460bbc6388e2704ae16a455242ef8d863a9470d40a3821a137c2418dc706624d7c1e4898f154a2a7439185bd014629fc5468a2d070a0bbc17886a11e660ce43bb43c984ae31b21d3c49d090637821b2c28105ce09f413a82ed05be0b4c07c836526f611e47c94365802e0d945a88d7b188e362c6a18d891ade238c22b812f01f635045484365802e0d940b68959069a003c69c8b8d10223eac13743658732120c20193db11320d946288479160d0d964a6836487330e6422b8f928733005c29c839915a22a446cb438f802e026c1fb930b0c0a115c55d8a490a7103e616f82ed05ce0594140827d039e3d540968eeb075a03e41c7849d160e13ec13c8d92871f2d446be438d93a6262a1c5c39314860b4c38192fa86cb36dc22c8da7090636f2176c057024e059a137cc491af636546cc825d0ce22a9a0dcc16d016619a20b2c2df0372015c0b28f27014a1a1c0b341b983720b7c00b8ea31eaa02920dcc2df05a609d414082e703723d3c1fb8733002e4f0c752887d014a286c17691e321b106e600b827d05be0b4c13a8281010e043404d916907ee44ec137807300ea0e2c7e59277079209047f993c5047a3b4c9c98bd10bf2106c38f9339071a17fc81f8521101220343ba8e9906ca2aec0dc8a2c86cb0d94051907304ae1a8a1c6c017074e3e2c38e83e487173a94052438980ae0592176cbad0e0d015e02b81cf05da0df480042ed80ae11e402b81cf05ce1c24140807e8513016423c812e80af015c13a80871d4a45ac17385770e220e2c384838f05be0b8c37582ed176a2f6c5e78ba717921b1c144833315bd0bb613a857707160e341c48bc717662e8c5db82ed06661b1c580438984ea15dc1c683890b360bb4268828917622ea43638b0e8b3745545d244d1871a0e3c27a8ad680af09d45d78bbf05be45545eb4001904220943c6875904ce000402b449d964637a46f186c31bcd124623384b082932fe48f59233029111c61e190ae872b393c72e845d19f50b163988227072906ce0d98cfa852b281c18c8b26847b0afc33041db8d8a0d62092c59b249618c445582231df103e6092836d05ce38d4134826b04ea02f416f82d30cfa0c24198801705c604340ed8123113622b447780190e261c34311823d0f3603e49f7423d8c0618a48258a8483b7005c7948c5e824b0db41738e3504d209d405e82df05a619f41849095002e0b8c40880f91e5207e42138491131d03e61b682e705be048c45685d30afe22e205ec2e705c60b7c099829504ee071c1b682d3017a08f445680f9024a4d04136944304d6076c29a82c50a9e4e7a162c2df02660a5417382e304ee1bbc5f69366847b0a5416f82e706da0b8c16980bd024a4c2ca2180172682076c11e81c710e204bc07d80f9071e1d4414c849d09a10a5616f82e706da0b8c16980bd024a4c2ca2180172682076c14a823d86da0b9c13b83ad10b23d247e48e351db6154492341db8d4e0b140ed86e904ee39fa092c2d305c604944568e0d10ea09dc136823d0dde3c7429a847103b502f643680bd27764c1a334d06d10451996654825904ae31ca331c607171119262d98bd08c7319043968b7882df17c428c88370cae16020b3c05902de059c7e64619a8de095c88f46118b06179e7bf80a48baf00c420445d187962e7a2ddc65d0d19162e75180a48afb09ac1628ab6892f13048c94463849a0a2453944219d46375a1ecc88704810ede0758b9a810302045b643799b520e6c1bc924d1db609dc13a839b06f239248e9815686f318e464a405f8d1611dc02f864686b33cbc19987930f760d62104ca3f00261fd2102c6a9202d061e04c818683ff1e343db4133826614240ff4133870203a407a802b026507fe01580e902673c3c25840e9850216cc7518161026622dc17380e8826716cc751802b02c216c428493b50dba04ca090c1211d4104762a7939a81274bb4921403f823a47ba015c03f050200ac6048092838f1c0c1ec4093807e0e0409080990056024c0e38f2306da22d414f41c7807e0264751802b1d95024e13a803f807e0e042849364807f00ac1c081c703ba07dc01f84ef0126081409085830e5a22d45e0870b0d5a018c1809413194a321a01fc381038e0354720802b007e08747a98f73218e1a5c461857c807f00ac978803e83ef07fc694403f8702071c06a8f470056082495b803f0afa15349de403f87023d1c10492b701aa39040ee802b116a00fc45281f701262f04385939e84133a8c0158381041230a42a88641193a074417442098702077406a8e41005600fc41c88a503ee08141748209195a15f2104c69705d1081636d86d30c82240a0e3cea300560e0417382df0246049c07481c7040a04842bf820b0b06153c24b84a909ce42dc7c4842908c61bc2102c1270056)) (q (ReplayFast.packedGroup 6 0xa2420c82a90cf6267220cc67b13610a2615382ad0511088611081d483b738c46ac81db19790ede1db8f97154d0ede1538aeb0d962b4a1d2caed15520a9c4e5421f945a260452c86cb148d07de66081ab1c2507460c684cf291a3a2209ec1ab003e03bc30483331e320462042c0f11c79000e00183b70279000e751828101c2000c7f88c7a80070e5c16c82c905c20b7c0208ea3098a0a0413b816103a216bc06a8bf9252e04f404289271dae07dc2e4800283ef39047e5821f0006409443e400383ba068400e83a5065e054c60e918b08ae000c3b4875f1982367c8ac8d5c810b01045fc813d0ffe4a5c7208fcb01aa07dc0ee8d9f087a423c96e85f102de1a5ca4584190e1618747bf820129363aac0858085065d131616c82771d46010416484c502c207442d780eb027a14b434b941d291616041588e130a9a05bc0ca86b90b360c9c82790c103e64e0a0cac1951a7114b607582d905921e7c709834d0a5a166e55d804f26d914b61948327206612bc66a84b0898b3a8c0b080eb027a0b6413b8ea30592074429684c51c2514b627481b9087a367a262ce07064e14b42628355143a2ad2296c9df1305131650489b6841313049a28208872f3a8c16f839719f60edc16f813d1d4633ca246c5d9242911be26091f2872f11bc16f83971d463262237cea305be33cc16f848d19f211bc1508c2b19b211541cc8cee891b11bc16c82c905be0a8434b941d185633bc2c18cd90bb23dfc0608cd1046a0f6c669446f872e0b7c2d08ea316fd0e5e75182e105be0e141cb82c904ea3374669858906661b1400387b706ad001e3c680e70c12001a0f2c53b03ca18ca103c39d040d0e5e16f82d905733a8c67141e783ce20243ba9076851329dc56a92431016211c39492850ca24b9c85d422d8e4e14b20ffc31f004506c60078408825f10d402d40fb81f604ba066c39707de03347518e52833303bc30491c4819b0e5c1f99131198e0ac472280cd19f2073c05180fb051103361cb83f3198e09f470c85a104ea358c0cc80cd03621aec2d482d51ba623741998e4d08de28cc89785e51e9e2c920d8c2751ac606c419982d51ba506c63cc81ff06ad03462848507256d03361cb83f3198e391413e8e191cb61b1406881991bea09d42d08da5036232040ad8257045a279c52180cc845b43f45548121085103364f3943d24ee25ec0668a228363369470c82751ac6396c2c381b10eb650ec69941b18f1a209c92d85d922a506661708e1904ea358c72d80f10592374a078c0ef0c120ae2068c3f3198e391413e839f01ae320413a80950132358c03880d105c2369402c81b081a3369406b8c81003a034406c80590b4203c40cc81b18c3237d20ccc2b1036103c672d8d63045a043470c82b10b424fdc7268e8b01e23b540cc883b091a00620d8c46700fe143428987310d2a13140d843979d4638ea09fc13f0a26143425891850e5a1b6445e413f88ee33c436d86d3230a120207dc0fb072e45a201fc13f007d0f6601883d885370a6c578457b816250220cac1951a8115de1cf8de48a73091c2958c650481015e0e280571249145699c8059187d04ee10d813a84df14ac13744d18a9e230224ec19d0d6e4d6a14bc8071e0e204c1c3877d052e04c4830443d887a03ac90d414981320522241cf05200a2c6a239c99515062afc061924e84270844109897288b32d6427c8a5684f31c5c13c440380b2005c99940e180b203821fbc72916750f964e68aef054e2ac21e4c36d02c20e421e0d0950ab642ba081d137098214bc8bd845323aa040a1d3c7f10a290e6620383ba871f2e742044365802e01641b2843c8717005c02c838b18a610f21c5cc5306cb005c02c943b06020d921c2cea319f90d967b08f48868713bc0b880628673009c8a283b482cb17cc0b2430989ea2982178c3c11c710ade974857b15fe458213dc2310aee44ec01a8039171509e632b84ae84df197c6b442059da60c1493341659d46390a094c203061639ea07cc7bd0251038e685827b04f103361558342817b173c10240a382ca09d4140827d05ce0bb416f82d30146033407c82ef01c609bc05e8f29074e0bc2137c0e304fa09d416f82d301460bbc07c82ed019a005c6bd8c47056e2a42071c27d04ea0b7c16980a305de03e417680cd002e0b9c0b2828101c60bc413782b7157629246228c4106662ca215bc27d05020b9c17682df05a6028c07c937b038e1c1c23c930a84df0bbc07c82eb1ae2365c6cc86090a7609bc22b83090c664dec41d93db01ce0adc6c8426f802e513409794430dc632ec614826e861336646cb853b1ae2182422b86331076039c15b8d9127b611cc1c742f1817a29a2071c27d04ea0b7c16980a305de03e417680cd05ce059414080e30cba1c1c98582f106da478c98188b885e31aec23c839881c71aec13e827505be0b4c05182ef01f20bb4066801702ca348417880e31e522aec64d8a4918a9038e0b282df05a6028c178827d04ea0bb4066801705ce0a04071826f21460db2178cc29172a0c22177ceb716be12fa07cc0971eaa27fa066c38b072214a40f98ef881470b4c16f82ed002e0b9c0b28275050209f404380a3293a503491484e914860e441c981f10e021c1407c80cd05de0bc419c8319062a2764501897106ca27d219cc33913f625e451089e106cb13e460a43398626) (q (ReplayFast.packedGroup 6 0x400182e11d4614dc0028609072e008411782df0622011422f8345198a125c65f839f0b0e030c40c882b24b6177c65340c38a86151465e8435193d01163628609003a03bc117815f033218cc2e68155107620f45c180e710562e649068337008a330c24b8cbf073e161c92d88150bba16e42a08545230501163f28609045e0e8421b91150966464c65f858724b620542ee85b90a8a1bfa000c00305c200047518e5c80033a8c00082e11b5100060228697189a011434b8ea30abe0004005802100060b6417083111efe030c1268d368187266433b884d101e030c26f8ccc81871bbc80d8e56808b000415082e1008a3a8c724837901864644001806c8187011415082e11d460de4724800305be03ac06185df056202a41948aa481870b8402282a11d4639241cd83990199011675180010042000c17080451cb6096c2ef806d8892265a022c2e1004203ac72d825b0bbe2ac2000c02105c203047518ccb1d46002c010800505420b6416482e104ea000434b8045009a013c2c081951ace0ccc4f283271519011600086970abe09d401080bf0186002c00282e1062201b42c180451efe0cd46838ee3049a10f4559831b064e19dc54089e92782213a036c00104ea002c0028333008b1a5c15082d90592160c7bf85811dc6065456d82a7151d000675182e11cb609d4751800b072e008400e800501de08bc15082e1000201141cd8e491ace0e6471f839f0c0a01c484040018042096c00182e11d4614dc13a800b000a0e5c16c82c91ace0ccc000806d087a3b6c719406d89d22a3a000c5890666177c12d80bf018600741ce8027173e2084000878d0e7a01b40aa860504c646041c3828d0fc5002e16c82e100163a8c70e400b85b200840058ea3025e3ce470982351c320e6422a423580163a8c00182d9025e3ce416480870d2e3dfc11a828484ab0ef403f418984aa24b2097cea300060b6470d400b9d460b640018e1b05b20e5c002860900163a8c01083f5283a068465a86970a760074077822f025e3dfc2c1853d1a4a03ac13a809b00ca01e421d85771e8504be8cf800b9d460fd40d082a100060e5c16c82e105be002c22b845f1c2e0ac4097807f0d2a144c054872f085104be16c8e1280170b64150800500420ecc1f78e1305b2162429d8399001604bc708400b8b120b6470c853b000a18241cb8021003a03bc11785491c220e7c038846b1a4610d47f4800b1c2a12240c443b38a761824117805b1c26108470c8e0f004e150c1d983fd077510862c483ee87eb0b641fa8ea31c250fd61fa85890a761084751853b07ea162412f8473000a18241cb8021003a03bc11782d91c321524708839f00e211ac691800b0f02150c4938e0e8a930b6470c8021000a08bc6c6825b0bbe0e6474a8e0e88e70a8416c8ea30842016c09783991c2104be16c8ea30542016c70c80050c120e5c010801d01de08bc1cf807108d6348c0978fe90016385424487eb08ba4452235c39f00e24232231c4071df9108675180050c12008411782d91b1a1a5c2c08f7f0a7a153c6918e0f073a1d3429243f58a760e5c010801d000a0fd40af86c308420b642318275226232e2231d1311aad108616c83ee87eb0b6422b83ad07df32d413a8d5280430a8416c8ea318da10847518397000a0a8417082df0042321475186c51886238c19980f108ae117c9df861918f211bc63f402188423a8c1cb82a105b20b2417082df07de321429d846300420fd463f446384ea30821f7cea305420b8464284211d460a84001839704ea308c8bf83ef18f9108675182a10006320a1f7c4971d050f6e199861880430014150839718fe117c47182751885007e00f81ab02bd001615082c9000a3a8c62d40059d46001416482e10842000c1cb82d91b9a0f14010845708be11746e882b11b9e01fc8cf883700563faa010c2c9000a3a8c2358463283a1a5c2c18f7f0bb235cc6e48ea307de0b240108d1704ea0f6c6a6446b9d460b641648dc688c70b247518dcd1ae60b24170842107de1b14231804d009e0b6400180050abe0f142a4854d0a9e1744377846b0d2e160c929878f13cd11ae061804f01760c44193832b063a11cc250846a8ba327cc1938aa88a93160478e832b13e514960138549049a46fa231c3ef000a0b2475186970b063dfc68b802104ea353477184631ae50fbe16480031d463752002c2c900060fbc31083ef22620b246e982c90542316c16482e108421494362853b07de188c1cb8d730bbe181c6e7802108ce177c12d82b104ea040c6a687e70b56209c414878d0f061d040028d17086a17446e446078d8a1174303917f03ca32ac2c482751a9914961f782c905b244c46e343ef85920b641f78ea31b8d0fbe16482e10842000c1f786c70d8a37721f7c62305920e5c00182a105c210843188ea318b63a8c6ea8ea30cbe117c1f780211b9609d46b98d4d0bbe162492d81e5104e20a4292878d0f061d040028c131a2e0f2c341465f9d463742318cddb1bbe317429d801d16fa37648ee8dd28c470b247518dcc8c4344c46ea461d88ce0f84009944a8c3345bc9064605866601c427e44559c1e11546c6400b81de08bc3d4800b1732009c17587511c1d173e5c784a687eb117c20c86c302be0fd4655459b9c4a39dc3628e748a5b18247da4419803e1062262c78f24a5106600e8c228513) (ReplayFast.packedGroup 6 0x247518da70016000401486c71caa0ac41cb8021003a001407782a105b20b8416f86970b0616047bf83bb0152153430a9095008a01a40388153063a05ac0bc8113043e3dcc3b3857301ce2c7409e920c80e312449d24069864e1312022ca2f252e10f2014cea300e2001c004800100160e5c010801d000a03bc11782a10006369c0428091008a09d4014857f116a332471e854f0c2a0304034818b1c61024600180070002002c002839705be06cc09e920d0f461ee41ab408580e2001c0048001001600840028003072e0b7c075801f008a09d466480c113a200ac4c14071800e0024000800b072e008400e800501de08bc00182df1d464854075801f008a09d40148cc91c7a0e7c0348da7018202443ae87610e761dac024811280df3a8c00380031c8d0196a0e8e30808b0f6c6b240299d460ac400482d90592464c0418eb91d5a52442a888ab2341007e0d081b304ea026c6b280790109001e004848d0002002c002801f0b12001c061401f9d460e5c0028021000214ec00586c5003a03bc02280290356007c22b806502a6044c3b487b906b501960048697096100a600482df05c20e5c002800b0002008429d86c504ea5074158801d01e203bc1888cc5170632f403880270342057c22b834500ca32fc2c380d5022605640aa8029104e16aa014c39d0c1203bc11780e70e7600a440a8207173201bc3bd854705f1035629d91270ed101c6004827500160004362853b000a18241cb8021003a03bc117800305b20b24170941d00e2115c233801f0c66330c65e883b0742009c3f2873b086e12cc1ee9193197d01c634b82551df63e44756404585620e5c0028021003a002c00080f10d8a14ec6b08045194245fc1f9801f1abe356c22b84c10a1a0196004869705b20b2416f80d51c820744487822104020cba022c397000a008400e800b000203c46b082b10d8a0024304800305b20b84022845708ba357c34b8065005635741e285811fd620da032c45704aa3572022c53b0c66079441d85850fce1f9408c4009800a0004304800b072e008400e804500ca14ec3628ea301e201c400481030c6620ec13a87e51ac2045c0f285850fce04667768079240212cca418d5e822f177c6a240098d8a14ec30483330b12483400387a3104e20ec74f85ab0c5e13f42b080090f69040e1cb81030222068408b8ea30042000400580650d8a01c4158804500060b641708d450bbe096c08c809b00ea01cc48789ef024227ca08cc0eb00b227ba081c117072e00047518021000a002c032801d01e204646b081171d460e5c000845d00420014304806500e2357c22b82b10a76011411782a11a8a177c12d8d5d032a040ca178d590aee1f9c6b641198d8a0f6a08bc275008903c6362853b08be06bc0af4071801600040328005072e01c490687a30f721b141ab40719d4601140058005066609d46b140659d46000c1708537008a00140008609045e0e5c16f8e59027a48343d387a500ca337c1ca807101e201e409792011c6216142a1839d0a4d03c61cb8021003a0014077822f000638f41cf8749004a009c69a84351c6101c616f82e100060e54000839719be001409e920d0f4e1f0c010800900e238c42a191810f6a16141ef91371c7901c6001812f1c7a01c408b4065872e00040028045027a4834073883b0f461e743d3876d0006396415882e10a6e021c0058021003a03bc15082df01e204648888065034219ac04d8eb3017602a412d9249056504f6005800500060ccc08bc2751ac903c660180870c12007407787671076046408b8a1f22f218cc88881a902aa483435f86c10cda09d43d18d651d3e098413385c105163aca022c00500021824005839700420074077822f00060b847518537008a33240d58e59029204f408c8d650ece1cf40788e31073a009c2a1918122da20541fe83df1d7238f2078c00301e2391a0a4c149000601141cb82a1000a008400580011d460b8466480ef045e0b6416482df19be0e540c48e31025e124c0bf8efa8313332466f83950312396400e80ef045e0e7419c848902fe391a0c4cec700d2125c71e417f88ae0e5466f81951c62396415881ab003a1d0c0bf80a90956054c5a7811316ba1d9c212873d292905fe72c81951c62150c013839d056219ac18f86950d0a32dc03f820902fe38f4183829b00d234d43a488250311065624985ce8293000c02283970542000475182e10562332416f8c0b1c8e03c422b8cdf072a0eec249840d0e8632dc25340f1872e002c0d580010042007400280ef045e000c09e852d02323594175876b22721d4471e8d35073e01a40128744808b002c00086c500060b847518537000a0e5c16f8045198e06ac00f835907e63e342cb8d63092e38ea022c00b00021b1400182e11d4614dc0028021072e0b7c0228149194203c44718333197e115c22f83450c3211bc66240f181e232820a4c6c5003a03bc0d5917f003e0d6422b845f1abe35840a483f31ab50526304822f098204bc0ed814909120f8422680130a5e0faa0a4c543073a0ce41da80650f8a205c1f5412f89261872022c00b00021b1400182e11d4614dc010800505420e5c16c82df008a06ac00f82b10292464c09783f082933a8c001804500160e5c0d582b100420a8416c886f025f177c060825b089201b40a48a388187209c92d40458016))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee04c899115362acc5588ab516de07ec7dc8f05100e202441780e5151e0e0c3508355220e1b343368a6e81cb234c468903906be04ec539409995362acc5588ab516de01644f4809903f63c1440588070ee2211c76f8a730b7e03941ae8465150236cc60886511d4e06a40d1c2b50c4a043406140e5956a2a3c48f866d2215026602c8a9b06ea02640724185830a2a6a072d46f002e03945fc4185956a04140fd815d80025272082c4f9042a3c1478181b680f7018403d827081b30e6c7fa805a81ab0004868805901d6021c13e828104ea025404c84ef0346081c082815d030a14440d98ea30a26190c5c688b92002119c7ef82e916e210f40ed924d01aa423c02d870301b20eec23081b910e239f449d8be68367000404381b283b7076c3f78022836703ac1058ee5116a094c54981da830b04140d18099050209f402c80eb00021cb45f68641117a22d45bd81b282bb46ac28886ad0309041610381a309de026404a8275050209f400090d100b203ac9c6821116a20414358825316e214040ae822f154a1214538422f84ae092c61c415d81d62dc428091ab09de1d4479f93e9048614a477688d502ba095c12c8c8c82bb29c454e87dd15450416277808700b203ac000815d05ce08bc0828fdf116a22e2082cb5116e23cfc0dc85010b360b040828e26845f48640ed415d80b22d44075822f0186190c31b8b0704a613ec0ae8bb8845f000416a912b045e3a8c21c422f875a407a108c0010cba1fbc65d8747112e1c1c11c82d317723ebc0aec15d15764ca412b81e50b52323a104c15b0571081e0d184ef0132025413e800121a203ac10382090cba1fbc65d8747112e00f445a93af042244c47038d8c8423381c1848d928413081c0d1809904ea0a0413e800121a201645a882090422038c32183ad160e13ec6d1421189de01647ca91311b3e4ebc6c689270732036c7358aba8413016400090d104fa0a040d1820716a2084404a820884231a2c071420981d644c42bf854f00c203ac98189111b3e4c54230420783460254140827d0002037c5f68185271a327475193150a9e23541dd8d9e8347026404a828104fa00048688059102208d4103822f04121c1c76981a30959082604a805900024344408827d0502026411a8207045e03ac27782d5057a071c4358897007a30a4108420784ea000404a805921a220443f792d504a6081c13a8001012a016486888110fde4b5412980eb1a420264127820884a721b47ef424f96e214040f2423584ea09f400082bb05dd08be02c80eb1a424ce481f8f1f101a20cc11085a91b2e326c2f1422195522e045ad4211a75e2ef2104c001012a016486888110fde4b540758d21013209d413e808704221c1c17787131fbe0822108cd2110220aec15e8ced04132ee45b881e5042216a43918779052a2a32103c0950fde000402c8275050209f410082070346225c9269252840f037c000823d00b2081c0e38897249a07e43f885351b8a167a103c059085e12aa100c28104fa00049bd905b1db907e62ac8dac83cb259c55441db81d62dc402c8b510a022ee41088017037207e4552909f151906e65a8835515fa2aea0d9c01704fa179413a828102661cb45f68185271a190445e858b0e161c3435487f10d5a3a8c26f82e91dda0a7c2a780b7012a225c7d080610e1a1f848b488d505f906c606d949d014a026404b8087014609d44908133036235f44f388111a4217fc3718217155222c432a8a708363025c04c8921293a02941b69095053e1c4c7ee8811084a37ba0d7c061122106ae385851681f7018407d41a9842249fa0cccf7d0775065615a86250185062e31d85348313018410e8ae882ff004c21941799f920eea0b5c36f1485057e1b1903c82b33a8c0aac0010c2105362e5838e82930004914413d8e5e1002097cf051016211c2df880f100e13e439383171822194409b928524ea442c7538065029a15142b3869d0f690486000946e82330eec014841a81b73a8c06d411786020b1a089c06100b205dc4204103a29e1cd2073c285229e21ba06dc0e701b636ba077d3311af9036e06d801702f603ba078c3e5055a268a077cea301de03c41258df481e334cc077c24f04b200047518d1a81cf0a8406dc0e701de096406d40ef81de039c61d824b01b503be073825701b5039e07380db04ba094468a40e79862315412980db80021e6a06ac061107e036c00787e1059e4dcca6140c380020ba2048c5c9215e3602042c0a506d9008624f802080e316cc090406f8b9213447174069969a16a45a44065870e3422022c269037100a622184288043124c1cc8009171a1a348c4401f8ca23f8a00ec0eb0aa5002e8a58d46801311dc889839907761034207800b0aea129c2548fe900121a2c344868f02e202948998b6b0a561c442fc86e1036238da005c3bb081a0e6423b849309320ee4004800b244a007420986d309ba142a00ec4770e224e848c4400b88ee0e6424983bb081a1264004836b081e444c02c8429170e1c448a191890dc205d4052941d0e350026619918a800f1b4c36d88ba800b15446ba400390ce172c330902280033a8c0008021072e00140058029003a0d5490687a10f0a001c004800305be06cc00f827501d6507434b8da71aca30a471885251a6900760038009000600747518064803b0ebc0378003000e) (ReplayFast.packedGroup 6 0x14241d688c70d6a00ac0c385ad0b7606c2039c07306fe073c7ed81bb006a225a01bc0e900e607d40fe837f06ea00dc0e781230596226c0dd88c7017100de18f831d01d201cc0fa81fd06fe030c0ec82bd0a0e142400c803717d503a60a580e9031204ca074c31d01d2025c77587ef0591052e0a582c905023baa1cfc45b19b10e76207813a8733172c33093e901490cce39591ed21cd0bee17d8fbc821304241728e1701d60e6413a82e105aa49dc6b08dd106660e743ff8c96873b37cc546824b23ee34c21ccc0011ca604241728e171be649dc12c828104ea4e4c6b082d51ba20d3440141098502395472b80eb014633dc2ec8275000201ac9bd827d1ac2385c061858924b61b1441683a5103e042476a8e4a82370cbc06bc0d720921fb404d83450775017601d800f037a071408d405780ae01721cbc05927410cbe0398075065d0ade1248646836f17dc0db823280af00bc01680568517073c23c816701f508ce0fd858083c70adc2da86810d2208ca0d6c28b05e2131c45584c30ab606b2040c0a525e101f603e8080835b433c0d641878396070c0f181868323036c7518375002e08741bd81750056049c7b982070322064c1ca857f2606160c3b181ae872b064c0fe837507d200a41dd85f708363a24158868128550dd602c80171f6d0dae5a08f3686c3016407593de8333140c0cc4189828606221adc29d06d90be642882f9069d0d660e18206868b103c019818886730dec06143379d920d841438068866b157c06d4069866e0cd48718ae50156100c52880690baa3f247fe825f163e0ce47968b4c86730ce47e44069866e0cd48718ae50156100c03486cf06730df413b863880d30cdc19a90e315ca02ac2018a51169a13e402c8a11066e0cd487180eb1692086494088070ff601a20d0c3630fa901a60d08b4d01d62cfc1dd80690a2613b48148e6f168e2c7c13b849c866f016450883371dbe0ce476f8f2115ee03ac2d48af28673086453a831901d6275457943378cd603ac5a48b330ada01645088b33153e014407585831f5a13bc0008c66866b2d2c76f8af480ab46040138054827f07f4804892f17cd0186030813e81530184054412580c20492178c06105e10cbe0308b6c865301841d342b780c20ada0b3c06102cd061e030818681030184040431580c211b20b7c06102dd034e03080d282fb01840be41ad80c206b2111c061044502e603080b8860f01842ae42fd80c22e1217cc06111110bbe0308f76837f01840df42eb80c2333a16ec06117c10b660308dec859301845c5411b80c2046a160c061200d0ae603084148567018474b42b180c228fa0e0c06103810a6e0308594852b01847ab429380c211a2145c0611c7109c603086d884cf01845fe426380c2398a130c0611d21095603084fe84a701845d5424980c2104a11ac061123908ce030891a842301843f0420d80c2240a103c061108107ee030883683c7018438a41db80c21c3a0dbc0610c1906ce0308518830b0184240413b80c2083202fc041137a3a8c18084b900c605a402f86910d021a2c25184a528d2270c4e0813b138a113c2168293030a06cc4df83b11c5906ce03085790b9240820c2c4e1138e49f440588070fe61fec1488f87135a1d1c4da413b9382157c4de813b138e082c3958f4d0526137c606851a827701842bc88ab090214642f780e480bf018c0b4898f0abe01044e4942b00be189409d89ad062a19dc42687bf0309066e030872f0d5620da0c2c55f07a626f202fc55f0542263c0318f7f00be12e4751819b090e06cc25094690b0606142e4942b060223ec1f588c7083506ce4e484a11386193c281902d1396260428a8f05100e48dc3d88315135a3dec15a82bb240e26d20cdc06300be12844e18f7f1392263c150855f085606cc32787290cf221343fb848f03c648da02fc1851efe50aca458583139212e41808ea3131e0a844e084a724ce26b418a8bf508a6017c69d41859efe522c4e4806309720c04751898f0542157c02081851382066c5aa81b3862a25844d6419b93923dfc751898f0542499c4d68315077637ba0c2c9bf137a12844e187290c9e3b4209dc2a123ee066a02fc0610542172402f8bf516aa44d42618495098212042fb8e2e81cb1ccc76285fb2832039409d8185002d04ee07285fb0e6617f44338ec528324dbc0db81b314e2013c0ed89f725a23ef456984a30275076e538869718c60c4c11e8ad2836706dc07285fb0e663b142af81b3153a076c4f3804d0dae0ec4550849f075a31ea0edca9d0abe128c55083b111961f7c3e783cc836f039439985fd10ce50649b7843d1536313c0258a0d25a23ef426a8d1083670a9c0278c4e830b487c0e984a3282204ec53f8b0915a62c0c58282a7049104ee09d8ae115ce402c571413b830a04ec54e900b153504ee153813a830b2a844a8813b84663442072c0eb0bf6506439985fd10ce26f40728ec5137e268496884a3135a21144e140e5931e005c4b980510d2e318c189823d1359007634b801c8133522c3234065956a2ac454d80991322086c0328a8f09ea039478f4065827602644c8821b15362ad45b78185010e14c45598807101e1a844c8821b15620dd403281b305ba176c885865106822a020d9c4df09ca14cc55740658d420e0c558866d00ca207453985bd08525274555831b17b1)) (q (ReplayFast.packedGroup 6 0x5c4b0813b01d60c042bc868101ca1ccc084889301f62592072c14b097204ec39980e5000217f413f82c081cb04ec0a58c5325ba03920a5c13b0002162a09dd3031dca3a8c039940d024a0db484a817f053e09dc13a8f5c824b000407080d51bdd048e0c081ef0f660cf2085c9f30b5227ba07dc4a509463d3207bcea319c1038e18d9228817b0444279833280f31a5c2f2407183fa229a02ec311000601c47a78311000601c439985af17fe189432b82810b4203dc003844516ce0dec321863704920174755869b29763a34740813b05ae083c5ba899316a101c600b83110b1602f407d8017062203dc0388311047a49340018007112607e411f8bbd1d464d2484785f525522b02038c0032206042c05e831101ee03ac2ff80fb002e001c091811b014601e4383887106f60b5413d80e3007e01c427a859b04b219c44f38c9102b60e12071c0e30441048e085811b00064e4c085831101f602f411e809703f210c2085c0fb017a4934001827504ee4e4c977914f1d46403205ec31101f6001c1bd82390b9615f47d3889f1d5e051c09182bd017a2e42001cea30622000c2ab407197022aa2001c165002e0c4475180a50aa2001c0858003029608e4092826b00e10496399883f0cba15447578129060a04949b7414b8cba052c002400382160c4400b8ea3014a219c15f800282cb005c1888ea3014a001c0f9810b16ea3d440a5c65d0e66154441f830511564dbc1118125803a046e1bd828482171ccc0858311002e3a8c05285510486408c50d826d06f60b0429a410b802e0c4475180a51efe005c1888ea3014a1544399812d024621a408582432046507c3008a1b284e0bbc7aa826d0cae399445582770562210a085c01706223a8c052865d02463e9c169800481f70c44a4e881081eb1d5c0d740d784ee3f7a069c0eb0afd01ee075930280ef00347c7407588964a8a02ec3bb0952142c35981ac805f44ec017807a803b00041408f4f077600742f781831d460a041b38733035e1a0445580d11efa106c0fe81f5062a002c052405785023d3a01ec239197500de34c8b8d0cba3ef200ec0eb0e6600747528057006e00f40e281bd04aa1c3402e80a51fd250b424d839c80bb0a0439986970bf100f600e828b0e6603ac01b80f500ae3a94140913b02ce026c07d93c300ee01d424f938d09ae3fa415c80a506c60b2c0b640378cb2034c02e913a803b00dc140873301d6127c25280291fd217e4751801c806f0a0407583ad006e004c007916901ae4b8c399800f01a6061444f8367000e17e49258697223222ac052810b0446249a01bc037075a1ccc07592e301a6061408d803d0af23d0434b9117249602940be8125124d00f6399803725c6533201bc3ad006600f4052832b007a00cc01b84a88213219c80a40f58536118a069c70b0cb6034a074c02d083503460c288ab0561031e3948678817b2b1406140578712015c89e40998a0a51b4a328229099204ea03dc02d0381017e172868b222647dc04c847708fe335c05e80d10542155c0b4817701d650ac16a8409040e00b402f946b1d8601ec063816f0be60a04269834e818f1024075913b0509017e345911323ee026423b847f19ae02f4068805f14ce059202fc409005a47dc761868b2226026423b80bd0542155c774896101d618942af80c700be03a43948677109a203c87440e9954e23e401f91df1a25031e204802d23ee3b0c07588fb22260a84345855702ee081c04c847708fe335c05e80d10602067c77489610a9e171c02086f501d20d24142808701ea017c0638e99101a3c149518b5a81eb4cc402083b700bd03a607588fb0602067c16a81b7069a24f413a8bf081a30a842ab8ee902ee25842a7854d01d60c0447d948b03ba15a407681d9058e1d8c26d82751bde0e545468aa90a3e13d408440bd8c8a0266075868b19ae0c0404c854d0a9e066ca59939a8173067c103403f9b722a9a01bc323077500ae45d8244800f0004099821d007e00ac1c0803706ea3c8c05c82e7018a3dcc31d8bd1118a0db4758886d114202f43138275208614d4003886081730004099821d1d460e0401b83750dc216cc140842908fa3a3417c403f807e0004099403f817200ac751838106ea00fc23e828523262f442148efa807f0e0410e81271ee602e406880e9007e070c07a80b900560e040688127043a3dcc074803f038612dc75081931d623a8c79181d1029500fe3f6821d006e076409d85070a121b6c77682b107ce14a429788c705aa00fc24a85c281d30e041ba821d024e3dcc07481d900020d6449040e981720e040e180f5017200ac1c081c3096e3a84074852b006e09d40c68ced1fda08740938f7301a23a8c79194b302970004100839f077d03a6074818b006d03a605c838104ea0dd410e81271ee61fb475185290a5e1aa405e84310b3e12dc44081c3059208d405a84251b3d03463208036817316cc1ba80b7885201ce7518d9e80e30a64129403786ea0dfc01b80011d4600ac09980711a0a049c10e93f5045630740618f732166431c0688019006200cc21481c9126a0b1c77d861b07f64e6a01bc00106ea028c01b837f06ea3c8c06182811dd64eac8e5827503960eb482f807305d63abc39780b680e70a0477581cb03860dd40998207129100de1bf837501d207f40fa8203006e01cc06181d9057a) (q (ReplayFast.packedGroup 6 0x544f781010e5207140b14015802a28e48528aa4827f0db40394015802a04fc5664015802a0c9c55240158202265c8208a95002a2a92090c15306222a940e889ef044a048456681bb0202265c8208a9506ba0e420a9caa503a227bc0908acd03763c1440588470f5a054c0678101132e41040958a95094211941ae8ac3150e2e840ca909083a3048456681bb01a73c1440588470ee22a940a980cf0e4a04044cb9041152a11941ae8a870ca2304418b80d3034619d20e3cea3006106ee51c8aa502a6033c0908acd214a27bc09682d110161eb4423816706822a1a0b3c6510eaa0c5c7f182b50c4a0ce20a9d40d154904860908101154a0ddc1968063038a10a47518c7a824304844f7813f9e7a2a92090c0010202054c0908063038a10a4631412182a636d2080caa506de048455240bb801a08e444b409983d6409a018cd9f211e102404c81010176423c1978c2f006200b414082750bf60d6a080d08f020200b400b80330a7e3bec09f88508203102484740bb89de423a04cc2a1211d012625884350132121a01dc059002e00eca37822705063e2201dc0eb154a016400b82771db649341d780eb0b42071c53885bf0e56490494388071ff21f6ca6380ad0092008c0de81f300760402024c2771db60ebc39585a1038e490440387db298e016400b8a71043234640569333249a03ac206816710161fcc3e785bf250e3fe42b180bb06d20ee417e81bb075a144c1e78d3100920abc6b0410182022be20e3c05913cd06ee2df83af00b22aa44f38a7f10624af4067880b093e0bfa0d4c1bb0336071a069c317035101360268007287e13d402684df028e064c47e8aa8809b1e2426f84f7146e3e6435581d9009a19140e8404d8b6616844eb82190d5628e40268a2f25020774396863f01a6079c000869883cf168410c8a3925020774389865905f9077651c80cf120222bc188922914590136517897d1472275c026842900c6077424f89010b06322a0eec72b12fa16844eb8219250220344198835144e28d47eb8471146107667cc84f700b225f410d84a5019e1ca40ee85a103ce28e4517928124f220342de84a11066076451841e78b66077651b8f9900b2129435581dd0e5e08cc67341dd89ee28bc27b8a3909be28dc7cc805912fa129406786ab1202160c21481d10c4a444c924867283b328bc4be8901147210a48828471144d074637387311459073e188805d018b049c062411f823e31fa0e5c2c7018507268648f7510a903b60768359216506e61b681c28357164c0dc419d8e4e283a0c4c7010355044e0898016805f13bc017416f887e3cfa08ec001031103e639682da81c3172c7004033802e527c00b80590602175c47d8019006603e400b805911f60c040bb817302f6038413f82770bae0ba410388b11d4601cc1b685af15260d1c0b78d7f01b639240678671259103e600b817b1001038613f80f9023a175c889828104ee10240708017001e05dc45883c900e503e62d9801702f6017c08e84450b5e03ac47d805f023a175c42b93d301f24edc253863d0fb104762eb8017081200ce1a185ed02f60eec01985b300fb162c2c8807d07d63a8c0ce816f00be12e438586af099a22ac47b88950239067607580631d4601042c8807d07d617242d080eb1d2615ac0b9817702d20724203840b0bea0b74183853f05e2036c32b8193033a133c25380cf11522aec24387290c4a247c0f4821e8393172407593e680fb03ac03e858a82bb09246bf40cf82ba28ec0678acf03922a5c0e58acb0d420d543e941cb82ba28ec0e48a970302033c56783550e4a03ac8628998839300040e481cb13322a9c1af946e839729e40678acf02ba28ec44180a1159642b4035803e839340e455340cf954e072c4cc81c9019e2b2c0ae8a3b20723eea0e4c15d1476072455f84f3152e06040678acb042a3c7c404877503963e7c83b89f11e7a2a9a0e5cf21154d072654b80cf15962a9c790899902ba28ec44184f714f2236440392290ff60c6c0e58ac71ff63e141ea8ab916c24252067c0cf12c62a9a067caa702ba0724067837724ee0c444f880eb133228ec10a851d10161dc418d8a8920ca2aca0e4c37724ee0c444f885b301d6057451d82150d56194c2818abf1f3e07220e5c6ab0a061bf20aec15d154d072627990e703ce14720e2c9ef132e013455841c3884e01ca0dece9d10bd06e62ce8efa83672a2c7968a7c831709a421e40d1868601be27787330af20c0447d806309721a2c340806f0bde06bc72f88ab01a208442eb895a81a30ce40cf811280df1a042778063094623ec75185790e6601bc06885fd0b8a3d72068c6810af2062c0d988ab07da0ea41a7406f8b92034403741b7a7c609a415241098212008a0b0c0eb02c2066a074d2bd0b5222ba019c03301d106c6345805f0b0506b622b931b1ec636820cdc6d50dba034c0c686e5058a16c41fd819b0529034e0fd80d28337016467f8810831b063402c85b104f20a520c6d1311bde10a437286e10daa3dc20c5c5eb01e9062611c857c830f06e41b58aba82ff00e475d82030aa23fcc12388b50afa3f2a0bed1091ea505b60d7823282cf108c7d741658d221a04068414b835e1602015c02b01b5051e27184f51591041e08392c6827734046fe8e69191239b44708e7082134cb407dc1471aed039634580010296) (ReplayFast.packedGroup 6 0x186000806109de3edc871804d1d46016406081a101f20a1412f811d01e63e547038ca9064103e6172827303623f7a079c2f7285e09cc08e818700b503060cb83ba812b13bc9198039012a32ec13a853880c3000402acea309de438c21e8c0b1f6e016417b80551a064f0c030839b08fe12a498584e680c3438c02680eb0c0601642778fb72672148c404877517722dc421e8ea300c2095c00a81e509f21b140f6805b00ff0d8c5464061887a340c9e18ce502620ffc23c903f18fd0156075805921c613bc5dc8fb716e23a8c21e82f7009a19ac4a7815b0222043c321853707363ebc63f851108ce12cc63e8663288e10da026c04d00020652026c05501d61a5c06f801511d60164003933900c212ec2af8ea301e6168413b819b009a3ebc6b09273051a29c2026c04d1b45018606f80eb00c2154419440618e5a037c3208061000250c41dd8fe9015a106c2c88c2c80c3018400080c080c3037c02c872d0c8246149bd800700c10156000805480c309c403f405591d6037c75184ef01d6018400380c101b612ec19a80f30b420a040cd923312d2015402c933909de03ac1b09281101a20cc2f18faf045d03ce97881af0d5a1aac340872d271a09c446b914f05b20a12060c49f01be19040758fe9116a1cb401b80d7033203e2030c72d01be19041be81a9030a1aac07580f3041623ac75184ef000e22d497881090382018437781ad0502298c11780c080c3001c751805902c201820e0cea300b203ac19b8b071af906c603d88b8835706ac6e0825d18ad06ae12c82571925019606680648297016407593d7167104967058c6904b63622066c56d0ae2033a060cea300a902160668e5881032adc98940259d4a0092033cea30049014e029825704b2322a029cc6304b637fa01ac763056d009e0339081240500960298027004a020484a8035116a50647e14081804e014c012854f284215fa03cc18f249a0212029c025004e014ca0e8dee80a7009c0128175062249340404035804e00940ba8c7b024a01cc000828104fe37bc7e18cc104ae01e43f440258022009c0398025006a2c6492440359c8a009c039818f002a096c63d40259c8a009c039818f249a31ec69780db0a8a00549248025050209dc6608d5d01820aba013c073004e014c01a8e450022492400a825b04b20cd463d83d91bdd00d60398125004e00d41b6940d0b0500d600080530abe391c013807317e637bc01a8041002e074c4b18d2f036210f4724805f07a61f343e8884b01ca092c0678aa90cde1af41478a70806b014c05280271fe600d400689ed000a3cfc18185511bde049415f85350296026c0e081ce829706ac1d14053804e0004029814b0b5e05bc0c6c0330149052e0298001004e0494039836d24523812029c0011bde009c09280731c8a00c400882590aca2642013c001215e38ac09280731bde052c660818d18f6009c12b80c100a60b8c1698e13008a263ca4e922911b5014e039814b198231ec0608f0d1bde095c143812519e6072c029896d0ea608ac3c681cd12fa35740fb920304fe391a0c6c14b215e049403981cd031a00c41c541cd84ee06ac1358f5c829737bc0928073050209d40a581cd04b2063472241cd831a00449248014831b005c0c681fd03ea081a0c6c29d18ca4b447e2414b824a028c6f7827d1c2601cc13a8a43050231ec0e5825713ce25240628fcb1d5e319400a87050e1a1ac4924820d17822aea07bc98f187a2a6a06ec00121a1015665780550eca02940bf855100be006c6f78e850bde0eec0a584c70b32464c28882dd039a0a1202ac01b00aa37dc6f78e8502aa1e541dd8df90852102c02c933300c211e423380f71be245fc6f0837d0f2a144426381af0b05015600d818d03c5006e7e08def01ba276c02a801a81bb35f444e8fc10b22525c13b80eb00aa24dc90580dd044e2d0a02ac0331f81006e44e8def195e318400d8d7d01820eec6308df507fa101c6f582f700aa096c6be419f8602081c47d819e83b7167425e41d9945a0a9c4c041d182523aba0aac68b222606c40aa41cb98f6056c67941c5a0b6076a05cc9491d5d017e47381c501723a8c02f81ca8173071475180eb000e17cc3978001014a23ec180806302ee0df445e8fe50171072e17080a4838b3dfc0e1c5ef01e906ee6348697192506561668f0e826b04d419f415380664e720a7c0f5027904567bf8f3f0e6608f4433883e802300042fd80331d4617ec0088963014a111408a88930ab600c40a7843d00e5053e11d8073266237fc631825b153504562fd801112c6029422280eb022a00c49688750822b2a6c14089bd19624b449954011a76e005c000814f00220454613861722260e620a7c14f000217ec751827f006249dc5de8dee829f3a8c00b814f000202920a7d24d0ea2249c7f4841704d62adc0a78eb1057e4b54137863d272904860fe904c8203175c1a180e50b05034e2eb80a30e021c0c13e841d04ea42c408080010602218c069948b0362072a080cea30502175c020808701b6367c2148733089201d406740d38e0a1ccc0e184291279005655280d31472054c0808997002a27bc10b8121157a5054067819503762a1a0cac0d31472065418d8f3483770c5c8cd40d382a6005406989ee832b0dbc5524153954a2b34398837325ae033c1c98311159a001c51c8121157a)))) (q (q (ReplayFast.packedGroup 6 0x10ca0682ad0b06273c06d856f046201344d7949f10a625d2026c31b00860ab40789039136e48a4a4e89d1130605ac023c25f1e59010e4e68b39156203c481c8b2b02922d94000949d2082297201dc2811db1002e0338005800a0e5c002837d0002002a013c671019d002e0138005001603ac9e48ea30b063fe46fa4027800a002c02c83bb095e03ac2c1837527924ce47518d21102203545de92811da6033440682d31066009c3778085080e3dba013c00501be0dd475180eb0b42035c0b082370bc5002e0268005804e00ec02c8375000a010c4eb802721c6002c395804700f649047fe8809157620bc515404780b228f499c80eb16e2022c5134043800a010c01390e31551010e002802721c6002c1dd85a920522a3402185d51ff9010e01390e3000a01644f3800b14e216fc02a9286804f002c002837500b2033c01380dd267228b454d85a9268640a42db85bf151a3ff4538402781ba2aa2005c00501d60052002c3751d4613bc02c80eb000a0a1c76f933900162d6450a8a57125224ac22c8f051016201c3d687b10086009c592836304d2011490c82b5057608c417a8b0a804f3c14404877520523cb408281ed0b42097c0438419021e52b46308047004d010e76f805901d60c441b08d210cba02ec07d8a550e8e0ad49038b24801701441ba8059000a3b7c99c84ef0776175406b800b0abe15c403085db00862cf2030c1ab00c101460028edf06ea002c2ef857107762cf452685d520523ff458d400b80160eec07580051dbe180c1ba8059267240fc290880b0ee2286484a8fc9167a46ec08e8b0e8017002c1ba8059000a3b7c99c8051207e16a478986f90b6e3efc06b8ffd11e2381c03b8b1680a30dd402c80051dbe4ce4055903f0b523c4c37c85b71f7e3ff41518fdf023a061a005c0eb000a3b7c301837500b215bc005805106322774782880d106616a481485e1140e16dc7fe40518ade03a4005c56f000a3b7c143837500b22e0450c89311266296c9218093115e202c403853b0ee2211c3d880c70dee192c32685a3102a1edc41d86330c5a02f48078357011e02240d38865026900161ba800b000a014406e872b00b24ce481f852110162034423883300d201c41548aeb0ade03a2038c06900e2022c57540718ade031c37d822c80d32d6c0ce8aec80a30dd418890d1207e01641ba800b000a0c4486893390e561484406883300a20c645758b5b0552022a028c9f7033a285a002c051000a438c005837500b201a450c874f167901a602c933901150146028831106ea0164871933900163a8c2778a4115da27dc1898ad30cba01a456c934905761c1a034cf05101220bc3ba84f900d10016028831106ea0164871933900163a8c27780eb055207945dc8b71049e0c4c7828ad310121dd4417800515b201a61aa9029020a1a840c0848b03da3cac2d380870bd210643c840058cba0d8c15d84bf000a00ea028c37500b2438c005807100a2020427c84f316990146038837500b2438c99c800b0e5603ac290880d106601a45b88051087901a6005872b06ea016487193390a4220344198071010201445068b3d15c22ccc04a85bf017a3ec40da831f0cba069c0f5829680a31cac02c81a513ee01a40288162812b1cac02c93390a422034419880b0ee202540458ae0812b06944fb91bb15a501c602c90e3001601c427a8b3d14321d3c576408193ba29043a78a4c80e30dd402c90e32672002c39580eb0a42202c3b88081177201c421e408180161cac1ba805921c64ce4290880d106602044fb81a514190206005872b06ea016487193390a42202c3b8807115c2022c59e40718e9e04e424f8ae68017002c0f980eb0102438c301837500b24ce4038803b0a46202c3b888b503fe02548dd8b0a80e303ac59c400b810200ec04080eb1dca01ec0538f3f249a002c32e83bb0d2201c2053c0eb0152020487184ef0afe153c0848361014d02a604086970075029e04a80eb16b203ac585814b255d020606e80eb0b062dbc27780591a4202545ab8ff90296024c82e8c670102189408680a8812b01640758a14810300047028c6680ef13bc2b88051037501860008d8880ab157c01dc00100c200ec989867d1c3d00ee07590e309de3a8c03080db007601dc0268055077602b47b24077a73a2a6a01dc4ef01d6018406d801521c6013475180590102000404a80a700ee2d447ca85a90076369a053c04d21c613bc7db806101b60204000843d0076029a03bc65d0dc607fc03b8d76814f03ac06d801503ca1c8c02c93390a46201c3ed8b7109f20ebc75194c7080e16a48148a8d1cd6029a04ac0eb002a3a8c54d803b1bee35f42d481e48103018406d84ef1f6e438c026921904be09a41a5406180c248f47f4924d124e1d4424d831f25aa0202030c04d00c2025400084ef1d464e740798fb721c603040d08e07153603e46248d9504ba32a204ac4ef1d4601849ce8fb721c6013402c809520d6091412180390cba4bec3a38e071536283478882d3189208246544095809a018400084ef1d464e7407990e3022208fc2ac8ea3077602b404a874714aa0af44358f1101cd04462778ea3273a016433340f3a1c613bc7db80eb01e645842d08245048600e43a38b2c80c3013403080f3022203ac89488d682231c142c693e90aaa23b2079c0010156035c45c85d315f5) (q (ReplayFast.packedGroup 6 0x3ffc007801900162a6c4de8089141a388c001813300960bcc59e8ae10e4a028480e403b800e0c44030800b0102258c4de8a4d0a2a013466d808b100e129425187fb16662cd4228803b167a41042758b1b21f62cda01dc1c30c6a04f2003c03b252e001c0478a0c800f00ec94b800b137a086c54d800f0096001c59e8725203a002c4de8a9b00960262047c31d010100ee5f48a4d0a2a022401d8e99101a022c1fb83aa8117129494d8b328077017c526800b137a003c04688df013a02845708061001e022400589bd149a023404585c9212a217401d8b1a811700741928ca28113002c52689bd1536003c506804b1192283452680611d3220347829243167a2cec0e18e668103050c0179354800b0014214407d9d4635f203bcdb316262802036d1d300b500be2eb80eb13d60c04093821d01da00bc4ad8077010100be4f5821d01d6081c0c98409005a4f4c09380ed02d20c0400c85d90082004406d80071e9e01b47b080cf0e52017c01481470242040c03e85850236021c164802f0d46347c6fd8d51013e03f2040c15529160b1c19c407d802227ac0b4801901d6017c2e485f91d4601f41a2837b01a6039a03ec1771d4603ac2e4830127a6081c0cf88c7083613246d1407b830a2574265815080ef017c2e48077003a05d449e407780de01c202fc3bb00c100be751807101d64a5c026802f27a6102402f802d023100be0759297009a021c00c804127a610242eb805f005a00bc1dd80290226064c09081c503b6064406781470e52263c3518075814229c2038c01919d501a60c7805080c300440aa8ea3000201a400c936f00c2004403a807104ea42c2038c069002201840388075012e00644f6936f01d601dc061811501ca225c052948b022d01de00880190b9650641c7861080eb03ac89d9169081202947f985cb10e901c603480eb01450186008827d00c101a600880618032018403480011d4602949b7811480d702943088f3f0e664362034c061003250640ac40639d461842030c14d02ea3a8c00c8efb097201841678285229e0b0c433893d1d71018600b80191d463bec42880eb02aa030c19c836302ee081c264819e80bf4f4c0184059803217f202ac6a108e901365de9331062201540268fe903ae162a026c0eb137a086c1fb8b3b00aa148c4068e9910121f5c9988bbd153601342e4800f00b22934472804111f6129c0658075013a0284043841b15c2169475840598436023427b80c9013a106c1ea83f880ab4cc45de83f701d626f410d8311001e499c94f8b1b0a46203474c80550942433c02c8a4d011a00ec06480a115c10166968821d11ca041c0208fcf128d015694f8b1b24ce493401d8a4d02ea239201dc0eb137a410401d404d966203ac4de821b001e148c8538807008209447838fc715c2172c4a08eaf023a3b0a01bc12702f900662d9804d00b2172402a80190836080c02f85f50be600042d78279006e231c07f8c0707fe11fc5ff403784fe006402c800100be3a8c0268017014a2d8414085c900aa106c0fa81fd1cf217d42f981d500c233c401b8f6e80c30a0402c85c900aa006420d81f503fa0754026805f002e3a8c2fa80011dee17cc030903f1ecd01860079046809b016400085c900aa006420d80b501623f640198948803300cc02c805f0be60154751801902a6000417b80eb050209fc13b8e6124ee073c7e4903f0a963d9c12b8259200230940ec8a4080333a8c2c8805900be17cc2e480eb00021684007801902ba2e3434d8625009a09fc03081cf19e20c24514404d93222ad410d89928033016402f80011d4602942c885f50b9201540308fff12c64cc402681431d0e33fc77c823d1eb63e7477882bd047e15ec00c4061801e00046be405f80b201540008e2f00c2024402f807c80c3018402a81c680c3003c0394059806616bc02a800104ee3a8c05280590776423c2f585f102da15440b78a1b0e160c140e84059801e0eec039405580020154a168ea30319015601985c900aa00042f8816d1f86163c14981bd0ea2162a02ac00100aa49342c540558b9200041e1909507721d4400885f504090146018800e808712941d6400f80160004021806b0002010c0078ea306ca029201dc0511679003e4de800f00762ef40318a9b1d4628340258c608077010c21e873300760164008403b887a010c00785cb0af206bc07a8189167a00ec02e89bd0906293201dc043087a172c0d78579115603d400780630076127c0f083bb26de0a0465889bc80771ccc1d6850b0036007401d400f808610f42e58055029e010c02a8733087a003c31b8155114601666378178801f010c02a84a516661ccc21e85cb1f36465402c800f107e4b445c688950bae09b44a08c64801f1ccc7cd84a50946172c12380e11cf6003c63783ad056606bc45f88ab04ce111a02cc36526a9015602180590942051421e80510b96018402a838f26a9018621e804303160d8c94f8edb01c228cc5ee405986ca129c021843d00a2010c21e85cb025608ac4a4885d00ab26f45268b1b20822cf2028c5cb1efe04f2026c23b1b09010e7a48043009a26441558a7320720144071836f06363cd4521825f06410146a06949f008601340678727150226441558a7320722a3c1c189e91b66085c09b90b50c52502c05f810d1016201c3d688470e96059c0c08a2e809b) (ReplayFast.packedGroup 6 0x1aec06b8019005a00ec88193930e42007c98680eb039e020407f812501161b1436480930392096c06e842f18d500ae011802b006a035c3248074806b49dca1e80e88057027c91480bc803f007c0118035000249dc055401f800200b400f858b0069007e01c80350032007c0119393007a1cdc94b904f24ee51fc01581f105f6171400680d1264900f6009803f0e52007c007804f21d2202c3e792aa8073004c7bf40358026037c00f803500720ab44fc8105003e034c0208023006a005c01c801f055a27e4025804d01a60c6c232949d15ba0d543c54039806a004c06f80d3003e023c053803d015a0d0400f801301be023c01a80a7007a02b406980390083038c074403d8ade1dcc1269284807302c401a80a70432004c06f801f0632023c2b7872901a618ac27c880b100e03f435287b10dee193c05680a90636119476980c9056a06041aa833a806b527c069401f8182008c00980cf14e200d4a4f80f92486201c3d8801f13a60c6c0718465072652741c880f501f61c0c51381f30d4206041aa90850675007e921880b108e1eb43948317026e1d5400f81a30c5100d6000927680470dbc01c8023006a0df4084402380460dbc1bd8a2c80730dbc011807e806b4104011836f0179008e1b7837b06c60df40118035148204248208ad8806b02ac011c37d06c60dec00982a70212043405a80890e4200d406e864f0046201c10a80ed10a900d61bd810d054e0df408480350186041c00980890e4218ac4058001059e1a947698098806b004c153808906fa04241b180b506f604341a984a101ce015442d880f0c3d008e35083870f62206c146903480270104009940d01a5004e0008023002618dc43682488047004c035870d004619f401a83d711d100d60208023212a01ac06d870d054607d41d787011dee005454e80bd2136303a011c06b0026010401c802308f62e5c03840238072008c020807a8047004c011836305aa0112011c043002601ac01180390c261c3401a923b0079010e03580130d6623a42ad803da226014201cc0131f9209b402383c111d1008e0358be4802701ac009804109460f0c0118171215d008e0208042802701ac45c8023002600f40af806b0072005c02980478082001201ec8b9171a39fc1368bfe807350345468039008d004e01e801316ed011ea068041145a01ac0ca8101008e01a4752806b002e065445c8b8d00823f2475780b300d2107c89891dd0276293c5334039804601ac45c80391f923abc057803d0ea23a8c1dd80508073008c00b8041281a01ac0ca810104d60a6408e875100de3f6c0968039066e0bbc0078ea309e23d9a037c041004604743a8827500d652ec898806e80470104a06806b032a040406d88b9171a06dc54686a107060a8c1018023013a0a7c12f80d504ea09cc5e980f1157628b40d981370245010e2518043078601c603d805080df0014028406b808222d4020909500f60392020c0190e660d9c030801d00e2070c2f7806f00d600043408ea3035e0294455804080d7018400e80710bde055403781c300320d9c39986970d023a8c0d7806b014a22ac1118f3f050a0c0c78840c381160a9c4fb40419d4605542f78019008204a47e5826b04e6030c158884308f20444287404184460c3201bc041145a02f410d8a9b01ee049c10e8f5312924fcc0a0814514fe2a84298900b10162a743f98369075e0f2c08c8015022e01842e48a9f25ea106c148801d0e660eb45518037014a0f8c98a8262823302f42ec8c0514e200148574117945a010407b8117062208aa08bc0bd15361c9402080f709422a84874880b0fe6086c25288e5019e0da41e591e6822703447f9410f85be3a940878691097202942fe870d0b960452088c17f037d043e25c8ea50bcd02de7f4809100bd01a67e4841f00d1002e00580b681ef002c07b4079801601e2086c00b03b1012600580488053002c014410980160e92083c00b0425041600582888207002c1c64101801629a2051c00b014503fe0058e2281fb002c77340fb80160c3a07cc00b0c1d03d60058a7a81e7002c46d40f1801625aa076c00b06a103ae005936c81d3002c4d540e7801612d2070c00b1351037e005826481bb002c20240d78016201206ac00b0661034e005836c81a3002c89d409b8016026a065c00b12ed0326005899e818f002c43c40c18016262205fc00b12f902f6005898e8177002c4dc40b5801626d2058c00b12fd02b6005899c8157002c4d040a980162692053c00b12dd027e005899a8133002c4d640978016261204ac00b1361023e00589a68117002c4b940898016272203dc00b084901d600589ca80d33b6c02840338b9251fa016c017081200b427788fb006601ec0bd85d7011201a401789631d86036c4af84491536339c38f84ef0082087c03a837080d3314c03d808b0bae13bc1b69095084e3a8c034408b89de02da044c409005a13bc019807b02f6175c6298f4f01120a8c214813e811322e431b8d27110206e203dc17702f605cc2eb81751d46256c03d8089005e040203dc4ef040e05542c18581005e171c2a680610bee136c045807b0d5a067a045c54d0b8e05542fb84db00f60d1c3b183630185022620485d709de039489d80d0809b3a8c636403b80021992010c65b004100ae00c93930055001e00c844880072fa400383110076))) (q (ReplayFast.packedGroup 5 0x3a8c2a88001005a17247f9800d0017059430840079d46017c2e4803700221cdc399800b0002001c007800301dd001e02f840b0e5e1cdc000802d014a00942e4801500320bdc7308c0b273a01b40038fcb10ba073c48c8497157603ac8008cf106f2095c04680128017017c008840b001609cc7e5400b9d46000401680a5004a006c0058007003a1ccc015939d01dd007602f85c9006d002e00087370046002c00e402580be101c008401b800200b4751801b1d46017c016801500320184203891900be00cc54d401b802a006400d8ff6803f42bc11d924b086a01243058f6b0942136200ecfbd1fde090200bc01500320f1a00ac0150882026c00a8001005d00560008015003a1ccc02c80170e1a172c08a858a802f015c00ac015002e001c03e4017803e009200ac03f1d460294012801509423fa402f80290306005a01fcea30022009400a80a5094202da012cea3014a3dfc0128007032e017a015d39d0005009675180a5004a09d44934025a73a000c03b8d7c802b12c400f82ed1ed6009475180a50226007c1768ea3014a49347b58025002a4e74068800304810096040821d04c2162a00fc5cb04ea028c05c40178136007c02e4015800e172c8f1809b000e172c8f1801f0961004e615804d18fa1064015400b807e004c1b790fd00c2160c9148ea30016009400b8041002a010c0328e728087018400a80170b06305c0858cf31bde03346bc402597d20014012404180a601ca01fcbe90009006e08f825d0035004e0098072807b00640874033803200ca01dc019283100de00c85f8806b0064379403180324dba015c53b1e89007e09389208017006413b8ea3003e002a011c01903bd007e0038fc90026003c2c18edb00f600c2003c001003e001c15380230556005493b802b0c922aa40078019005a00d47518036806b00b4751801f000e0a9c01182ab002a49dc01580350c922aa40078019002601e40528c0b00b6090c3648f6908ee3d9a01ac01f000e0a9c1558015003200ac0118bd1003e001c15382ab002a008c93b8035155100de03c80d8806b007c00382a700460aac00a9277003200ac8819393261a2a3400980cf014200b48208a2d006e03140e7926518d2013425780870d8a10bc659402b802600aa003c013000e00ae0168062800f008c0098007019e038493b8088800f00ac35d801f004600d40638007017a00541c9949d21fa0e443818701017e03e40f9862b025e201c08187b1261a0c2c07d80f3056a43c201ac02b0e42007c01182a9006a49dca4e90fd012e03c400b80cb0c5600ec40583550d4a02ec2328094806b007c01a809907a2003a01ac0230056) (q (ReplayFast.packedGroup 2 0x29400580610abe09741dd8b6100060f2c00b80091fd2055c01080268017001c00c8015005a3a8c7414007805a00042c5805f0016101c9268035000e00f43a88fe91d4610440aa8001005a17247e5906f006200ec00f91928017017c000800701223a8c2058551005a17240068fcb0106002a006c00700be) (ReplayFast.packedGroup 1 0x67000a00040038003002a00645a24003805a001c00a80191d4602940018085007221ba001c015000e00647518843005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35998 : (runProg 6 (evenMask 217) (s35998,get4 s35998 0) p35998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h40 h48 h82 h86 h88 h90 h100 h102 h108 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4981 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,(R Z6560 u34 34),Z1990,Z1990⟩,⟨(R Z2911 u88 88),(R Z7671 u40 40),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4004,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5237 u84 84) u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2179,(R Z6845 u34 34),Z2179,Z2179⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z446 65),Z4444,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5597,Z1376,Z1376⟩,⟨(R u38 Z2368 38),(R Z7154 u40 40),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z621 15),(R Z4757 u32 32),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),Z6060,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R Z7505 u40 40) u88 88),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u79 Z787 79),Z5054,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6720,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),(R Z7715 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4084 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R (R Z5262 u32 32) u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2272 108),(R Z6936 u34 34),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z489,(R Z4524 u32 32),Z489,Z489⟩,⟨Z1426,(R Z5657 u32 32),Z1426,Z1426⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7340,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,(R u63 Z3265 63)⟩,⟨⟨Z671,(R Z4802 u32 32),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6256 u34 34),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R (R Z7525 u34 34) u88 88),Z2753,Z2753⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5091 u32 32),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2115,(R Z6779 u88 88),Z2115,Z2115⟩,⟨(R u90 Z3004 90),(R (R Z7748 u34 34) u40 40),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z365,Z4172,Z365,Z365⟩,⟨(R u90 Z1267 90),(R Z5297 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2326,(R (R Z6994 u34 34) u40 40),Z2326,Z2326⟩,Z3190⟩,⟨⟨(R u79 Z543 79),Z4624,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R Z5729 u32 32),Z1478,Z1478⟩,⟨(R u49 Z2596 49),Z7396,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3320⟩,⟨⟨Z705,(R Z4852 u32 32),Z705,Z705⟩,⟨(R Z1812 u100 100),(R Z6388 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2821 63),(R Z7564 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3881,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z1044 u22 22),(R Z5156 u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z6819 u34 34),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3057 127),(R Z7797 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4252 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5454 u32 32) u100 100),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u48 Z2349 48),(R Z7108 u34 34),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3220⟩,⟨⟨(R Z590 u44 44),Z4704,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1530,(R Z5772 u100 100),Z1530,Z1530⟩,⟨Z2652,(R Z7449 u34 34),Z2652,Z2652⟩,Z3376⟩,⟨⟨(R u15 Z726 15),Z4919,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z6504,Z1911,Z1911⟩,⟨(R Z2880 u40 40),(R Z7633 u34 34),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u79 Z754 79),(R Z4992 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2006,(R Z6566 u34 34),Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z7684,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4024,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1130,(R Z5245 u84 84),Z1130,Z1130⟩,⟨Z2189,(R Z6865 u40 40),Z2189,Z2189⟩,(R u108 Z3109 108)⟩,⟨⟨(R u65 Z452 65),Z4464,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z5602 u32 32),Z1389,Z1389⟩,⟨Z2393,(R Z7308 u88 88),Z2393,Z2393⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z633 15),(R Z4769 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6080,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7510 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z810 u112 112),(R Z5060 u84 84),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6737,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2976,(R Z7733 u34 34),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z331 79),Z4104,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1189,(R (R Z5267 u32 32) u84 84),Z1189,Z1189⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6955 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,(R u127 Z3152 127)⟩,⟨⟨Z498,(R Z4541 u32 32),Z498,Z498⟩,⟨(R u90 Z1433 90),(R Z5662 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2530 113),Z7349,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z683,Z4811,Z683,Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6306,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2767 38),(R (R Z7530 u34 34) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3561⟩⟩,⟨⟨⟨Z150,Z3861,Z150,Z150⟩,⟨(R Z969 u81 81),Z5120,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2125,(R Z6795 u88 88),Z2125,Z2125⟩,⟨Z3018,(R (R Z7753 u34 34) u40 40),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u40 40),(R Z4196 u84 84),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5306 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2330,(R Z6999 u34 34),Z2330,Z2330⟩,Z3197⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5735 u32 32),Z1493,Z1493⟩,⟨(R u49 Z2610 49),(R Z7407 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3325⟩,⟨⟨Z711,(R Z4857 u32 32),Z711,Z711⟩,⟨Z1817,Z6402,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z7588 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3914,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1051 86),Z5190,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2164 108),Z6827,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3068,(R Z7819 u40 40),Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4332 u100 100),Z406,Z406⟩,⟨(R u90 Z1337 90),(R Z5461 u32 32),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2353 38),Z7122,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3225⟩,⟨⟨(R u108 Z600 108),Z4732,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u86 Z1534 86),Z5850,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2661,(R Z7471 u40 40),Z2661,Z2661⟩,Z3415⟩,⟨⟨(R u15 Z732 15),(R (R Z4927 u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),Z6532,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2885 u40 40),Z7642,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z5005 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,Z6618,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7689 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4044,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1142,(R Z5251 u84 84),Z1142,Z1142⟩,⟨(R (R Z2214 u44 44) u47 47),Z6880,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u108 Z3114 108)⟩,⟨⟨Z472,Z4484,Z472,Z472⟩,⟨Z1394,(R Z5611 u100 100),Z1394,Z1394⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7313 u40 40) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4774 u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1653 u88 88),Z6100,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2732 113),(R Z7516 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨Z2095,(R Z6765 u88 88),Z2095,Z2095⟩,⟨(R Z2989 u26 26),(R Z7739 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4124 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),(R (R Z5274 u84 84) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6975 u40 40),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,(R u127 Z3163 127)⟩,⟨⟨Z512,(R Z4549 u32 32),Z512,Z512⟩,⟨Z1447,(R (R Z5709 u32 32) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2535 113),(R Z7358 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z691,Z4835,Z691,Z691⟩,⟨Z1770,Z6346,Z1770,Z1770⟩,⟨(R u86 Z2788 86),(R (R Z7549 u40 40) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z978,(R Z5141 u32 32),Z978,Z978⟩,⟨Z2133,(R Z6800 u88 88),Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R Z7758 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z383,(R (R Z4213 u84 84) u100 100),Z383,Z383⟩,⟨(R u90 Z1321 90),Z5431,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2340,(R Z7058 u34 34),Z2340,Z2340⟩,Z3208⟩,⟨⟨Z562,Z4664,Z562,Z562⟩,⟨Z1497,(R Z5742 u32 32),Z1497,Z1497⟩,⟨(R u113 Z2624 113),Z7430,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3341⟩,⟨⟨Z716,(R Z4867 u100 100),Z716,Z716⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6454 u34 34),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z7593 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3950,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1075 u81 81),(R (R Z5211 u32 32) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2169,Z6835,Z2169,Z2169⟩,⟨Z3086,(R Z7829 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R Z5471 u100 100),Z1345,Z1345⟩,⟨(R u48 Z2360 48),(R Z7129 u34 34),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3229⟩,⟨⟨Z605,Z4738,Z605,Z605⟩,⟨(R u90 Z1538 90),(R Z5974 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2666,(R Z7490 u88 88),Z2666,Z2666⟩,Z3434⟩,⟨⟨(R u79 Z742 79),(R Z4935 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1933 38),(R Z6540 u34 34),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2896,(R Z7646 u34 34),Z2896,Z2896⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3769,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5011 u32 32),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2028,Z6696,Z2028,Z2028⟩,⟨(R u113 Z2952 113),(R Z7694 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4064,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1167,(R Z5257 u84 84),Z1167,Z1167⟩,⟨(R u108 Z2223 108),(R Z6891 u34 34),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3119⟩,⟨⟨(R Z484 u26 26),Z4504,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1414,Z5652,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7332,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z658 79),(R Z4782 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z6140,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2743 113),(R Z7521 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5070 u84 84),Z960,Z960⟩,⟨Z2109,Z6775,Z2109,Z2109⟩,⟨Z2997,(R Z7744 u34 34),Z2997,Z2997⟩⟩,⟨⟨Z349,(R Z4148 u32 32),Z349,Z349⟩,⟨(R Z1260 u26 26),(R Z5290 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2313,Z6988,Z2313,Z2313⟩,Z3175⟩,⟨⟨(R u15 Z519 15),(R Z4572 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,(R (R Z5714 u32 32) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z7379 u40 40),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R Z3316 u112 112)⟩,⟨⟨Z696,Z4846,Z696,Z696⟩,⟨Z1808,(R (R Z6362 u34 34) u88 88),Z1808,Z1808⟩,⟨(R u63 Z2808 63),(R Z7556 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3601⟩⟩,⟨⟨⟨Z172,Z3876,Z172,Z172⟩,⟨Z988,(R Z5146 u32 32),Z988,Z988⟩,⟨Z2142,(R Z6805 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z7766 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z394,(R Z4232 u84 84),Z394,Z394⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5443 u32 32),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2344,(R (R Z7085 u34 34) u88 88),Z2344,Z2344⟩,Z3213⟩,⟨⟨Z576,Z4684,Z576,Z576⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5751 u32 32),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),(R Z7444 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3357⟩,⟨⟨Z720,Z4908,Z720,Z720⟩,⟨(R u38 Z1874 38),Z6482,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2859,Z7620,Z2859,Z2859⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3983 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1110 86),(R Z5220 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2175 108),(R Z6840 u34 34),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z434 65),Z4424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5506,Z1366,Z1366⟩,⟨(R u48 Z2364 48),(R Z7134 u34 34),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u108 Z610 108),Z4749,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1542,Z6014,Z1542,Z1542⟩,⟨Z2678,(R Z7500 u88 88),Z2678,Z2678⟩,Z3458⟩,⟨⟨(R u79 Z746 79),Z4963,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R Z6548 u34 34),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨(R Z2907 u88 88),(R Z7651 u34 34),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4988,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6561 u34 34),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2912,(R Z7672 u40 40),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R Z4008 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),(R Z5240 u84 84),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2180,(R Z6846 u34 34),Z2180,Z2180⟩,Z3106⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5598 u32 32) u100 100),Z1381,Z1381⟩,⟨Z2380,Z7159,Z2380,Z2380⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z622 15),(R Z4758 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6061 u34 34),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z7506 u88 88),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z789 79),Z5055,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6721 u34 34),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2961,(R Z7716 u40 40),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),Z4092,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z5263 u32 32) u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2278 108),(R Z6947 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u90 Z491 90),(R Z4528 u32 32),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1427,(R Z5658 u32 32),Z1427,Z1427⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z7343 u34 34),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,(R u63 Z3266 63)⟩,⟨⟨Z676,(R Z4803 u100 100),Z676,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6294 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2756 38),(R (R Z7527 u34 34) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3557⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,⟨(R (R Z965 u81 81) u84 84),Z5095,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2116,(R Z6783 u34 34),Z2116,Z2116⟩,⟨(R u90 Z3007 90),(R (R Z7750 u34 34) u40 40),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z370,Z4180,Z370,Z370⟩,⟨(R u90 Z1268 90),(R Z5300 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,(R Z6995 u34 34),Z2327,Z2327⟩,Z3194⟩,⟨⟨(R u79 Z544 79),Z4628,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,(R Z5730 u32 32),Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z7399 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3321⟩,⟨⟨Z706,(R Z4853 u32 32),Z706,Z706⟩,⟨(R Z1813 u100 100),(R Z6390 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7566 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3885,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R Z1045 u22 22),Z5173,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6822 u40 40),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3061 127),(R Z7799 u40 40),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4320,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5456 u32 32),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u48 (R u38 Z2350 38) 48),(R Z7118 u34 34),(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,Z3222⟩,⟨⟨(R Z591 u44 44),Z4708,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5781 u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2653,(R Z7450 u34 34),Z2653,Z2653⟩,Z3395⟩,⟨⟨(R u15 Z727 15),(R Z4922 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z6518,Z1912,Z1912⟩,⟨(R Z2882 u40 40),Z7639,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z5001,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2007,(R Z6568 u34 34),Z2007,Z2007⟩,⟨(R u49 Z2926 49),Z7685,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z258,Z4028,Z258,Z258⟩,⟨Z1132,(R Z5246 u84 84),Z1132,Z1132⟩,⟨Z2203,(R Z6866 u40 40),Z2203,Z2203⟩,(R u108 Z3111 108)⟩,⟨⟨Z455,Z4468,Z455,Z455⟩,⟨Z1390,(R Z5605 u32 32),Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7309 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z634 15),(R Z4771 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6088,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7511 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z6738 u34 34),Z2083,Z2083⟩,⟨Z2977,(R (R Z7734 u34 34) u40 40),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z4112,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1192,(R (R Z5269 u84 84) u100 100),Z1192,Z1192⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6961 u34 34),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u90 Z501 90),(R Z4543 u32 32),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1436 90),(R Z5669 u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2531 113),Z7350,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z688,Z4812,Z688,Z688⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R Z6310 u34 34),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R Z2775 u22 22),(R (R Z7532 u40 40) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3572⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨Z975,Z5125,Z975,Z975⟩,⟨Z2128,(R (R Z6796 u34 34) u88 88),Z2128,Z2128⟩,⟨(R u63 Z3019 63),(R Z7755 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4204 u84 84),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1317 90),(R Z5310 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2331,(R Z7000 u34 34),Z2331,Z2331⟩,Z3198⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5736 u32 32),Z1494,Z1494⟩,⟨(R u113 Z2621 113),(R Z7410 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3327⟩,⟨⟨Z712,(R Z4858 u32 32),Z712,Z712⟩,⟨Z1828,(R Z6410 u34 34),Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R Z7589 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3922,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u86 Z1052 86),Z5192,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2165 108),Z6828,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3071,(R Z7820 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),Z4340,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R Z5462 u32 32),Z1341,Z1341⟩,⟨Z2355,Z7124,Z2355,Z2355⟩,Z3226⟩,⟨⟨(R u108 Z601 108),Z4733,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u86 Z1535 86),Z5867,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2663,Z7484,Z2663,Z2663⟩,Z3417⟩,⟨⟨(R u15 Z735 15),(R Z4929 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R Z6534 u34 34),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2886,(R Z7643 u34 34),Z2886,Z2886⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z5006 u32 32),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2024,Z6622,Z2024,Z2024⟩,⟨(R u113 Z2943 113),(R (R Z7690 u34 34) u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,Z4048,Z275,Z275⟩,⟨Z1148,(R Z5253 u84 84),Z1148,Z1148⟩,⟨(R u108 Z2217 108),Z6881,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3115⟩,⟨⟨(R Z480 u26 26),Z4488,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1402,(R Z5615 u100 100),Z1402,Z1402⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7316 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z648 79),(R Z4776 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1654 u88 88),Z6125,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2733 113),(R Z7518 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R Z5066 u84 84),Z922,Z922⟩,⟨Z2096,Z6767,Z2096,Z2096⟩,⟨(R Z2990 u26 26),(R Z7740 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5275 u84 84) u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2295,Z6981,Z2295,Z2295⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z513 15),(R Z4551 u32 32),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,(R (R Z5710 u32 32) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z7359 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z693,Z4836,Z693,Z693⟩,⟨Z1788,(R Z6350 u88 88),Z1788,Z1788⟩,⟨(R u86 Z2794 86),(R (R Z7550 u40 40) u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3595⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨Z979,(R Z5142 u32 32),Z979,Z979⟩,⟨Z2134,(R Z6802 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3031 63),(R Z7763 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z386,(R (R Z4215 u84 84) u100 100),Z386,Z386⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5432 u32 32),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2341,(R Z7072 u34 34),Z2341,Z2341⟩,Z3209⟩,⟨⟨Z565,Z4668,Z565,Z565⟩,⟨Z1500,(R Z5745 u32 32),Z1500,Z1500⟩,⟨(R u113 Z2632 113),(R Z7434 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3351⟩,⟨⟨Z717,Z4901,Z717,Z717⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R Z6456 u34 34),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z7594 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3966,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5212 u84 84) u100 100),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2171,Z6836,Z2171,Z2171⟩,⟨(R Z3092 u44 44),(R Z7830 u40 40),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4360,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,Z5491,Z1355,Z1355⟩,⟨(R u48 Z2361 48),(R (R Z7130 u34 34) u40 40),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u108 Z606 108),(R Z4740 u32 32),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 Z1539 90),Z5982,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2667,(R (R Z7491 u34 34) u88 88),Z2667,Z2667⟩,Z3437⟩,⟨⟨(R u79 Z743 79),(R Z4936 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1934 38),(R (R Z6541 u34 34) u40 40),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2897,(R Z7648 u34 34),Z2897,Z2897⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3771,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5019 u100 100),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2029,Z6700,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z7695 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4072,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1168,(R (R (R Z5258 u32 32) u84 84) u100 100),Z1168,Z1168⟩,⟨(R u108 Z2224 108),Z6898,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3124⟩,⟨⟨(R Z485 u26 26),Z4508,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5653 u32 32) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z7333 u34 34),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z659 79),(R Z4783 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z6156,Z1659,Z1659⟩,⟨(R u113 Z2744 113),(R (R Z7522 u34 34) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R Z5071 u84 84),Z961,Z961⟩,⟨Z2110,Z6776,Z2110,Z2110⟩,⟨(R u90 Z2998 90),(R Z7745 u34 34),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,⟨(R u90 Z1262 90),(R Z5293 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2315,Z6989,Z2315,Z2315⟩,Z3177⟩,⟨⟨(R u15 Z524 15),(R Z4580 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R (R Z5715 u32 32) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R Z7380 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3317⟩,⟨⟨Z697,Z4848,Z697,Z697⟩,⟨Z1809,(R (R Z6364 u34 34) u88 88),Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z7561 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3878,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z989,(R Z5147 u32 32),Z989,Z989⟩,⟨Z2143,(R Z6808 u34 34),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z7767 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z397,(R Z4236 u84 84),Z397,Z397⟩,⟨(R u90 Z1326 90),(R Z5444 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2345,(R Z7091 u88 88),Z2345,Z2345⟩,Z3215⟩,⟨⟨Z579,Z4688,Z579,Z579⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5752 u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2636 113),(R Z7445 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3359⟩,⟨⟨Z721,Z4909,Z721,Z721⟩,⟨(R u38 Z1879 38),Z6490,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2860,Z7627,Z2860,Z2860⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3984 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),(R Z5221 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2176 108),(R (R Z6841 u34 34) u40 40),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u65 Z437 65),(R Z4428 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,Z5507,Z1369,Z1369⟩,⟨(R u38 Z2365 38),(R Z7135 u34 34),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u108 Z611 108),Z4750,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6032,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7501 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3460⟩,⟨⟨(R u79 Z747 79),Z4964,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R Z6553 u34 34),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R Z2908 u88 88),Z7656,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z4990,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6562 u34 34),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2914 49),Z7682,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z244,(R Z4012 u100 100),Z244,Z244⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5241 u84 84),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2181,(R Z6847 u34 34),Z2181,Z2181⟩,(R u108 Z3107 108)⟩,⟨⟨(R u65 Z449 65),Z4452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z5600 u32 32),Z1382,Z1382⟩,⟨Z2381,Z7167,Z2381,Z2381⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z630 15),Z4765,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6062 u34 34),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R Z7508 u88 88),Z2700,Z2700⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),Z5056,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6727,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2965,Z7727,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z4096,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,(R (R Z5265 u32 32) u84 84),Z1181,Z1181⟩,⟨(R u108 Z2284 108),(R Z6948 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u90 Z495 90),(R Z4532 u32 32),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1430,(R Z5660 u32 32),Z1430,Z1430⟩,⟨(R u49 Z2515 49),Z7344,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z677,Z4807,Z677,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),(R (R Z7528 u34 34) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3559⟩⟩,⟨⟨⟨Z148,Z3858,Z148,Z148⟩,⟨(R (R Z966 u81 81) u84 84),Z5099,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2121,(R Z6793 u88 88),Z2121,Z2121⟩,⟨(R u90 Z3010 90),(R (R Z7751 u34 34) u40 40),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z375 u40 40),Z4184,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1277,(R Z5301 u84 84),Z1277,Z1277⟩,⟨Z2328,(R Z6997 u34 34),Z2328,Z2328⟩,Z3195⟩,⟨⟨(R u79 Z545 79),Z4632,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1491,(R Z5731 u32 32),Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R (R Z7401 u34 34) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3323⟩,⟨⟨Z708,(R Z4854 u32 32),Z708,Z708⟩,⟨(R Z1814 u100 100),(R Z6396 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7568 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3644⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R Z1046 u22 22),Z5177,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6825,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3062 127),(R Z7800 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4324,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5457 u32 32),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u48 Z2351 48),Z7119,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3223⟩,⟨⟨Z593,Z4724,Z593,Z593⟩,⟨(R u90 Z1532 90),(R Z5787 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2657,(R Z7451 u34 34),Z2657,Z2657⟩,Z3399⟩,⟨⟨(R u15 Z728 15),(R Z4925 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u102 102),Z6520,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2883 u40 40),Z7640,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R (R Z5002 u32 32) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2009,Z6586,Z2009,Z2009⟩,⟨(R u49 Z2930 49),Z7687,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4032,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1133,(R (R Z5247 u32 32) u84 84),Z1133,Z1133⟩,⟨Z2204,Z6878,Z2204,Z2204⟩,Z3112⟩,⟨⟨Z459,(R Z4472 u32 32),Z459,Z459⟩,⟨Z1392,(R Z5606 u32 32),Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7310 u34 34) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z645 79),(R Z4772 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6090,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7512 u34 34) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5062 u32 32) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,Z6744,Z2084,Z2084⟩,⟨Z2982,(R Z7735 u34 34),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z335 79),Z4116,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1201,(R (R Z5270 u84 84) u100 100),Z1201,Z1201⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6971,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u90 Z504 90),(R Z4544 u32 32),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1439,(R Z5670 u100 100),Z1439,Z1439⟩,⟨(R u113 Z2532 113),(R Z7353 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z689,(R Z4827 u32 32),Z689,Z689⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z6312 u34 34),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2781,(R Z7545 u88 88),Z2781,Z2781⟩,Z3575⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨Z976,(R (R Z5138 u32 32) u100 100),Z976,Z976⟩,⟨Z2130,(R Z6798 u88 88),Z2130,Z2130⟩,⟨(R u63 Z3023 63),(R Z7756 u34 34),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4208 u84 84),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u90 Z1318 90),(R Z5311 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2338,(R Z7018 u40 40),Z2338,Z2338⟩,Z3200⟩,⟨⟨(R u79 Z556 79),Z4652,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z5737 u32 32),Z1495,Z1495⟩,⟨(R u113 Z2622 113),(R Z7413 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3328⟩,⟨⟨Z713,(R Z4865 u100 100),Z713,Z713⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R Z6412 u34 34),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R (R Z7590 u34 34) u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3930 u32 32),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1053 86),(R Z5209 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2166 108),(R Z6829 u34 34),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3073,(R Z7827 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),Z4344,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,(R Z5463 u32 32),Z1343,Z1343⟩,⟨(R u38 Z2356 38),Z7125,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3227⟩,⟨⟨Z602,(R Z4734 u84 84),Z602,Z602⟩,⟨Z1536,Z5868,Z1536,Z1536⟩,⟨Z2664,Z7485,Z2664,Z2664⟩,Z3418⟩,⟨⟨(R u15 Z736 15),(R Z4931 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1923,(R Z6536 u34 34),Z1923,Z1923⟩,⟨Z2888,(R Z7644 u34 34),Z2888,Z2888⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5009 u32 32),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2025,Z6628,Z2025,Z2025⟩,⟨(R u113 Z2946 113),(R Z7691 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4052,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1153,(R Z5255 u84 84),Z1153,Z1153⟩,⟨(R u108 Z2218 108),Z6882,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R Z482 u26 26),Z4492,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1403,Z5625,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7317 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z656 79),(R Z4777 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1655,(R Z6130 u34 34),Z1655,Z1655⟩,⟨(R u113 Z2738 113),(R Z7519 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z940,(R Z5067 u84 84),Z940,Z940⟩,⟨Z2107,Z6768,Z2107,Z2107⟩,⟨Z2992,(R (R Z7741 u34 34) u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),Z4140,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R (R Z5276 u84 84) u100 100),Z1235,Z1235⟩,⟨Z2300,(R Z6982 u34 34),Z2300,Z2300⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z517 15),(R Z4552 u32 32),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1453,(R (R Z5711 u32 32) u100 100),Z1453,Z1453⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7360 u34 34),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,(R u127 Z3297 127)⟩,⟨⟨Z694,(R Z4838 u32 32),Z694,Z694⟩,⟨Z1789,(R Z6354 u88 88),Z1789,Z1789⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z7551 u40 40) u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3596⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z980,(R Z5143 u32 32),Z980,Z980⟩,⟨Z2135,(R Z6803 u88 88),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7764 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,(R Z4224 u84 84),Z390,Z390⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5440,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2342,Z7078,Z2342,Z2342⟩,Z3211⟩,⟨⟨Z567,Z4672,Z567,Z567⟩,⟨Z1510,(R Z5746 u32 32),Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z7436,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3352⟩,⟨⟨Z718,Z4902,Z718,Z718⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z7595 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5215 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u108 Z2173 108),Z6838,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3094 u44 44),Z7849,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4364,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1362,Z5492,Z1362,Z1362⟩,⟨(R u48 (R u38 Z2362 38) 48),(R Z7131 u34 34),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u108 Z607 108),(R Z4741 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u86 Z1540 86),(R Z5990 u34 34),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2670,(R (R Z7494 u40 40) u88 88),Z2670,Z2670⟩,Z3452⟩,⟨⟨(R u79 Z744 79),Z4953,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1944 38),(R (R Z6542 u34 34) u40 40),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2899,(R Z7649 u34 34),Z2899,Z2899⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R Z5020 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2066,Z6712,Z2066,Z2066⟩,⟨(R u113 Z2955 113),(R Z7696 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,⟨(R Z1176 u88 88),(R (R Z5260 u32 32) u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,Z6899,Z2241,Z2241⟩,(R u63 Z3126 63)⟩,⟨⟨Z486,Z4512,Z486,Z486⟩,⟨(R u90 Z1423 90),(R Z5655 u32 32),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z7336 u40 40),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z660 79),Z4800,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7523 u34 34) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,(R Z5072 u84 84),Z962,Z962⟩,⟨Z2112,Z6777,Z2112,Z2112⟩,⟨(R u90 Z3001 90),(R Z7746 u34 34),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z354,Z4164,Z354,Z354⟩,⟨(R u90 Z1264 90),(R Z5295 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2318 u47 47),(R Z6992 u34 34),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3182⟩,⟨⟨(R u15 Z531 15),(R Z4584 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5716 u32 32) u100 100),Z1471,Z1471⟩,⟨Z2594,Z7392,Z2594,Z2594⟩,Z3318⟩,⟨⟨Z702,(R (R Z4849 u32 32) u100 100),Z702,Z702⟩,⟨Z1810,(R Z6372 u88 88),Z1810,Z1810⟩,⟨(R u63 Z2814 63),(R Z7562 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3879,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z990,(R Z5154 u100 100),Z990,Z990⟩,⟨Z2146,Z6815,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z7768 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4244 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1327 90),Z5451,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2347,(R Z7097 u34 34),Z2347,Z2347⟩,Z3217⟩,⟨⟨(R Z587 u44 44),Z4692,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1527 90),(R Z5766 u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2645,(R (R Z7446 u34 34) u40 40),Z2645,Z2645⟩,Z3372⟩,⟨⟨Z722,(R Z4910 u32 32),Z722,Z722⟩,⟨(R u38 Z1880 38),(R Z6494 u34 34),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2870,Z7628,Z2870,Z2870⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5235 u84 84),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u108 Z2177 108),(R Z6842 u34 34),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3099⟩,⟨⟨(R u65 Z440 65),(R Z4432 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5587 u32 32),Z1370,Z1370⟩,⟨(R u38 Z2366 38),(R Z7136 u34 34),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3245 63)⟩,⟨⟨Z612,(R Z4751 u84 84),Z612,Z612⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6048 u88 88),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R Z7502 u34 34) u88 88),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3463⟩,⟨⟨(R u79 Z748 79),Z4965,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z6556 u34 34),Z1977,Z1977⟩,⟨(R Z2909 u88 88),(R Z7669 u40 40),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4991 u32 32),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2004,(R Z6564 u34 34),Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z7683,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,⟨Z1129,(R Z5244 u84 84),Z1129,Z1129⟩,⟨Z2187,(R Z6849 u40 40),Z2187,Z2187⟩,Z3108⟩,⟨⟨(R u65 Z450 65),Z4460,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5601 u32 32),Z1388,Z1388⟩,⟨Z2384,Z7306,Z2384,Z2384⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z632 15),Z4767,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6064 u34 34),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7509 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z792 79),(R Z5058 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6728,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2966,Z7728,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z4100,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1188,(R (R Z5266 u32 32) u84 84),Z1188,Z1188⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6949 u34 34) u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u90 Z497 90),(R Z4536 u32 32),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1432 90),(R Z5661 u32 32),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2524 49),(R Z7346 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z679,Z4810,Z679,Z679⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,(R (R Z7529 u34 34) u88 88),Z2764,Z2764⟩,Z3560⟩⟩,⟨⟨⟨Z149,Z3860,Z149,Z149⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5116 u32 32),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2122,(R Z6794 u88 88),Z2122,Z2122⟩,⟨(R Z3012 u114 114),(R (R Z7752 u34 34) u40 40),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R Z376 u40 40),Z4188,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1287 u81 81),(R Z5305 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2329,(R Z6998 u34 34),Z2329,Z2329⟩,Z3196⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z5733 u32 32),Z1492,Z1492⟩,⟨(R u49 Z2608 49),(R (R Z7404 u40 40) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3324⟩,⟨⟨Z710,(R Z4856 u32 32),Z710,Z710⟩,⟨(R Z1815 u100 100),(R Z6398 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7578 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3902,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z5186,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2163 108),Z6826,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3063 127),(R Z7802 u40 40),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4328 u32 32),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5458 u32 32),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u48 Z2352 48),Z7120,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3224⟩,⟨⟨(R u108 Z595 108),Z4728,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1533 90),Z5845,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2658,(R Z7452 u34 34),Z2658,Z2658⟩,Z3412⟩,⟨⟨(R u15 Z731 15),(R (R Z4926 u32 32) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),Z6528,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2884 u40 40),Z7641,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R Z5004 u32 32),Z758,Z758⟩,⟨Z2010,Z6616,Z2010,Z2010⟩,⟨(R u49 Z2932 49),(R Z7688 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4040,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1136,(R (R Z5248 u84 84) u100 100),Z1136,Z1136⟩,⟨(R (R Z2212 u44 44) u47 47),Z6879,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u108 Z3113 108)⟩,⟨⟨Z460,(R Z4476 u100 100),Z460,Z460⟩,⟨Z1393,(R Z5607 u32 32),Z1393,Z1393⟩,⟨(R Z2397 u112 112),(R Z7311 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4773 u32 32) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6096,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R (R Z7515 u40 40) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5063 u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2087,Z6745,Z2087,Z2087⟩,⟨(R Z2987 u26 26),(R Z7737 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4120,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5272 u84 84) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6972 u34 34),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z507 u66 66),(R Z4548 u32 32),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1445 u84 84),Z5707,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2534 113),(R (R Z7355 u34 34) u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z690,(R Z4828 u100 100),Z690,Z690⟩,⟨Z1765,Z6334,Z1765,Z1765⟩,⟨(R u86 Z2783 86),(R (R Z7548 u40 40) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3579⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨Z977,(R Z5140 u32 32),Z977,Z977⟩,⟨Z2131,(R (R Z6799 u40 40) u88 88),Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z7757 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,(R (R Z4212 u32 32) u84 84),Z380,Z380⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5312 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2339,Z7031,Z2339,Z2339⟩,Z3201⟩,⟨⟨(R u79 Z557 79),Z4656,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z5740 u32 32),Z1496,Z1496⟩,⟨(R u113 Z2623 113),(R Z7424 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3335⟩,⟨⟨Z715,(R Z4866 u100 100),Z715,Z715⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),Z6450,(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R Z7591 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u86 Z1057 86),(R Z5210 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2168,(R Z6832 u40 40),Z2168,Z2168⟩,⟨Z3075,(R Z7828 u40 40),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),Z4348,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R Z5470 u100 100),Z1344,Z1344⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z7128 u34 34),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,Z3228⟩,⟨⟨(R u108 Z604 108),Z4736,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5872,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2665,(R Z7489 u88 88),Z2665,Z2665⟩,Z3432⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4934 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u38 Z1932 38),(R Z6538 u34 34),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2891,(R (R Z7645 u34 34) u40 40),Z2891,Z2891⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z5010 u32 32),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2027,Z6690,Z2027,Z2027⟩,⟨(R u113 Z2947 113),(R Z7693 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4056 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1154,(R Z5256 u84 84),Z1154,Z1154⟩,⟨(R u108 Z2219 108),(R Z6887 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R Z483 u26 26),Z4496,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1404,Z5642,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7322 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z657 79),(R Z4781 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1656 u88 88),(R Z6132 u34 34),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2739 113),(R Z7520 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z941,(R Z5068 u84 84),Z941,Z941⟩,⟨Z2108,(R Z6769 u34 34),Z2108,Z2108⟩,⟨(R u90 Z2995 90),(R Z7742 u34 34),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R Z5285 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,(R Z6985 u40 40),Z2312,Z2312⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z518 15),(R Z4560 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,(R (R Z5712 u32 32) u100 100),Z1454,Z1454⟩,⟨(R u49 Z2542 49),(R Z7361 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z695,(R Z4839 u100 100),Z695,Z695⟩,⟨Z1791,(R Z6358 u88 88),Z1791,Z1791⟩,⟨Z2806,(R Z7555 u88 88),Z2806,Z2806⟩,Z3598⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z987,(R Z5145 u32 32),Z987,Z987⟩,⟨Z2136,(R Z6804 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R Z7765 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z392,(R Z4228 u84 84),Z392,Z392⟩,⟨(R u90 Z1324 90),Z5442,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R Z7084 u88 88),Z2343,Z2343⟩,Z3212⟩,⟨⟨Z568,Z4676,Z568,Z568⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5750 u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2634 113),Z7440,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3355⟩,⟨⟨Z719,(R Z4904 u84 84),Z719,Z719⟩,⟨(R u38 Z1873 38),Z6478,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2855,(R Z7596 u34 34),Z2855,Z2855⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5219 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u108 Z2174 108),(R Z6839 u34 34),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3095 u44 44),Z7850,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4368,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5493,Z1364,Z1364⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z7133 u34 34),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u108 Z609 108),Z4748,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u86 Z1541 86),(R Z5992 u34 34),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2671,(R Z7497 u88 88),Z2671,Z2671⟩,Z3456⟩,⟨⟨(R u79 Z745 79),(R Z4955 u32 32),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R Z6544 u34 34) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨Z2902,(R Z7650 u34 34),Z2902,Z2902⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z5040,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6713,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),Z7701,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4080 u32 32),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R (R Z5261 u32 32) u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2271 108),(R Z6922 u34 34),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u90 Z488 90),(R (R Z4516 u32 32) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1424 90),(R Z5656 u32 32),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z7339,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3264⟩,⟨⟨Z669,Z4801,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6254 u34 34),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R (R (R Z7524 u34 34) u40 40) u88 88),Z2750,Z2750⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨Z963,Z5090,Z963,Z963⟩,⟨Z2113,Z6778,Z2113,Z2113⟩,⟨Z3003,(R Z7747 u34 34),Z3003,Z3003⟩⟩,⟨⟨Z359,Z4168,Z359,Z359⟩,⟨(R u90 Z1265 90),(R Z5296 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2319 u47 47),(R Z6993 u34 34),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3184⟩,⟨⟨(R u79 Z539 79),(R Z4588 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1473,(R Z5725 u32 32),Z1473,Z1473⟩,⟨(R u49 Z2595 49),Z7393,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3319⟩,⟨⟨Z704,(R Z4851 u32 32),Z704,Z704⟩,⟨Z1811,(R Z6386 u88 88),Z1811,Z1811⟩,⟨(R u63 Z2815 63),(R Z7563 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3880,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1023,(R Z5155 u100 100),Z1023,Z1023⟩,⟨Z2155,Z6818,Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z7779 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z401,(R Z4248 u84 84),Z401,Z401⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5453,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2348,Z7103,Z2348,Z2348⟩,Z3219⟩,⟨⟨(R Z588 u44 44),Z4700,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u86 Z1528 86),(R Z5771 u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2647,(R Z7447 u34 34),Z2647,Z2647⟩,Z3375⟩,⟨⟨Z723,(R Z4911 u100 100),Z723,Z723⟩,⟨Z1887,(R Z6496 u34 34),Z1887,Z1887⟩,⟨Z2872,Z7630,Z2872,Z2872⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5236 u32 32) u84 84),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u108 Z2178 108),(R Z6844 u34 34),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z441 65),Z4440,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5596,Z1375,Z1375⟩,⟨Z2367,Z7148,Z2367,Z2367⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z618,Z4753,Z618,Z618⟩,⟨(R u90 Z1545 90),Z6056,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z7504 u88 88),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3465⟩,⟨⟨(R u79 Z749 79),(R Z4980 u32 32),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,(R Z6558 u34 34),Z1989,Z1989⟩,⟨(R Z2910 u88 88),(R Z7670 u40 40),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35998 ok35998)

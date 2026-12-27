import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s14307 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 105012488011784) (lf 155659) (lf 155659)) (node (lf 16107700398) (lf 111063828348996) (lf 16107700398) (lf 16107700398)) (lf 8121032777) (lf 107212048007184)) (node (node (lf 2885787659) (lf 828737105475076104) (lf 2885787659) (lf 2885787659)) (lf 66524816023605) (lf 16980549813) (lf 10939367496)) (node (node (lf 10182836929063844724740) (lf 8560172032700990390284) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 57729259987013) (lf 3285391) (lf 95662343831576)) (node (node (lf 1466531) (lf 882795694166409252) (lf 1466531) (lf 1466531)) (lf 120410617757850) (lf 3244363) (lf 95663283568686))) (node (node (node (lf 872488965) (lf 884799) (lf 872488965) (lf 872488965)) (node (lf 8929061900174174208146) (lf 134155988795496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15772246187) (lf 119859854393368)) (node (node (lf 5167521805) (lf 891787500258377736) (lf 5167521805) (lf 5167521805)) (lf 102816351084699) (lf 13872528070710125199416) (lf 113262784593998)) (node (node (lf 31337759285257) (lf 738671708923527188) (lf 31337759285257) (lf 31337759285257)) (lf 981897982089117834) (lf 3490073) (lf 102259413696536)) (node (node (lf 100617059360903) (lf 93469628776486) (lf 100617059360903) (lf 100617059360903)) (lf 1892581) (lf 3277149) (lf 927840487338524724))) (node (node (node (lf 13221601413) (lf 9002641686692668473352) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 1044943972449714246) (lf 99517816152213) (lf 99517816152213)) (lf 8855513644349823500462) (lf 878300895061114926)) (node (node (lf 9731956871) (lf 7231862344203410636812) (lf 9731956871) (lf 9731956871)) (lf 1564847) (lf 68727329366109) (lf 864770297587499024)) (node (node (lf 51129237020685) (lf 882786898073387028) (lf 51129237020685) (lf 51129237020685)) (lf 13893198023) (lf 3440943) (lf 131948912148504)) (node (node (lf 7046897673) (lf 11409391658) (lf 7046897673) (lf 7046897673)) (lf 7047258181) (lf 3178869) (lf 981890277923422272))) (node (node (node (lf 40133315338247) (lf 9002749773083725561864) (lf 40133315338247) (lf 40133315338247)) (lf 135802102669491) (lf 16577880275) (lf 927848737702264884)) (node (node (lf 1187977) (lf 101164465455116) (lf 1187977) (lf 1187977)) (lf 1613893) (lf 2056431) (lf 864770301345923088)) (node (node (lf 1564827) (lf 7305712384087305895972) (lf 1564827) (lf 1564827)) (lf 1728661) (lf 3375425) (lf 85767007830044)) (node (node (lf 7315169293) (lf 107764488110136) (lf 7315169293) (lf 7315169293)) (lf 7047274567) (lf 3441021) (lf 131948912230472)))) (node (node (node (node (lf 1204357) (lf 860280998322323492) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 134153572876356) (lf 32439284441139) (lf 32439284441139)) (lf 15638249700) (lf 107212048367632)) (node (node (lf 5033517067) (lf 115457848393736) (lf 5033517067) (lf 5033517067)) (lf 4362543129) (lf 8121147479) (lf 119859854393416)) (node (node (lf 12147990677) (lf 891789699281633292) (lf 12147990677) (lf 12147990677)) (lf 1477237857281687620) (lf 3375377) (lf 1080959575597105176)) (node (node (lf 827429) (lf 9002902910864219226148) (lf 827429) (lf 827429)) (lf 68725718605901) (lf 3440975) (lf 95663283601454))) (node (node (node (lf 1409392645) (lf 5460866824533992112136) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 891820485607211076) (lf 29140480991253) (lf 29140480991253)) (lf 8389533805) (lf 138551552344088)) (node (node (lf 86321394720901) (lf 9002920909869565952008) (lf 86321394720901) (lf 86321394720901)) (lf 855786745484361882) (lf 8255135803) (lf 119859854393430)) (node (node (lf 1269787) (lf 93468420816916) (lf 1269787) (lf 1269787)) (lf 59928551710789) (lf 3522845) (lf 1080969471201902616)) (node (node (lf 1035923583015338118) (lf 107763280150566) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1925351) (lf 3260771) (lf 1080962874669400116))) (node (node (node (lf 1006706695) (lf 81372987424776) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 9003056054142271029322) (lf 134702591025317) (lf 134702591025317)) (lf 1657395039200723052) (lf 95668450951214)) (node (node (lf 13892968591) (lf 8560027917512914272268) (lf 13892968591) (lf 13892968591)) (lf 11806492703664705568800) (lf 16980590836) (lf 1080943082922508304)) (node (node (lf 86322065875085) (lf 1044916484659019796) (lf 86322065875085) (lf 86322065875085)) (lf 1071970524325265550) (lf 3162419) (lf 113257751363608)) (node (node (lf 3154468875) (lf 882798992701292586) (lf 3154468875) (lf 3154468875)) (lf 7315693605) (lf 3252619) (lf 105561169952832))) (node (node (node (lf 4899020805) (lf 747672312182259720) (lf 4899020805) (lf 4899020805)) (lf 9076653869361651925158) (lf 16309182643) (lf 1135014320561684532)) (node (node (lf 10134659219) (lf 8560117989505461846028) (lf 10134659219) (lf 10134659219)) (lf 11953940561512599404548) (lf 137455464202430) (lf 981863889644355600)) (node (node (lf 2214830097) (lf 7748461263454904713252) (lf 2214830097) (lf 2214830097)) (lf 1613973) (lf 3506497) (lf 1080949679992668188)) (node (node (lf 11142328850567594852366) (lf 134152767569976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16040911047) (lf 3383707) (lf 1135039055815114824)))) (node (node (node (node (lf 1204359) (lf 909832139095752740) (lf 1204359) (lf 1204359)) (node (lf 63225878437907) (lf 127556905664586) (lf 63225878437907) (lf 63225878437907)) (lf 7315742795) (lf 107214463729688)) (node (node (lf 13624254603) (lf 134149546344456) (lf 13624254603) (lf 13624254603)) (lf 106115288719541) (lf 135805928259766) (lf 13087211592)) (node (node (lf 5838675991) (lf 945832893736435724) (lf 5838675991) (lf 5838675991)) (lf 50033081294923) (lf 3522833) (lf 98961147199512)) (node (node (lf 125355399856260) (lf 9002920925262728740900) (lf 125355399856260) (lf 125355399856260)) (lf 1567320846287716428) (lf 3293523) (lf 864790089333997620))) (node (node (node (lf 4630683653) (lf 6789032397843495747592) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 1044942872669552708) (lf 64325255864357) (lf 64325255864357)) (lf 7584210991) (lf 107212853280796)) (node (node (lf 85771571798154) (lf 74774039199752) (lf 85771571798154) (lf 85771571798154)) (lf 9224227823600260169882) (lf 16980598971) (lf 1080983770423492698)) (node (node (lf 10537361555) (lf 97866467393556) (lf 10537361555) (lf 10537361555)) (lf 59928551710733) (lf 3522847) (lf 5771952152)) (node (node (lf 2617548809) (lf 909818391442309158) (lf 2617548809) (lf 2617548809)) (lf 1990891) (lf 3285391) (lf 864791192066850870))) (node (node (node (lf 10134560903) (lf 6567779555349635563528) (lf 10134560903) (lf 10134560903)) (lf 1098977826827436180) (lf 1974505) (lf 1080959579020197934)) (node (node (lf 1224996691971784716) (lf 91268860657676) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 565315) (lf 2072820) (lf 702640711539064848)) (node (node (lf 10537304204) (lf 747687704271306788) (lf 10537304204) (lf 10537304204)) (lf 16107815056) (lf 3391797) (lf 1135039055815114776)) (node (node (lf 837765199679471754) (lf 1044928579018391594) (lf 837765199679471754) (lf 837765199679471754)) (lf 15638241477) (lf 3473785) (lf 119852807848008))) (node (node (node (lf 4899151881) (lf 8560054936911655288840) (lf 4899151881) (lf 4899151881)) (lf 1515577) (lf 68727597867109) (lf 107215269199936)) (node (node (lf 14161207443) (lf 115458116829196) (lf 14161207443) (lf 14161207443)) (lf 56630687899719) (lf 8658034801) (lf 1080943082922934288)) (node (node (lf 4362346513) (lf 115459727441956) (lf 4362346513) (lf 4362346513)) (lf 12618104422856248672278) (lf 3195205) (lf 85767678951452)) (node (node (lf 11745419407) (lf 8560172056890246201400) (lf 11745419407) (lf 11745419407)) (lf 15503777959) (lf 95668450910254) (lf 1080977168320561230)))) (node (node (node (node (lf 1335435) (lf 12819152934) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 15570108508) (lf 102816619602099) (lf 102816619602099)) (lf 16040943819) (lf 13086851096)) (node (node (lf 13624500363) (lf 882780301003620360) (lf 13624500363) (lf 13624500363)) (lf 12886417588) (lf 113643749955258445950943288) (lf 119852807847971)) (node (node (lf 12282159239) (lf 9003056020057410568204) (lf 12282159239) (lf 12282159239)) (lf 99740291233317385855918146) (lf 3375385) (lf 864791188308672536)) (node (node (lf 3691372583) (lf 1098968476817260580) (lf 3691372583) (lf 3691372583)) (lf 778319) (lf 3490135) (lf 98964100153396))) (node (node (node (lf 11074084997) (lf 7453115184498247565320) (lf 11074084997) (lf 11074084997)) (node (lf 11363716797751741415444) (lf 909835982554611782) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 16175194287) (lf 1080971123422527516)) (node (node (lf 5301739535) (lf 8559955859918876213260) (lf 5301739535) (lf 5301739535)) (lf 516143) (lf 9298289549712696230074) (lf 1135039060579942512)) (node (node (lf 14698111123) (lf 107762072190996) (lf 14698111123) (lf 14698111123)) (lf 59929625468941) (lf 3440941) (lf 138546787188760)) (node (node (lf 7046750217) (lf 101166478721066) (lf 7046750217) (lf 7046750217)) (lf 1990819) (lf 3457393) (lf 864793387868880954))) (node (node (node (lf 13355835527) (lf 7453223270889304653832) (lf 13355835527) (lf 13355835527)) (lf 93696104730989123407855638) (lf 7718199347) (lf 1135014320159031342)) (node (node (lf 1187983) (lf 7231889365801174908940) (lf 1187983) (lf 1187983)) (lf 1614019) (lf 1007727) (lf 8855247882485865283600)) (node (node (lf 188431) (lf 7231889378995314442276) (lf 188431) (lf 188431)) (lf 12470512453668770955282) (lf 3391803) (lf 819740898920677404)) (node (node (lf 8633913991695749628042) (lf 11946262578) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15369543845) (lf 3219847) (lf 113255469662280))) (node (node (node (lf 9664798854) (lf 101164197019656) (lf 9664798854) (lf 9664798854)) (lf 8120639543) (lf 13724936101522781798452) (lf 981891934036115520)) (node (node (lf 1220629) (lf 134149814779916) (lf 1220629) (lf 1220629)) (lf 126457663250626) (lf 3187075) (lf 85766739034136)) (node (node (lf 417827) (lf 134151425392676) (lf 417827) (lf 417827)) (lf 104576584825608357357961242) (lf 3162439) (lf 810743598491795502)) (node (node (lf 16174817455) (lf 909828287046959160) (lf 16174817455) (lf 16174817455)) (lf 8121032805) (lf 783715955024183312) (lf 860280996443275272))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105012488142856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16107552912) (lf 13154091076) (lf 16107552912) (lf 16107552912)) (lf 131957033582820) (lf 927848735286345744)) (node (node (lf 5033271307) (lf 107761266884616) (lf 5033271307) (lf 5033271307)) (lf 3825639449) (lf 1135041812513980596) (lf 13086851144)) (node (node (lf 10182836931262867980292) (lf 882782500026875916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 40136939708425) (lf 3293443) (lf 95662612267032)) (node (node (lf 1351717) (lf 9002893903664964468772) (lf 1351717) (lf 1351717)) (lf 137453652033690) (lf 3260747) (lf 1080959575597318190))) (node (node (node (lf 1409359877) (lf 884831) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 16375513196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1126030764498567338) (lf 131948911812632)) (node (node (lf 5167620109) (lf 909801897694150664) (lf 5167620109) (lf 5167620109)) (lf 138001260109995) (lf 2056315) (lf 981897981551394894)) (node (node (lf 84626873552489231146975240) (lf 8560027921910960783380) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1053955576127045770) (lf 3375389) (lf 102259682131992)) (node (node (lf 127005875364007) (lf 8560054953404329705510) (lf 127005875364007) (lf 127005875364007)) (lf 1925349) (lf 3318163) (lf 98964100268084))) (node (node (node (lf 11074183301) (lf 6051198663690790535176) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573477) (lf 1044946171204436042) (lf 134702322573477) (lf 134702322573477)) (lf 62129856946281) (lf 819750800632234030)) (node (node (lf 11745239183) (lf 7305649320498383061004) (lf 11745239183) (lf 11745239183)) (lf 1581121) (lf 14020102025499227619436) (lf 79169669234704)) (node (node (lf 10477894764999764770828) (lf 9002902902068126203924) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16040714443) (lf 3457327) (lf 8053686296)) (node (node (lf 1333096278577676296) (lf 134151828045866) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 7047258149) (lf 3277173) (lf 1080969471201968192))) (node (node (node (lf 40133852209159) (lf 6272640657369000624136) (lf 40133852209159) (lf 40133852209159)) (lf 101717107859607) (lf 16577880243) (lf 107214464008244)) (node (node (lf 3422724115) (lf 7231952416195958210572) (lf 3422724115) (lf 3422724115)) (lf 55530505183301) (lf 2056383) (lf 79169938063376)) (node (node (lf 1237135) (lf 8560090981101837107236) (lf 1237135) (lf 1237135)) (lf 14161584277) (lf 3408193) (lf 927827290380369948)) (node (node (lf 164933992218636) (lf 12348784696) (lf 164933992218636) (lf 164933992218636)) (lf 7047274535) (lf 3506557) (lf 1080983764853276744)))) (node (node (node (node (lf 1335429) (lf 860285396368900132) (lf 1335429) (lf 1335429)) (node (lf 32439284424723) (lf 127556637229126) (lf 32439284424723) (lf 32439284424723)) (lf 16108036326) (lf 1135014318145765392)) (node (node (lf 9597722763) (lf 9127559176) (lf 9597722763) (lf 9597722763)) (lf 8120705081) (lf 8121147447) (lf 131948912115747)) (node (node (lf 810733704834072708) (lf 909804096717406220) (lf 810733704834072708) (lf 810733704834072708)) (lf 1477237857281687560) (lf 3440913) (lf 95665565057048)) (node (node (lf 125906229436549) (lf 7748542328248197529636) (lf 125906229436549) (lf 125906229436549)) (lf 51133398229021) (lf 3490127) (lf 1080959575597350958))) (node (node (node (lf 2483134469) (lf 6051162634893771505672) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 909834883042984004) (lf 64324987412517) (lf 64324987412517)) (lf 7584194637) (lf 783715955829489692)) (node (node (lf 702640716170477700) (lf 945830694713180168) (lf 702640716170477700) (lf 702640716170477700)) (lf 1126004372998078634) (lf 16980599027) (lf 131954482479190)) (node (node (lf 3959660571) (lf 7231889370199221420052) (lf 3959660571) (lf 3959660571)) (lf 42336231399437) (lf 3359007) (lf 105561169854488)) (node (node (lf 1035927981061849222) (lf 127554489745446) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1990887) (lf 3309923) (lf 9298239976024551850036))) (node (node (node (lf 2617319431) (lf 666607517815701512) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025301) (lf 115455969427538) (lf 134702591025301) (lf 134702591025301)) (lf 1657395039200723048) (lf 95668450983982)) (node (node (lf 7600842263877932630150) (lf 738667311950757900) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1441222253865320480) (lf 16980590836) (lf 79172890460176)) (node (node (lf 86321998758028) (lf 9003056024455457079316) (lf 86321998758028) (lf 86321998758028)) (lf 1974479) (lf 3277107) (lf 131948912230424)) (node (node (lf 7181033515) (lf 8560181056392919564330) (lf 7181033515) (lf 7181033515)) (lf 7852564549) (lf 3375481) (lf 1080969471739166784))) (node (node (node (lf 1677860873) (lf 93467615510536) (lf 1677860873) (lf 1677860873)) (lf 9076653869361651925142) (lf 9224480056519836713138) (lf 878307492936286266)) (node (node (lf 10403094675) (lf 828739304498331660) (lf 10403094675) (lf 10403094675)) (lf 125357547602052) (lf 8658067577) (lf 1080943082922901520)) (node (node (lf 4362346525) (lf 828752497564123172) (lf 4362346525) (lf 4362346525)) (lf 2007189) (lf 3522881) (lf 85769960620060)) (node (node (lf 11142328850567594819598) (lf 7305793459875714990136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16040911015) (lf 3408255) (lf 138546787582024)))) (node (node (node (node (lf 1335431) (lf 105014367060004) (lf 1335431) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 13556875338) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7315742763) (lf 107215269134360)) (node (node (lf 11476787339) (lf 7305793433487435923464) (lf 11476787339) (lf 11476787339)) (lf 105565532897460) (lf 66528440393833) (lf 138551552344136)) (node (node (lf 5838659603) (lf 1044912086343974924) (lf 5838659603) (lf 5838659603)) (lf 43435877294091) (lf 3178773) (lf 1080962874132037656)) (node (node (lf 1026919682161262724) (lf 945846087875969060) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1567320846287601692) (lf 3359063) (lf 864790089602433076))) (node (node (node (lf 4630814725) (lf 76974940848136) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 107759388033092) (lf 64325255864341) (lf 64325255864341)) (lf 7449731119) (lf 107212853313564)) (node (node (lf 85771370446980) (lf 1044909887589253128) (lf 85771370446980) (lf 85771370446980)) (lf 532543) (lf 16846315739) (lf 119859854639194)) (node (node (lf 10537361547) (lf 7305712375291212873748) (lf 10537361547) (lf 10537361547)) (lf 59929625468997) (lf 3424553) (lf 119852807815192)) (node (node (lf 7046750245) (lf 1044926379995136038) (lf 7046750245) (lf 7046750245)) (lf 1925315) (lf 3375473) (lf 100060658991158))) (node (node (node (lf 11208302727) (lf 90169080578056) (lf 11208302727) (lf 11208302727)) (lf 1098979476296204436) (lf 7852679251) (lf 95668451344430)) (node (node (lf 1224996691971784712) (lf 8560036924712169029644) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 581699) (lf 1056887) (lf 702640711807500304)) (node (node (lf 270351) (lf 747687705345048612) (lf 270351) (lf 270351)) (lf 1728595) (lf 3424565) (lf 138546787581976)) (node (node (lf 1053944579064422562) (lf 107764085456946) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15638241445) (lf 3506553) (lf 131948912148552))) (node (node (node (lf 79174032212100) (lf 765686710691774472) (lf 79174032212100) (lf 79174032212100)) (lf 4362543159) (lf 68727597867061) (lf 105564055633984)) (node (node (lf 12013756563) (lf 9395994636) (lf 12013756563) (lf 12013756563)) (lf 47833655336967) (lf 8658034753) (lf 79172890886160)) (node (node (lf 303139) (lf 11006607396) (lf 303139) (lf 303139)) (lf 12618104422856248573974) (lf 3260741) (lf 1080949679992700956)) (node (node (lf 16040452263) (lf 882806689282687032) (lf 16040452263) (lf 16040452263)) (lf 66528037642343) (lf 13086818339) (lf 131949449314390)))) (node (node (node (node (lf 1597579) (lf 860285396771553322) (lf 1597579) (lf 1597579)) (node (lf 100617462112403) (lf 884828) (lf 100617462112403) (lf 100617462112403)) (lf 16040943787) (lf 113262784528408)) (node (node (lf 1155085) (lf 7453376393276635529224) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 13872528070710259515448) (lf 131954482479180)) (node (node (lf 100065692762246) (lf 90169885884436) (lf 100065692762246) (lf 100065692762246)) (lf 99740291179273090748661770) (lf 3408153) (lf 100060390408216)) (node (node (lf 6912598055) (lf 1044925280752042020) (lf 6912598055) (lf 6912598055)) (lf 942181) (lf 3359067) (lf 98961818484788))) (node (node (node (lf 13221568645) (lf 630578720796672008) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740197) (lf 8560199086184591867974) (lf 101716973740197) (lf 101716973740197)) (lf 16040943791) (lf 107212853674012)) (node (node (lf 5301723147) (lf 6125057699778824273932) (lf 5301723147) (lf 5301723147)) (lf 1581247) (lf 2072701) (lf 138551552344184)) (node (node (lf 14698111115) (lf 127553281785876) (lf 14698111115) (lf 14698111115)) (lf 1695823) (lf 3506477) (lf 113254932774936)) (node (node (lf 3825508361) (lf 107763548586026) (lf 3825508361) (lf 3825508361)) (lf 8929278100447367282850) (lf 3482023) (lf 102262635069498))) (node (node (node (lf 11208417415) (lf 738665111853760520) (lf 11208417415) (lf 11208417415)) (lf 93696104730989123407757334) (lf 16577896691) (lf 878307492533633076)) (node (node (lf 9731940489) (lf 7305676342096147333132) (lf 9731940489) (lf 9731940489)) (lf 1630403) (lf 974959) (lf 810727105817378832)) (node (node (lf 86441664369572614215221262) (lf 7305676355290286866468) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1089990970752647314) (lf 3440955) (lf 837755297430192156)) (node (node (lf 2885984269) (lf 134152364916786) (lf 2885984269) (lf 2885984269)) (lf 1099005867796758692) (lf 3375485) (lf 1080977167783411784))) (node (node (node (lf 9664798852) (lf 7231952413996934955016) (lf 9664798852) (lf 9664798852)) (lf 66524279136281) (lf 13724936103172250566708) (lf 1080971125838446656)) (node (node (lf 15944596496403) (lf 7305793435686459179020) (lf 15944596496403) (lf 15944596496403)) (lf 113263053914246) (lf 3195139) (lf 85767007469592)) (node (node (lf 1351843) (lf 7305793448880598712356) (lf 1351843) (lf 1351843)) (lf 104576584825608357357895706) (lf 3211591) (lf 864786790799114286)) (node (node (lf 16174669969) (lf 101162318266424) (lf 16174669969) (lf 16174669969)) (lf 66528037642313) (lf 878300893047848976) (lf 882810539452432392))))) (node (node (node (node (node (lf 1106053) (lf 9396019212) (lf 1106053) (lf 1106053)) (node (lf 131954281660560) (lf 127556503011396) (lf 131954281660560) (lf 131954281660560)) (lf 131957033582820) (lf 107212048089104)) (node (node (lf 2885804043) (lf 108860778528776) (lf 2885804043) (lf 2885804043)) (lf 8120639541) (lf 8121147507) (lf 113262784528456)) (node (node (lf 10537312403) (lf 7453376395475658784780) (lf 10537312403) (lf 10537312403)) (lf 57729259986953) (lf 3326211) (lf 927837185984806936)) (node (node (lf 434213) (lf 8560181053094384680996) (lf 434213) (lf 434213)) (lf 137453651968154) (lf 3342667) (lf 95665565270062))) (node (node (node (lf 2483101701) (lf 1044942878508122180) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 7453376426261984362564) (lf 1482805) (lf 1482805)) (lf 8389501035) (lf 131948912074776)) (node (node (lf 81000833945388945089052676) (lf 8560199052099731406856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 138001260109979) (lf 8389615707) (lf 113262784872526)) (node (node (lf 10330428900450345598996) (lf 91269397528596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1053962173196812426) (lf 3440925) (lf 105557948629016)) (node (node (lf 819750800901554310) (lf 101166210285606) (lf 819750800901554310) (lf 819750800901554310)) (lf 1876163) (lf 3514795) (lf 1135006070466068532))) (node (node (node (lf 13221798021) (lf 6272559592575707807752) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 111057922916426) (lf 134702322573461) (lf 134702322573461)) (lf 13577380161132323242088) (lf 837765199141748782)) (node (node (lf 11745222795) (lf 7453223273088327909388) (lf 11745222795) (lf 11745222795)) (lf 1441187619047669792) (lf 14020102025499227619420) (lf 79169937670160)) (node (node (lf 10478164982626875818004) (lf 909808495837659156) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 13893197967) (lf 3506479) (lf 138546787221528)) (node (node (lf 1400875) (lf 7305793452179133595690) (lf 1400875) (lf 1400875)) (lf 7852630117) (lf 3309941) (lf 105561169920064))) (node (node (node (lf 4899020807) (lf 91268592222216) (lf 4899020807) (lf 4899020807)) (lf 135802102669479) (lf 16846315731) (lf 981891933230809140)) (node (node (lf 5570207763) (lf 7453313345080875483148) (lf 5570207763) (lf 5570207763)) (lf 97926681079912863791333380) (lf 2023663) (lf 927820693310603280)) (node (node (lf 104463940632718) (lf 101166076067876) (lf 104463940632718) (lf 104463940632718)) (lf 16443400341) (lf 3440961) (lf 85767678918684)) (node (node (lf 1433647) (lf 127555697705016) (lf 1433647) (lf 1433647)) (lf 15638257863) (lf 3539325) (lf 119854821228616)))) (node (node (node (node (lf 1597573) (lf 882810541331480612) (lf 1597573) (lf 1597573)) (node (lf 63225878470707) (lf 134153707094086) (lf 63225878470707) (lf 63225878470707)) (lf 16108036324) (lf 107212852920344)) (node (node (lf 10403029131) (lf 127552476479496) (lf 10403029131) (lf 10403029131)) (lf 66524816023577) (lf 7986667575) (lf 131948912115779)) (node (node (lf 1677910035) (lf 8560199054298754662412) (lf 1677910035) (lf 1677910035)) (lf 1477237857281671176) (lf 3457297) (lf 864790088797028376)) (node (node (lf 98967120789636) (lf 909817290856939556) (lf 98967120789636) (lf 98967120789636)) (lf 68725718605853) (lf 3539279) (lf 95665565302830))) (node (node (node (lf 4630618117) (lf 6124949611188743929864) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 8560199085085080240196) (lf 64324987412501) (lf 64324987412501)) (lf 8389501005) (lf 878300893853155356)) (node (node (lf 702640716170477700) (lf 8560235080896750436360) (lf 702640716170477700) (lf 702640716170477700)) (lf 1126004372998078618) (lf 16980599019) (lf 13087211606)) (node (node (lf 6107144219) (lf 765693306687799316) (lf 6107144219) (lf 6107144219)) (lf 59929625469003) (lf 3473695) (lf 5100863512)) (node (node (lf 8486322024707295297670) (lf 11140956198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1892547) (lf 3342691) (lf 1135006070466347060))) (node (node (node (lf 4764803079) (lf 9002677715489687502856) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 127550597431388) (lf 134702322458773) (lf 134702322458773)) (lf 1657395039200706664) (lf 107214061273134)) (node (node (lf 1187857) (lf 9002749775282748817420) (lf 1187857) (lf 1187857)) (lf 12953567416) (lf 16980590836) (lf 1134986279256260624)) (node (node (lf 10537353364) (lf 6272640672762163413028) (lf 10537353364) (lf 10537353364)) (lf 1695889) (lf 3309875) (lf 1080983764853276696)) (node (node (lf 3959775243) (lf 891806191956049962) (lf 3959775243) (lf 3959775243)) (lf 7852564517) (lf 3424633) (lf 113254932774984))) (node (node (node (lf 40133852274697) (lf 7231889363602151653384) (lf 40133852274697) (lf 40133852274697)) (lf 9076653869361651826838) (lf 2007157) (lf 981891933633462330)) (node (node (lf 12013707411) (lf 107761535320076) (lf 12013707411) (lf 12013707411)) (lf 1630279) (lf 8658067569) (lf 79172890853392)) (node (node (lf 2214797329) (lf 107763145932836) (lf 2214797329) (lf 2214797329)) (lf 134154513055892) (lf 3547567) (lf 1134992876326420508)) (node (node (lf 11745452199) (lf 7453367412465659838520) (lf 11745452199) (lf 11745452199)) (lf 16577781959) (lf 3441023) (lf 131949449314380)))) (node (node (node (node (lf 1597575) (lf 1044940127917113380) (lf 1597575) (lf 1597575)) (node (lf 92487031319405306755432466) (lf 134153975529546) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7449960523) (lf 13086818328)) (node (node (lf 11476885643) (lf 7453367386077380771848) (lf 11476885643) (lf 11476885643)) (lf 12416630964) (lf 66528306077753) (lf 113262784528460)) (node (node (lf 5838921751) (lf 76973062455308) (lf 5838921751) (lf 5838921751)) (lf 58829979623499) (lf 3293461) (lf 98964099989528)) (node (node (lf 1026919682161262724) (lf 9002956954059747770404) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 778331) (lf 3424599) (lf 864790092555223092))) (node (node (node (lf 9463472261) (lf 7231754255613330292744) (lf 9463472261) (lf 9463472261)) (node (lf 64324987297813) (lf 1044942872938086468) (lf 64324987297813) (lf 64324987297813)) (lf 110620845065368920025317422) (lf 927848736091652124)) (node (node (lf 85771571798148) (lf 6051198665889813790732) (lf 85771571798148) (lf 85771571798148)) (lf 516155) (lf 16846250203) (lf 1135026965952036954)) (node (node (lf 12550643867) (lf 8560090972305744085012) (lf 12550643867) (lf 12550643867)) (lf 51132458639373) (lf 3375405) (lf 131948912115736)) (node (node (lf 3825524745) (lf 1044926380263669798) (lf 3825524745) (lf 3825524745)) (lf 1925283) (lf 3408241) (lf 100061330079798))) (node (node (node (lf 13355786375) (lf 7231862342004387381256) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 7852679219) (lf 107214061633582)) (node (node (lf 1224996691971768328) (lf 747674511205515276) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 614467) (lf 1056879) (lf 7084360451406527102992)) (node (node (lf 221207) (lf 6789167521225479897124) (lf 221207) (lf 221207)) (lf 63228026216531) (lf 3424567) (lf 783712101901647900)) (node (node (lf 1053937981793255562) (lf 11946131506) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16443547845) (lf 3539321) (lf 8053686344))) (node (node (node (lf 79174032212100) (lf 97865662087176) (lf 79174032212100) (lf 79174032212100)) (lf 35737953558553) (lf 13724936103172250681396) (lf 107215269232704)) (node (node (lf 14161240211) (lf 127552744914956) (lf 14161240211) (lf 14161240211)) (lf 98531217785703672605851654) (lf 8657969217) (lf 1134986279256686608)) (node (node (lf 319523) (lf 127554355527716) (lf 319523) (lf 319523)) (lf 1794139) (lf 3293509) (lf 85769960652828)) (node (node (lf 8781505959233624260750) (lf 8560181064089500958776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8121032807) (lf 113262784528419) (lf 1135039055815180400)))) (node (node (node (node (lf 1597587) (lf 105015306715186) (lf 1597587) (lf 1597587)) (node (lf 8929061901273753084066) (lf 16375513180) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16846250187) (lf 10939449368)) (node (node (lf 1946296333) (lf 7748524298456525225992) (lf 1946296333) (lf 1946296333)) (lf 11585104751532957909018) (lf 13872496543863466164280) (lf 13087211596)) (node (node (lf 13745439023113) (lf 7305649324896429572116) (lf 13745439023113) (lf 13745439023113)) (lf 99740291233316286277107722) (lf 3424537) (lf 100060658843672)) (node (node (lf 3691307015) (lf 9003056033251550101540) (lf 3691307015) (lf 3691307015)) (lf 942187) (lf 3391835) (lf 98964100186164))) (node (node (node (lf 10000375941) (lf 8559919828922833928200) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740181) (lf 1044943972181180486) (lf 101716973740181) (lf 101716973740181)) (lf 16040911023) (lf 1135014318951071772)) (node (node (lf 5301723143) (lf 6789140486433576091660) (lf 5301723143) (lf 5301723143)) (lf 1564859) (lf 68727732084845) (lf 702640708586242064)) (node (node (lf 14698373275) (lf 9932996628) (lf 14698373275) (lf 14698373275)) (lf 12322920488879339945998) (lf 3359023) (lf 5771984920)) (node (node (lf 7046897701) (lf 11409260586) (lf 7046897701) (lf 7046897701)) (lf 7315726437) (lf 3506545) (lf 105558217130048))) (node (node (node (lf 13355901063) (lf 8560027915313891016712) (lf 13355901063) (lf 13355901063)) (lf 101717107957927) (lf 16846332147) (lf 107214463893556)) (node (node (lf 9731940489) (lf 7453250294686092181516) (lf 9731940489) (lf 9731940489)) (lf 1663171) (lf 115457138689183988937637950) (lf 837748700360425488)) (node (node (lf 1269911) (lf 8560054952304818077732) (lf 1269911) (lf 1269911)) (lf 1728709) (lf 3506491) (lf 864776895194464284)) (node (node (lf 7315218469) (lf 9002902918560800620594) (lf 7315218469) (lf 7315218469)) (lf 1892455) (lf 3391869) (lf 113257751363656))) (node (node (node (lf 1138699) (lf 7305739390291907379208) (lf 1138699) (lf 1138699)) (lf 4362543157) (lf 16980549875) (lf 107215269593152)) (node (node (lf 15944596496389) (lf 7453367388276404027404) (lf 15944596496389) (lf 15944596496389)) (lf 1035941177349128326) (lf 3219847) (lf 1080949679992307736)) (node (node (lf 1368227) (lf 7453367401470543560740) (lf 1368227) (lf 1368227)) (lf 138003407790235) (lf 3424585) (lf 95662612480046)) (node (node (lf 16174817425) (lf 1044936275868319800) (lf 16174817425) (lf 16174817425)) (lf 8121098345) (lf 107212047974416) (lf 891817738707189768))))) (node (node (node (node (node (lf 1138821) (lf 1044940126306500620) (lf 1138821) (lf 1138821)) (node (lf 16107700368) (lf 13154222148) (lf 16107700368) (lf 16107700368)) (lf 131957033582820) (lf 981891930814890000)) (node (node (lf 5033287691) (lf 111059801817096) (lf 5033287691) (lf 5033287691)) (lf 66524279119897) (lf 8121147495) (lf 13086933064)) (node (node (lf 10537312389) (lf 8560181039900245147660) (lf 10537312389) (lf 10537312389)) (lf 57729259970569) (lf 3178765) (lf 95663283355672)) (node (node (lf 303109) (lf 891802893421166628) (lf 303109) (lf 303109)) (lf 1126020317460381850) (lf 3359055) (lf 927837185985052718))) (node (node (node (lf 4630585349) (lf 127556167499880) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864371) (lf 891820484533469252) (lf 64325255864371) (lf 64325255864371)) (lf 68727060930637) (lf 13087211544)) (node (node (lf 86321394720907) (lf 909801898767892488) (lf 86321394720907) (lf 86321394720907)) (lf 138001260044443) (lf 8389615675) (lf 1135020368882270286)) (node (node (lf 10330428900450345598984) (lf 6567806583544469602324) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 51132458688581) (lf 3490077) (lf 105558217064472)) (node (node (lf 1035927981531652258) (lf 828753598149492774) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1876131) (lf 3162467) (lf 981883682867068980))) (node (node (node (lf 1105927) (lf 6567707497755597504520) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 1044946171472969802) (lf 101716973625493) (lf 101716973625493)) (lf 1657386792662171752) (lf 878304193596047406)) (node (node (lf 11745222791) (lf 738667310877016076) (lf 11745222791) (lf 11745222791)) (lf 1441222253865320504) (lf 14020102025499227553884) (lf 981863889643962384)) (node (node (lf 10478164982626875817996) (lf 81371108966420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 16040714439) (lf 3522863) (lf 1080977167783411736)) (node (node (lf 3959808043) (lf 8560172049193664806954) (lf 3959808043) (lf 3959808043)) (lf 7315693637) (lf 3342709) (lf 1135012667535720512))) (node (node (node (lf 1677795333) (lf 747672311108517896) (lf 1677795333) (lf 1677795333)) (lf 135801968418983) (lf 16846315699) (lf 1080971125033140276)) (node (node (lf 5570453523) (lf 828739303424589836) (lf 5570453523) (lf 5570453523)) (lf 11953940559313576148996) (lf 1958079) (lf 79170609152016)) (node (node (lf 2214830105) (lf 7453313358275015016484) (lf 2214830105) (lf 2214830105)) (lf 2007237) (lf 3473729) (lf 981870486714122268)) (node (node (lf 61026049777679) (lf 12348915768) (lf 61026049777679) (lf 61026049777679)) (lf 15638257831) (lf 3359103) (lf 131949449314376)))) (node (node (node (node (lf 1138823) (lf 891817740586237988) (lf 1138823) (lf 1138823)) (node (lf 63225610002451) (lf 13556744266) (lf 63225610002451) (lf 63225610002451)) (lf 7449976939) (lf 95668450738200)) (node (node (lf 11476770955) (lf 9127690248) (lf 11476770955) (lf 11476770955)) (lf 8120639513) (lf 16577781943) (lf 131954482479176)) (node (node (lf 3691192343) (lf 909804097791148044) (lf 3691192343) (lf 3691192343)) (lf 1663051) (lf 3490065) (lf 98960878764056)) (node (node (lf 125356406513826) (lf 909817291930681380) (lf 125356406513826) (lf 125356406513826)) (lf 68725718491165) (lf 3162451) (lf 1080959576134516782))) (node (node (node (lf 2483200005) (lf 6272523563778688778248) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 909834884116725828) (lf 31339638464533) (lf 31339638464533)) (lf 7584211023) (lf 878307490923020316)) (node (node (lf 79174300680324) (lf 1044909887320719368) (lf 79174300680324) (lf 79174300680324)) (lf 1126004372998013082) (lf 16980599003) (lf 138551552344150)) (node (node (lf 6107389979) (lf 8560054943508725055508) (lf 6107389979) (lf 6107389979)) (lf 51132458688525) (lf 3490079) (lf 113254932742168)) (node (node (lf 3825524773) (lf 134151559610406) (lf 3825524773) (lf 3825524773)) (lf 1892515) (lf 3211631) (lf 837769591349788726))) (node (node (node (lf 9597689991) (lf 6272631650169745866760) (lf 9597689991) (lf 9597689991)) (lf 1098979476296319124) (lf 1974511) (lf 981880387217866798)) (node (node (lf 1224988445433233416) (lf 6272640659568023879692) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1597507) (lf 2072826) (lf 7084252365015470014480)) (node (node (lf 10537353356) (lf 91270471270436) (lf 10537353356) (lf 10537353356)) (lf 1974417) (lf 3326259) (lf 131949449314328)) (node (node (lf 7181131819) (lf 909820590465564714) (lf 7181131819) (lf 7181131819)) (lf 6778560549) (lf 3449251) (lf 5771984968))) (node (node (node (lf 4899086345) (lf 7305676339897124077576) (lf 4899086345) (lf 4899086345)) (lf 9076653868811560468630) (lf 68727597867123) (lf 1135014320964337722)) (node (node (lf 12013723795) (lf 108861046964236) (lf 12013723795) (lf 12013723795)) (lf 47834058006599) (lf 8658067521) (lf 1134986279256653840)) (node (node (lf 4362346521) (lf 111061680865316) (lf 4362346521) (lf 4362346521)) (lf 12618104422856248672326) (lf 3178821) (lf 927827290380402716)) (node (node (lf 16040452267) (lf 882806688208945208) (lf 16040452267) (lf 16040452267)) (lf 16577781927) (lf 3506559) (lf 138546787582028)))) (node (node (node (node (lf 1204363) (lf 105014367191076) (lf 1204363) (lf 1204363)) (node (lf 92487031319406406267060242) (lf 127557442535506) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 7449960491) (lf 10939367448)) (node (node (lf 13624369291) (lf 882780299929878536) (lf 13624369291) (lf 13624369291)) (lf 12886417590) (lf 13872528070710259515496) (lf 13086933068)) (node (node (lf 12282159251) (lf 1044912086612508684) (lf 12282159251) (lf 12282159251)) (lf 50032947060747) (lf 3326229) (lf 1135006070465789976)) (node (node (lf 1368103) (lf 1044925280483508260) (lf 1368103) (lf 1368103)) (lf 778327) (lf 3473751) (lf 98961147363380))) (node (node (node (lf 10000343173) (lf 7305541231908302716936) (lf 10000343173) (lf 10000343173)) (node (lf 11363716797751741530132) (lf 1098986069003436100) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16175194347) (lf 107212853395484)) (node (node (lf 3154255887) (lf 81373255860236) (lf 3154255887) (lf 3154255887)) (lf 516151) (lf 16846119099) (lf 131954482544752)) (node (node (lf 14698127515) (lf 101165002326036) (lf 14698127515) (lf 14698127515)) (lf 59928551661581) (lf 3391789) (lf 8053653528)) (node (node (lf 7046897703) (lf 97867943788586) (lf 7046897703) (lf 7046897703)) (lf 1990851) (lf 3441009) (lf 1080963974181027894))) (node (node (node (lf 11208351879) (lf 7305649318299359805448) (lf 11208351879) (lf 11208351879)) (lf 31339772796967) (lf 8255332403) (lf 1135002774548742190)) (node (node (lf 9731956877) (lf 93467883945996) (lf 9731956877) (lf 9731956877)) (lf 680003) (lf 1007735) (lf 810727102596153360)) (node (node (lf 221199) (lf 93469494558756) (lf 221199) (lf 221199)) (lf 50033618214931) (lf 3359035) (lf 810733702887145500)) (node (node (lf 1053944578863022218) (lf 127555295051826) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 16443547813) (lf 3187075) (lf 138546787221576))) (node (node (node (lf 79174032212100) (lf 9002812823478508863496) (lf 79174032212100) (lf 79174032212100)) (lf 3825655833) (lf 13724918087124272316468) (lf 927848738507571264)) (node (node (lf 14161436819) (lf 9396125708) (lf 14161436819) (lf 14161436819)) (lf 98531217821732469624815622) (lf 3162371) (lf 864776894657298456)) (node (node (lf 352291) (lf 11006738468) (lf 352291) (lf 352291)) (lf 51133398278219) (lf 3342661) (lf 1080949680529866780)) (node (node (lf 12953444497) (lf 909828285973217336) (lf 12953444497) (lf 12953444497)) (lf 66528037642341) (lf 878287698908119056) (lf 860277697908342792)))) (node (node (node (node (lf 7158066364012550996100) (lf 778332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 15570141288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16846250155) (lf 13086933016)) (node (node (lf 42333143965709) (lf 891787499184635912) (lf 42333143965709) (lf 42333143965709)) (lf 11585104751532957843482) (lf 13872528070710259417144) (lf 138551552344140)) (node (node (lf 18143619751945) (lf 7748371182666264117268) (lf 18143619751945) (lf 18143619751945)) (lf 99740291233317385788735498) (lf 3473689) (lf 100063611633688)) (node (node (lf 6912663591) (lf 1098968476817391652) (lf 6912663591) (lf 6912663591)) (lf 106994141370981130044981282) (lf 3490139) (lf 1135006070465986612))) (node (node (node (lf 11074117765) (lf 630578721870413832) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025331) (lf 108858899660870) (lf 134702591025331) (lf 134702591025331)) (lf 16040714415) (lf 810743601377476654)) (node (node (lf 5301985295) (lf 90169349013516) (lf 5301985295) (lf 5301985295)) (lf 1564855) (lf 70926889558125) (lf 810727101253746704)) (node (node (lf 1286173) (lf 134150351650836) (lf 1286173) (lf 1286173)) (lf 12322920488879339913230) (lf 3408175) (lf 119852807847960)) (node (node (lf 7046733833) (lf 127554758180906) (lf 7046733833) (lf 7046733833)) (lf 7852597349) (lf 3539313) (lf 927847081589669952))) (node (node (node (lf 13356032135) (lf 738665112927502344) (lf 13356032135) (lf 13356032135)) (lf 101717107957911) (lf 16443662515) (lf 107214463926324)) (node (node (lf 1187981) (lf 97865930522636) (lf 1187981) (lf 1187981)) (lf 1728707) (lf 2056439) (lf 864770298124697616)) (node (node (lf 1269903) (lf 97867541135396) (lf 1269903) (lf 1269903)) (lf 2007251) (lf 3350935) (lf 864776895462899740)) (node (node (lf 7315218445) (lf 9003056040948131495986) (lf 7315218445) (lf 7315218445)) (lf 7449944167) (lf 3416479) (lf 119852807929928))) (node (node (node (lf 1006739467) (lf 8560117987306438590472) (lf 1006739467) (lf 1006739467)) (lf 35737953542169) (lf 16980549861) (lf 1135014321366990912)) (node (node (lf 29139004497941) (lf 882782498953134092) (lf 29139004497941) (lf 29139004497941)) (lf 126457193447558) (lf 3227907) (lf 85769960259608)) (node (node (lf 1400995) (lf 8560172045895129923620) (lf 1400995) (lf 1400995)) (lf 137453652033738) (lf 3162443) (lf 927837185985019950)) (node (node (lf 12886327440) (lf 108864805060676) (lf 12886327440) (lf 12886327440)) (lf 7584161865) (lf 89619861962768) (lf 909832137216704520))))))
set_option maxRecDepth 524288 in
private def p14307 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbbc3d14aa38222049a550c4ef05952a7e09b8384952701bc0694a9187e20bfa2f7c12d071a12941bd45cf8abe178a226c4a70b9e10c40e385b3151a155c2f781e8888f113426a8446951313d41654a878a1e15a253dc50d01a529d621782ef067d29be2b585be94ab028c21581e2930714842b445ef82ae0a7a2f6c3ff0bd710bc22545e981c201e2297c43303d50de625283788327064c29745038a0614ba2f3ca89028d16b60ad85ac8a2314442df45df87962aa22d1c4a50b45177605c80d28bb300e452d45d7807a29ba2e7c4ed130517261e28a748b870cc4550402d866e00b221bc027154509e6256843684e709e413943cd85660f32174c2d105d116ee1688a928b4b00c454f45a3872a2a1a17ac2d305e9167e0188a7a83d30ae40f4431f85aa0c7a2b6c17114a90bde16982f684b70adc12d41eb857207aa18dc2d50635085e0bc8216842b05e410a42c985660b22163c2b3058d0b1615982c485cb0b44172437b872a0dea19ec399067914ae2b6852a8ad715b42b545478ada151a288c56d0a21056e2d2815a8a4f1694293458b8b4a162a2afc5a50b3d143e2d2850e8a43169429040038abe000a2a7c55f0a9d140e2d185028b23168c2c845b98b7616e22a1c5bb0a85154e2e785528b2b173c2ca457d8b9e15f22d8c5df0bb916762ef859c8ab3177c2ac45518bbe154229bc5df0a6d16a62f485a88a0b17a4282459b8bd2166a2c9c5e90b25161e2f485868aaf17a42ab45af8b62170a2d0c5b10b4116062e48580886b176421a45a78bae169a27bc5d709ed163e2eb858e89bb17ac26e45ad8bde13722d5c5ed09b916a62f384dc886b16bc21a439f8b520e7a2d3c5a7073d14c62d6839e8a5f16ac1cf415b8a5e056a296c52d02b514ae298815a8a0b14ac0ad40038a0a000a281c503000513fe27f800289f713ec00144f789ee000a14ec2b505390a7e15a829e86f30e541bc436f872e0dba1b8c39706e10dce1cb8372867f0e6419f431d85aa0c7218cc2d506310d6616b83588e330af438c4a8f87e22a420c6c17b031911a616e8a8e81ef11a407b4a8385ba2a0a531c2d114c5297e0bd8a5e95170b745454a5d808629720fac2c103e9063e0bd818e83a305fc0e841d582fe07520e9c17f03a50c8616e832084d30afc134426d857e09b2137c2bf04dd0ac615e82b085570af415542a9857a0aa20d5c17d0355069e0be81a6835b05f40d641d782fe075a10fc181043d0d6e16f835a834b05f40d242ff85b60bfa135c2bf04d5088e0c08222843b060410e4221830208820ecc17f03b10bf616d82fc85f30b6c17c42fb85b60bea191c2dd06450c9616e8324849b0f5c126404582f6011228ec5cf0a392ab601882e69557040c54e82e68a67173c29945998b4a16622aac5cf0aa92aa623b82e70b8b064c2e2451581c609da063c5150b89031606380c5003d0b9e16882e6954f00341d28190954b0eb400a81a895370e840c845298ada14a238cc4b1055517362e785cc84f30a3c13c828b0e310f9e1f3840492172124419814111151ec61ec8a9a8e3f137c264427785a200c40808a9d05cd09ce13b82728af71cdc03586ec855b0af41564277851209dc3d842738e3e09cc39543eb87de0fac274421382f2084a29ec17d07ce069a21ec57b0a790abe15e82ae848704d40a7419582f60f5c1218194887710f421d83ba91ff1b8c04e876091fb23f448588ff06522452485c8fd12160c9c4814aa3860e0f04173490b865a23f6487890b066623f2550c32f065628ca016c02d05d115d60bd8aa085d30f1c17441938b4615d2022c3d9008a064a28ac5a30a29063601f818c954300fc0ca4a9f85a20cd40a08a6314f62a762bb85178abe145a54dc04503212a661998335107d12e61d483ab0971294e1f88a5282c7138c27084df034609bc0b181f4859b0aec1664a9788620ae405b81e8952b13b425284270712131c51bc4490b6b17742ef85b4930710c42148448879b13bc164424d82f609341e645498bae15221e6c04303250f264c183cd079228da4c1c981078a260a07bc0f706b5096615b82589527009c1724a9184ba294a547c09106412a362f4853c816b12b425583ba816302c400380b4835305f40d44a8b81220c8a529c17d14a52a260ab80d0950f04b41bd4a858862112a0ccc431033207aa541c09106492a061e98a7f807e064221bc43709d129f615e84b709d129ee11680e3020529e606f80ae94ef164c2f4851894eb130423c4a6d806a29b2539c13f020529c616882e894df02ac0a4816494db036c0574a6b874e0e8c0ea45018a02170c23c4a6981c201da533c00f000e299606e807494c70f2c01882e894c304442448127093e14842d285d294bf0f4c0c7407b811e02aa03cc07b000a01e2075c2dd0842026419140e981d603a40b2457f83da080a2bdc5e90b6515e62eb857e89f313e42bc42f587c20bd22a5c5010a9513f627e857a94bb05ec123818c85d70b641754a5b82f606320c8c17b032129660bd81948a1b16ec28641178232045c00f4a57895e04dc1c14a55816e034a529c05f035529462ab85e90bb50b2e15982ca949f05740a748b5916a27e419b89ec916b0cc419589f2905300ac47b8335143500ae19b833311e5009613f82810c4d0086527802b0042009445a402b949e210c0158828949f008c014802f1055) (q (ReplayFast.packedGroup 6 0x2604465832b131d2af6214842b0fad2ade02f81a895430e744304a9b89d611cc24d4a978916043c2d64a9195821622532c0e9021528a6182830714510d6e078835a94c3064c5314a0f8b9a16da4beca0f12fa0cc44604a0f866e0ca446249df811e02ba10ac45501c60852412c0e31049277600781d4903b02540ea43c187822072254c0bf158904be09784a8929705ac550402d85a200b221bc2d1086d16ae1e085aa84b3122c12c4403875a0e94201405d80ba0bea4a1c3e905f903060608164926724cc1158229128524ce499823513b924d64a589df046a24d24a5c22b0452252a439c4630441187e0b781248c3b187430f83ba90a305ac0b8816f0d79211e42383330652283a423ca03065a2802421c08f03ad209e27084c8904b1154109481d86022ab240dca9d0205206654b85cb8b26172a40bc3d70492063a40ac03500a629921e7c08f03da07421acc37706b20f3a13bc03105ce15bc2a480e30426096c13b4813811e0752408c08f14f1203e0bb83bd15bd1ff613f8779024901ee06f807a8b7700fc56b45ab860e16ea122c04314b503b622f80ed048a08822c0c4970b9a16aa27fc4ff0b021ff2406c28f14c10c66208832d06ee0c62280c5010ae504060808576817b117c11040bb817602f427b457587ae15d2405c26f0529031e063847883d302fc0f4480985f60be400283a105d503de16f80f6900f0dcc182849e855f12dc09e82ae900713bc2528abc88af115c25382149003017c54843cf81060cbc1e7459183b621ca1cec39d045608b4421439d908e08d44284359873a0d622a6c5910a990dfe257837e8fff07541d481a88ffb020c20887fc899712c426547fd86620c6a080c51702011fee1d183a106820bf43fcc00f06451fde27e849a833f172c24f419d82ea06740cf85028db705ac36d47af81be02c229ec0e708b20d6227ec56b0ba913e6279849b0baa15ac16444e789e60b22211c009002e02ba1ecc00f015d0f3e1bb831c85eb0f6453f4033903214f4019421187620762019c81900660afc16081a5000a0afc1608a9b034d083e0028190806713f4019820f07860f04406420f904a0f3c40a403389fa00cc40c41ad81ba00dc03a4011857a0afc1608011034900ce15e82bf058200cc0d6820f0023004411183ab034d083e15f82c1034906b615f82c1101620740d281ad07520af4160800f03b2077440d41ad857e0b040d34033806620544138ad303c2201a019c20f042200cc55b87fa806700cc55b8802806706b40198adb156e0bd43fe84f9060215bc172833310010bd656d82bf058206940d38ab7008e003c1d487fd0ffe0c8c180833b05e906b618784e3057a139c15f82c10f5e0ea421181ad001e07423d7c2bd058207740e98ab70ff108461078ab70fed083e56d82bd057e0b040df81a5034e20344078817008e003c1d483dd004e0c1c0ec8809041e2044191833b05ea13e42b788130b75083e20982d102f20af415f832901120b942b785a709ee084410787ae90270ccc40944fd903213f416082bf0742069a56fc4130b4d2b761d4832289fb206456e82ea89f713f427d4add857e0b0400281a495b70afc16083f100be06b229ec2bf058214f256cc0df04092b5e1eb819095ab0af41608ab895a70b0415d80df03fd2b3e22f821c9573023c0e842f7860a0f8402682f688ef115423b4ab7857e0b0402981a488c7119c23144c7894e131a557c489092d2aa605f8aa8870704f425b8382950f2a1c164429d8256129c14e448f891e09ba135c11109120dc208bc117003e086c135425b84f6043c245825a881b172c09584a7081917ae1fe85ea952f122424d40f591fa170c5158337148903c607a80f102c929d60b784ef04fe0b22535c2bd026a05923d6c5590ac510362ab829e8817102c1d0840c8bcf05a428785270bcd1ea656780d08f4f01b409347a3894a131a3d0c2df05ba0e022f2c1c7152e179414f479d826a05323cccab70b11051e29481468bcb156429f43e38256129c2f281468097012c1f185028f2b138c26747798a3a1594164475787ae063a38aca5b031e001c53546db8596051c29385688a2302e406844d589aa0d3c288458787a61022288c58709aa1ea4288879509ea0d343d0842f0f3a10ac22485bf0ad62a222c3c5110f2a05bc38a451189aa1e741a687a10f321ea40fb8779017e0ffc21584470b7a162c53a87a2833310c40cc843d0891135636d87570a220d2c3ce87990f4202e426a81710f2a1e9c284806f0142033a26ac0b90142034428485870f4e1e5456587ad1572135455747a78b0e07e43d3877895a304dc0a745118db614440b687148a231e743d486db014210ac3cc83ff00de111c28880d4959f14342964131826204140a64acd89be133a565c4ef155d2b2625884ce958b0c44554c4330679118e23184e883d310cc0f447a788662aa23abc7570f3a2b141c7838b0f5a1e9c563c4af099d2b1636d87570f3a027c561c0b111e52b062be830a957f04ac253829e957b0b2c2638abb8b62158a55cc33d061e0c443d38a9f895e2a7a557c17101422aba55bc59506e529d61a6879914ea1e82254c4a906220dea55ac2c91567260c0934ab1817e0cfa1c3c4b7070d2abe1658a8701a129be53784488b9f109c276838f025a129418884c70b9e0dea2f2c4c70a5314a42f24aa9867e) (ReplayFast.packedGroup 6 0x19d40f6842b0622263c4e780df03b6243a4d8c2dd153e19e4070867508560c444d8898f0362229a57ac7a10cf12bce16c82dd01ea19d2115c22b0dfd234e13281aa917722ec0df88d2955f2abc54843f189e20ff41f84add85ba0b7c1bf4aaf93ba1ea2548c675003600340578a5185b20b7407a4a2782120db2456c3771159277621f82db05ba03241a449c982ba05324e3ca1b137a07744b947a1826e1e824beca31112e0c1451348cb803600341a780ae903725f4465442195222562172c031066a206c1724099813210840ea47fb88a2102a3a9c7fb06820bac002800715ba0bf2115c22b046a24c237fc93f0452276a36dc4630445054e05186da81ab1d4c1c786fe819f033c0a980d48a570adc087852a938b13bc096838d0db51b8627686e09303028c21681e292f7069c0d283a913b9258e51181df1385024e0e8809314a1251e141828f09a919ce33a8673003d186630c8617003d0a0614089630e850a06140828d0e211de60b78778928b197426a866115ae198a109c0e7042503a607481648e530a2c39447cb8e9e0a243e547f5885610b43fa4405875e0e9c202491d87420bfa481c17f155d230646089c91302076c481433f88660cfa040c177010213da1e6c4ef05020f342b2891d0ac51ea60fc8350896b04dc0a6413b816e1ea209cc13b0271051e0a384c4827304e400f4387827a0e1a259c4b3096a0eea436c09114d9203601e80ae8fbf0244057437b872a0e5c3ef421388b2084a18ec4110639014e05f837a807300e4029807687e305b4035880c80bf017c1f8485d801600640574855938a271c182886c894321544bd84a090af1c3c03586d687e30fc417e485590ba215418088568d7f01c403786be928301ac37c4465928e2504193894488c3119423084e888bb1cb403586e288b7117422d84e8952705c45494aef82e20b2a297c0bf0a5d136e1fd890709b6127a543c171150d2bb60b8806b150f2a1c0694933822224ca3d3c16d0f4d260e4c188fc956f0be433e8ab187da13a2557c17d03e926161fd8985120d2a8602c82fa8d9f0fec21886cf155d10f62188449087a07aa483c4f1120d0dee2198aa906f607aa517c42f09e20fec22585b70b7a16545174a6f950e0342517c58b154113f627e82c692ff0ebc4bf46cf941e112a222c48109a10dee2c58544867b13d453782c682af0c4421784ed084e0e2425284450b7a157c2c5837b02ae0cf21c2c16d0d9d09ee257838484b309ec12c495988662ac24a1c3f1156d066615c8198868f0d1c4a148d992b223643e4495985160a3c39348d985121d0a46bc8d7145d230646081e103be2562460c8d903ba230246bcaed117e077446b4aed83c22bba574c9ad12ee06cc50f49b392ea23d40ed89be919f233c4a9486790ce2ba40df81b11365233e41788cf15da25324dac9b5116606dc43449b5838206d44da4af19102269c0dc89fc919f07844674aef83be255a576c1df117520be576882e919f06c44674aed83be0784427495392a626d44cd81b11165254e4a9885f036621a24a9c1bf12a52bae43c89a503722792457c837060220f20cfc3fb09e2067a433c86710b606cc45748d3919206c4469482d905a06cc41e48bb919206e445d4ae9932e06e44a84ae595ca0a5a4a9c9530372266a573c25315cb0974128486390e206cc4314ae388a611e24d1c9a3111a214c0d988649347268c4ba81b9129d268e0d881bf1355257620083ff0fd925364ae81b9037e25324aec95d0362268a417c82f03ba20aa467c1dd119d164641f859110bd177e01885de87930f1c1e44ae189c2133a55fc8f503c225d2517c8f71382076c4bb490787f6112a47ec4f50591170e181890681eb23f407a85c306720cd45174a3b82120542370c427098d1b5651d8abe8d9f05bc0b386ce84ff1b5413f86e1050e1b0213fc27f05021b2a36ac4d50daa0a3435f47b5866a243233ec3e905f1196e52383271469184e088810f0f690096309802509aa0a3430846138cb619f4143861295bf10641914adb87f622bc51e830314612b16046808b02c92a8624482ef158a0dca1b8c35306e129de20d81d494a302540b24807851a201a51dca51098d2616507849c92ff004c17e496182d60b22220c3ab07621102403c111091205bc27983cd12c215942ca85cd100d258e13f84d4828705140a1832f15512076155881d05591fde1468a7508e61fda134c17d030209a23ccc16d0f31134e006801b0165067e0cf8ad689432614181897e833f12242c9819e893b1284269849c926b122424f4923913628ec1838a24867f02fc08a833e8a53129409684c50a52051248ec5cd0b6212362398962867f0bbc246833e8f3301b453b439d8f322474182839c8f3324d4491879913390e761ce8aa092c7130c26b849a8f3308b411a8962867f1e6419f4a7782222b5c53b812695af04445694259821e0962569c2ef126712241b94923926a248a48ec93312392b160ac833e95770f3455d87a292f70c1c182897a81d303a408d48e3891609ec24f48b5916a23ac471832911c92b0645988a5066220f2520c91712060c044844877916628d41818a40909b23f42e18a47145a0ccc521459d8b3a158a1cec183073a21341148876956b1cb43de828d0fa91ca6147872893131d2c177874692c305bc55a491d9312247411689609197))) (q (ReplayFast.packedGroup 6 0x281c1938a1a802b05bc47e400d8036189c012860902da00342e7866b0caa02dc34886ad00da0444069850b0a3a02ca006c01b0c4e0094304816d001a1a944ee865506961adc3488a8900da15a4287856c801b006c01286090c4e033456e86b3002a003416d82dd0d5a1a4403a806d05de0c5c44d40258036033456e86b305b20b6c16e834f069a100c34e86910d4a1ab418882ef144a0bc451c80dd066a241200dc01b004a1a5c4658a50804b0ecc1d6801b019a0e941db861d0d0e2b7435486ab08060fec012801505b2003416e8075069a037434b86a10622290c3da8a2c804b0334343840315ba1aa416c82dd004a0d3434b86a106220bc445283031459009616e860505e601b4452401d81be054200dc01d0036009430840b3824e09c4166401d803a009622280cc803b006c012800d003a042c31680cd05b20b7416f8add0cca0db4236865d016617ec1a786670806197c1a683fb071619841888a428167165c33089dd069619040928666804b006c06680b30c22009408880cd016619740c987a70bf60d3c1a68667033e19820c9c65d0a32147c29085930b72174c4a2834b0cce13c426d40b385b20b7c2408a26804b09c41668024803702cc00a800d003a006c30c82d905ba29e407a40b382221224059866b02de13cc14382d905be0b243fe856501f2173424d846d06d902ce11280cd076e00740598237029a272409a8221059a0b0c2e78acd032508de066821786d613420c9caa51015049627886ce8167064c0928167016504961438111044a003400e810b05b20b7c092851b0aa20db423681850471064e07f80b380360b6400682dd016603d431940d7905e1642066c0cd032619a435d86290cda0edc1d2848305b20b7c06b866b09e605bc3fe80f906d9035e10b801b07660b0c2e781d503260e9400680cd14b219a41db8483052a06144ab801b07660b0c2e781d50cb20aec006801d038e19bc11b810b026a0aa412f80d702c908de16f82d906d9085e00d83b30586173c0ea81930cb20e9400680cd14b219a435d8629050e0b7416f818512ce25544b481c70cde0e1c35a837712d5064e06681930cd6085c26a86110cba201c3314217819a064c3358025074a003452c83b70906085c3138a750aca147416c82df06da03e435681110c3d085e2778217046e13f454d4237876e0e941d983ad0912187210bc47309de0b3c16c82df14ea05bc3fb85650ac20f3426b8485090e122c28e85530aae10941e4836d01f2187c11c823702aa04340b981dd073e0a7c2a5821683270e94066800d0566006c1d982c30b9e075452c81928567033415987a10cca197c1c4842d14350ace15983a5001a033452c801b0f420edc24182b508e61acc057869d03fa1fd418ac38914350ad600d83b30586173c0ea89c312f2077451142b3874a00340668a5900360ecc16185cf03aa235a06bc14f0036003406b80ae8327134c46b40cd8ce6125c0668403032618ec318863907f618e416c82dd0c66109c32d8a4c8327100c15a82cf05b20b6c16e82df0f4204241b682b30f3a11b4253839706ae1a442f986870d121a0c1c4842708ca293451f8a33149629141f983f707820d5418a819286af0d5c2c0842705b2140c51a8a3307f60e24359450385b6166428145818d3a1a5c32683fb091216022ccc2dd07120c9c35983fb148d140e5268301147d0e5e3d082d905b61a3c358869b071210b43178a4c856b13b427586b685670acc15a82b90b9e1e743234357872e0e54354431785b60b7c44f837711390bce1db83a507660b641d682db05be187435686050d561aa403683fb115a2b6a178c2d905b60b7449140cd85b60b741a580cd069e17dc2fe86030f42181c30082f10c0903361a583b7003a00541d2801b07660eb400682db05ba033430686150c361e8430e86210c320bc61778311071228e2066c0cd0696005416782d9001a0b6c16e82df00ea166431a86a10bea1a143d0810900da1a543518389114622ac44f884b112e0c5c18a835706aa0bc4179803105c6140a2ccc2dd0b3218c43d086890d060c441c4806b1145166616c82db05ba01b42cc82ef0b2e224c44d889f064e1a722ccc2dd0c6e1e84354869706220e24451459780da02e40b6811115a629ec2cb44978ce6005416c800d05b60b7416f86290d7618f43d081090d6a0db423686930d5e125c35c834b069e1a9c30580750d3e0bbc03683111135125e24484f107f6125c2e985d10b3216e456b86a713ba2a1432c4673827e19d4339869e8ceb04fc00d800d016619d400e801500360ecc006869d0c321a0c34b88070b9e075455388d68ceb04fc339c2d905ba134c07a42198432093a336c1110d5d129e25384a50cd90a763d6829c8ce307ec03b4585826a0aa218fc0030b0a0c7a326c431085e19344ee86948cd72bcc06f8a908c5f28fc1808a328b9f2774557890f0ce207dc33b862f0cfe263c33d842f09da173c3358675071e109c51b86e08b9f19c4557890f03ee19fc4c7867b05be0b741c386790c5e0054006801d0036277433b85cf0ce5263e0fd8aae8ce32abc0fb890f0c5e277433b8aaf0cea2b7433c831107160b6416d82dd15e628ac51c80dd11460c0c338490f955e07ec55781f7121e277433b867f0cf610bc33a8a9515e9243e55781f705ba2a7c33c89dd0cee07ec33d8aa71362) (q (ReplayFast.packedGroup 6 0x16d42234235846a25921ddc0ef04410b06470896503c2279a100c2c103ff08040ff42ff957e287a0bec17d05fd08061a7820082fb12e40be42bd80622aaa077c0ef0775087609b814a81e703cc07782bd04390f264ae83e885e30c94150c41905e1082e10583c90f210846150821104450fce39487ca85d30ba427443eb87fe10043bb43e98faa0ff43e943d98ee60ff43ba43d5897200ca009c4ef0025061e1c48186850f00c4143417f871205fa1e6c4f50bd90a1623382848067065c019431f85aa0c7a134c4f10bd5045e134811687930a2438742138a7a153410943c1865227da1ddc0f302c90cae19889f686430c8441c8329107d0c8619b832b114d083e021824114b506960d3820f034902a604b8320814f029c054801e877312bc27443b387660ede1db8975037622321dbc1bd0382214a1d9c9e512ca06fc43c41b7836e22340da89aa836f07040db8864835f06bc4b2894f036e25d20d7c3b3037a06bc4d543b589e60b1a019c03307d50e7e02e8943091e0be2145c39f0e4a0a2c39b43b3934a06cc4f2413982720e021d8c973111606fc50c4285854a03cc111427d928e0ec413e82850e550ec626a828f05161c3215ec2bd02c90ebe4ba81dd137d0eb64dc896503ba279a1d3c1df137d0e9642981dd10d50e7e14782890f89074e20f81d2872f107c274439587aa0baa1c6c37903a10e1e503888f060e287a1bcc2f905f6083e1d0820e86b726b444781b9143d0c1647089e703be26e20edc3550166077c16c402b93ce00ac4f040d783b6035c18289b286b3116c231825086af13c424f40f1801e03c202bc05703490d561aa88af060e170a173ca5b031e0014173435591f624041828834862f099427442e987520ba2180c8eb11ca0cb447342f382fa0bf2178c41d09d10ba61d8849082370e8c42140f1802e046a074c16501d2046c078836c818f031c08142d990ee28a444c8301114102ce42a82d9016621ba16cc301060621c2159c2b313cd08e605180a10da1074611c82d913fd06b604781ad03a10b9e1d081aa85cb0fbc46942b38566287a16fc15f02990b76572829885b701044ef42d994160c1c442423593d208d449b42cf92ea0c1c42942b5846625e2113cac5015d076e11382b51212076c4e642b583ba078446d41d9854e0762113c8c3130e077c4ad420d83da026202dc2270419015e02d805702c90ace0e0888e85630f2c55642ab845a2092143c59f153a064a141cabd0fa610b43f4428188c20d6a12cc3cb04b1096e11d818c84b308b428a42578af2163c1ac420d84ae084a105c28304fa1c920fec14105c904065318031020101de14087c90e4e0a1c3c94035806a0f6403b41fb800a0f620e7c1bd03762b020e6c3cb0666130428082e8833b027c2f34189864a1074267418789de10b455d417f89da109c3d1417d87d22ac2006c00d096504e60068138822f003408b417b801a10ea05ac00d0169007e006801e82c300341dd415d929a218c427414782c213a20a2c0b91525031600681e50016031209ec2b7152d039e275848c810f05fc0bd88d701be2172039c3fd089500662778aee802702e4543400b80e6021c00980e710ba0ed400c8323001503f645d882d1055039e1da808700320c8c06f800b874e002c073401380e605ec1d3817d075e05fc00981fb01be038420388ce802701cc42e86810bfe004c0bd817f001603f4338806f01ad03f6043835081f70a245764087819210fc481407381f601cc0438ad881f701cc04382050c960ed41d3801900160d3419180e785d603d2043c64b069e17e4050808702f60e9c00c83b502fe002c228834b0c920bac4bf83231182206c520832903ba2372043c34f10b901fe25784cc80e7183c009817b001601cc04381fd01f617e2039c01302fa05fc005807f134206c443580e700e501fe0c381890be201fc32280fd0c86073c0e681dd027a0514106820b033905160c089d8827b183c009817d0016039c2fc807300d6219207ec2cd052218fc0c280e701f904b62768429098503f62fc801302f6002c30780fb80e601ac42940e78ca605ec0be817f03fa1944202808707fa268c4df81db01b623d2043c65302f6194420283fd12e901fe2f8818102f605f40bf813d0b0a193c3158395025a0ac4159865705520aac1c684a502ba137c13782cd0c8609c415b86530c1e13ac2458167021e01fc236846f08e2094407c81450a4a148c28e85550b3614142d4812304b2096c2d18379010e105403380e7033901fe0c0817f0b0a18ac15482ab059a183c0be815d09be09bc32182b30cae194c138813d0c9e17c40878167091613ac15b84a5071a04b41ca84c50a52051c2f085e30bb603f407d85550b9a157c0ad85a904b2096c24c85a306f201fc20a845907f20672158c18102fe16141dc83a70c7e1c64154865702be0ac415a8483030205ec37f8978856b0aec0058a64856318fc2398652827b04f415842b3830205fc38c42ad85220b320d6c2ad0552107c40940dd926a172c499405183da0802027c1ad01ba299c028804f0bad0ac60c0817f096e0ac211cc23711060c14502423786060c04446419f82de260c30f419387960b9a0a9c30513d5049e2ee81258a1a159c162410b90fa0c0443f40cd86060c1c4fa40b3860e272a03ac47108de2982012c12d0716054a00dc8471426) (ReplayFast.packedGroup 6 0x1941a780df01c21fb400e87f50e9e01c41a687f103ee1fec10887f3067e0bbc3db88a1055a0162034c0990fd901960fb80e101be1fec108834d069e0b6c3a086250c461d1c20089890e96256424485890b1a10842be85950b9a151c034806506122b4c1b7852f03d20b8c089819b036a072c0e48003093a114c29842db8ff6038420082bf80e22232108c34f0f061e2c384878f080201c404c40f1951a14bc0f4819701e10266560883d0132084215dc3ff085622ca154c2910ff61012039c4f100e502d605a84ce854f23d419c82750ea628f213ac275030628441988329065a28c448980df05b60d0a13aca1106520cb451887b1132d092e06f815e847b092c11e425f89e213b43f5420582ce05a40b586c0833f09d40cf41a7803a02c201cc0df007104e6048803f14f103a602684fb05ed013e40084191542121a007c201034e2034046808b007a1f7c0438361001e04e4047804f06d60da40748ac504be0aa410280b1003a05f43fd81d0840b023c01e87df02be11bc00d845c83a728cc4588303147d069e058880d011e00f43ef836902be042416683ad003601da0afc0b10212063209dc9d90982275209ac355040d04164f489e30982279a079c03102062a7453840dd88c603ca019c4df0066069a06cca63046604142b940a984760974173407f87a60f94204401d89a200741a5821706be295c054834f159211f4240807f06ce03643ab85e903fe0b342678451052a074c1cf801b08de02cc22e40d9888a00741a780d909a215d41b3843906961ea410b84b5029a2b340838499003601dc14c83ac81b3085c0a8407f82a2108c110401d842e05443ca801d00fe085c25a81070036085c0a6815f13922b3422284cf0956007457084b5020e0d2440080d90932121c176834d044e00fc5628a6d094604d409484d108da026c2378205059a09c409d80dd0de201b43a040dd81ba1eec37985e50f19037620f83fb09e21e2406e870280ff0d341b38041104e1c7c264807f015e07ec27182eb08ce11c200ec01d06a1098638587070e1228bc382413b86f6045409d87350d861c842f2870082770a9c09d86eb0dda098437342a78f0a1e043c1826189e20afa00ec2170039007e0a78133003d02a623480a9029503ce13080f281b329ac19040c788aa038c063409582de122414684f8806f00dc15d80d914ca0aec0fb83f714ba235a049c093054e025420d881c806f1fec01b803d03ee010c003800508d50a7614e894a8547120403f4215845a0852111c1ed082a1c520d3c265034d087e3b180bf0ea903be00e80ee84230e9c50f40f183be0dca077c4d10772037c148834f01de03c41418a1f11ee0fac05183c881e31ec41a6838c81df07dc128834f069a087c06c80ef0446036406f88d704220a8c07843b989a2037c1a6834f07721ec411d838d050624f451189d911ee126e50385a514350ee61dc8296892f224450483071441123e1d18322803f021c00f441f886226120eac41f03a90fde527824301250e6e0d6813515710bae48e82ea8687125c52642e98fea1fbc21487ec81e303c41fb82e903a90c861dd826e822b184c39881150e350766190839a828f1f941fe87e2812f0d0c04b848f028d025604a8147083e07621f5c3eb0ed60ff43b44499828e0a9c1cb4497932e07744e84491812e0c8a247c37d06490c5e0f98316891b08b45104487900207d420c867c87870f2c2804165840205921dfc3bf13360f144ce43bf87860efc1de899e890b1da41c787e8880b235c20289a284230594077821088d7268c3ff88d6835306a44d144419412274c1168938827705b409d43d583da235a1dccae713450eae43380fd0672254a1b9c37311e90e6e44c8895066220d21b9c83303722342065c08b01950cf648982fb907606fc46342b590a21bda11ac93b037e246a114c2350906050411488de846b25cc11489d4818303040fd4211812a08420c4c2bb077101d61688074820f02440c441058b5e0e6a00fc107020a007a118c93713c60504470422f846a08bc15a891a845f08bc118893e85f3136419e42bf8912044440c8372854b1d741c587c080bb0fec2238a0f06ad016615f82f9073e2adc02e82fb07560164152426184be0984152814702c908f61b0823d08d50a960b282a5077506a61ea81a88703222c501830714310a161fe844680af04dc1c040118022069c02b8285006504ee15c813a86b3027c067421f88820d62079c0f3043d120e4b9891b028222fa23dc82b0382232220ec41d151511d654c8899067220d2238c08b06910d560ff844f03e908e611c88fe82a70b641aa8339066e25f2085c2f905f60ea43fc40cd82a6033408540b385b202cc0ee84a088df0e94447446785422a0a232c337112d0e5e56a839710850f061e08451036d054e4f8815310f51186216883e88b720a44768a070672280a1e0c45115d50c9e193845b06660f02193c9f313f60c9c4fc416188fa11fc0b0445b93de0cb44f6445980d621e21f6c05f07d9112e49488b703be24f221fc83111d206fc45e443b8372269a1f6c2f900ba0fb41364419887e1062212c34f0161106606481f4882b07b420282ad03fd10160f6897a88071cd41fe8736873711ec1cd847487cf0f4c1f343f9811e0fde0f78a7687d3159c2dc83e884030aec10043e98852111a096c429025a)))) (q (q (ReplayFast.packedGroup 6 0x21612280030599020604e876880ff068c0ff40558682042a01dc03b00a90116001804480eb0944001824e80d301d4034407b88a20f9a03ac075123601ec111844b1502019c49d81c1126d01ee03a891b124a01ec0da893680f7009c0dc893a80eb1fec0c1823480e70f441f2840680e307fc029820280cf000c0c640658ef2187a031c2d5010613fa026c205070a0ad2024c4f512c100a600185d8804f000c52f402388ba01bc03886c480071ec400182490bd21fec24b8a2314120f1c01380bb01c608940118337065223e450a803f0122037c056813f0579008e00182490ff628843d88a0905a2009c07480230176038c0bc85ab0ade00a447c803f0092283402684f700fa29e2024c003049203a43fd8a21100206e44d740298492000c3d88a090ff6288c2f48497078e009c05d80e3044a07f450e400380ca089401385e9017603a400187b101b60124031823b01b6026c0148a0280cb089401380bb01d2000c3d880db0092018c0a08a0280c7115401180e3066e00b4033810101e615bc2b984bf0a9216bc155821508ee02fc168830700c6238c040840c80931ec400180bb0936009a001c00311ee0bd400188f71042208c05d8455004e03a401180e302f217a41128a0701b60b440398a1f070e019421b828704b2177c275856f027e047c08e84930a9201ec10a8457138204ac0868049071e16b420b83df00e901ce0018a8111ed000e11280270176000c3d880e900fe2a0440288ed11de0c0c03940038f6202ec22a802701d2008c2f48225000607341c080be8007089401385e9017603a4001813f018e23b40428413140a0f1405d8455004e03a401180e302f204e45008103100226a2063c45503a202fc50289ff010a0b4c1f0880f0b82043a05fc4550046073440f8072810b23b403d89ba80e70f1422a8023017e0ac42ef84bf097a15bc0428570800701cc20980c700061ec454088ec80071ec41e280730826031c05d8455004e03a401180e302f208944768a050272280416a8089020626a400185c7021f1724501410385aa022402540c7878a02ec22a802701d2008c0bc822505a207342cf82870a260c1c2d383dd0b0e2862039c3c5004e03a401180bb01c6089406381030982144c2a48215053626f403988f281d303a42f487b11106092444880270062089405d8455039a222a077c34f081603ba074c5e9111d01ee01f807a81771fec11d824913b613444ec89d7027627543d889d306661f5c20087ee810b0a1c12c81670a92085409582ab08aa038c0bc803105a202ec14f84130b4e012407483df02790126024808509ed02ee24582b7021e038c0bc803105a2156c2ae85590aaa17340ad84dd04ee238c05d83df0886103c0f38434821b04ac26383e30daa178c040804902b5000e07181790a9e000c155804d04aa294c4ff40298052089426080c713a503c650c814111e900a60148023006220d2074c52b0baa238a06dc3c50796281a05fc3c3032502664a086d0804f091c013893c80e7046c53f4067878a11e42e2802c80ab01545344027848e009c3fd893a804f091c013806700d317a44244067844606e4492406588f2171421b4027848e112c124893f078a08ec11287b1150224ec0138177082624e449882d108aa00d442484370ade15cc2d385af078a0fd423b4027848e112c0138845006b036c01a40278492091c49f823b124e11543d8892b044a009c0e6892c80b3037c46b4037806e0b32029c34d01be03843fd805300b20194034806700e610ac22382bb00e202643a4407381c20afc3a1406780a60d343fd805900ca01a421880e100e616dc2be8067017e1cec517873c817f014c3fd80650856287a04cc5b3151a16f42c58aa912b207a418782ed038a21343d880d680d303840fb80bf00d21e1c04c8704817f1c2c3c6809980e20aea034c0e103ee0d3c13485b70afa0984033c071061a08dc185406580b20ffc029405980d20d34029806700b20d3c1e4806503ee0ff4201878502ce026426a818501fe295429c853b0a6a1474293858b151a050c29781550372048a04cc34f00ce014c06f80e1079210ac03280a303ee01a4475883f052206e415481a511a901a6032834f00ce037c07083c90146014c21581c1107d019e02980df01c21fec1a681f700ce10ac3e6877d0faa09a407885b280cf1fec50f40658ff60d3c03283c900ce1d82032c053069e019400e876b07d61be421584f1050a0a3c2db85cd126a1d92032c05301be03843fd834d03ee0d3c141825f00ca1d8c3b583eb0eaa1be410f876d01320a3c0cc843d089a055c0d889fd0eb21d6c3b3899b05221c54157406580a6097c1a780df05061fec1a681f7143e016421784490b7a162c03283fd0f0901962548aa9028e0c3c034405987fa1f72029c0df0ff60d3c02c87d300a601943b48067803a0a0c50f4065814623d2029c1f701c2037c3fd8211069e0d3402c87db017e10cc1cc87e70e6a1a3434587d30572019403381bf037207ac02985410a8a14fc2a1830f06260c442ca858b0a6e1f8c4ac80690ed2059c4c087e904f60dfc09483530a5a09ac08680e880d304dc02b80f506c6052a032c7d300ca1da400e8283111d0196051883280b307dc07080df0ff60d341a780650e9e1fb4038806900b20fac051834f0fda1fc43f9883b05de11d4404883680b3) (q (ReplayFast.packedGroup 6 0x14c0ff800b01be0384029829900061fec1a6834f00b20bfc07583c901ea0da41b380468017038406f80c30ff6002c029834d069e01441b0835d01d2087405680ef00560de40668048815b09cc1f680fc80a3037c07087fb00a60d341a780ad11b20fcc139828b08560fb416c87b101ae01444da40ad81be03843fd8053069a0d3c18280eb00a2031c05683ed01de1ec457880cd09a20a0a063c36b06ce031a056c0df01c21fec029834d069e03bc3d8837900560db406680f9015903be06f82c08017038406f8053069a1fec0f981ef0016233c27083d7032203bc002810081df1ec440b83d7049a064400380fd15be031a005c0df01c2002c01083690f6207bc3fd805301de0c1406bc0d70515002e07080df03de1fec029834d001619f407780f301fb23640a9828a81df014c07080ee8017014c06f80e10ff6002c0f7834d01e62364145867d02a503ce06f8304801713842728a5d05320f6c11e800a81df03bc14c40bb811e0fe40ea80ba8023097400840c5818a10fa072c0030531038e4b188f8818f0544086404980920052062c47b037a06ec41e40c1871e0672057c243001e1e72052c2cd013b04dc568800f0299025e07c84b4812b252c2ce85ee81170c141608881044610ea00fc4750115003e00781090292007c060811900a60a4a045c83b08ca22c2041c22d00d101de24689d68073063422282f5069e00fc057808b0122277c0c68003059a16ec09a803900ee0c9c082808308b21bd203bc18d00060d3c0af803f015e022c21282cd13be04d42dd81fb14fe0e840d58219018901ce07c822880bb040c04b40378d7e215a00cc72d006e1d140398741012a1b1402e872700ee006202ec0370e8a01cc3a082cd04e21d0c39e84890852017204ac09500a61c9a04ac0730e820d3439d842f05861d0c48385bf0ad623641da407787f61d0a01bc4450e22061403b8ae1014a038c04a80c7002a22fc04e80370d89038e3ab84d0818f05441218acd029e021405d8133095a075c46b40a589a206345708711030a185c5668ac9099e02943918397095a0024063895712be071c10487030e3a02fe0b18160814b01dc0c68ae10e2206145668ac903121c8c1cb873f020e255c4e3896f038e0ddc381897103ee0d9405889c9022502560a88483002901de39380730e8213d403b82c70ace16e410380730e820d3439683cd0e75024e56680be8113223c0ef886a80e71cb43a18401069e008c04181f90e061cf4091807281070d3c362872702e21d0c46c84e70ad2143c396814500e70d2c39d40639066214c0f0888e80c3038c079404180ce2054131826504ba01840298071089e02ec237834b083a044c0118041003501860f680930359017e19c801480af054448580148097037c0074049956a1cb43e987d50f7a1f3c0248111091202542b2846d0b2a0dc41b6404785ba268a01dc275149900be1b487af1392010406f811280431ec40108073007625dc50f81bf111d008601d87b106ce00844bc80210f6225cc3a9835d0042011c3d88809067600bc4b740478f6225c2017c32d023500861b3835d06d201cc010880906761ec426880570096011c1158075005e0ec202bc36706ba0da4039802110120cec02584d10f620ec43d88253045e00be3a9802f09821e7c1968275037e221a023c0730f622a3c4d1402f8ea624fc0178a49037e22a2017c02f01ca05cc020841106ee0bac023831f011220444e1404b911206fc50b4021822e03f43d88369004201cc1ae83670ea6202419d804b00be04a449f80e50282005402b812b01060ddc12b86990fa20784283806310c20184052412b83c22642094c11b03c225ba02fc7b100be231408d88cc80bf1ec402f8841037e246202fc11b00be243208dc4c106ee0c642c185a10721012e010833d05ae07841df89971242216c4cc898d01ca114c2088083100225440ba804a822f0d743d88117122207844c941178f620d7447881170ea607844c5411786ce0d741b480fd0f6223c4041841103c2265408d84c110120cec18d85830b420e4a07ec7b100e6045c17682a7065a0ce402f87531189017e07e81bf00be0d0441c41178f620bb403982a705f60cc40f087531319043645a82310029031613882cd04fa04341208151021a086c13882cd007e0bd453f81ff074610e4062884303ea099c0d081170122006c46c410d84e204341a7815f031a16ec127410d84e20b3451d827c81db04dc0b240a7888a09c4166827c803f04c404380a7003e054200ac77501da00541a786d30df61dc43b087990219048e1778420802b1dd43b98771002a1b4c1f886fa802b1dcc07687750ee212241ec83570baa15ac00a80530ebd005607680150df503b60768774821b0d2c3b740ed851e1bea05ac95303ba0572006c0bb001a042a03fc47f159201fc2228ace80ff2b2407682df1392117c0c08acd016a048c086823f00fe09b2091c45f059a2b2411f81310441002e0f2800b02f501ce2288072823f1ce414487c6823b05c4537401987d2006208dc9930282247a077c20101dd024e100809281bb080406e411584020c5a089c201044d043e100817c821b08041dd410b84020bc2081c2010541040610082f28183080406040e984020a0206dc2010db5031e1008872817f080413c40bb840213a2056c1150fa61ef43d9819f0e59) (ReplayFast.packedGroup 6 0x8e005802280cf002c13f406580161b22031c00b0d99018600586ee80b7002c361405980161b6202bc00b0d95014e00586bc80a3002c360404d80161b1a023c001038200aa020c30106720caa015c88f005620cc44583390082220c1b48056808300ac419888f066e01041b080568083011c020885305c201440238041102e214a023c02b1066022443c804110a61fec11181b68083011c015c02b111e013417a8040809b04e444383290f62220a020c8830ff600041de806710f2002c0af8069007202c409f8041112212543f6842901b10106005815f00d200fc2ba8195044a018443a402b8ff60ecc4d1888f00c600cc1d2401f803e015a012c4cf012612c401280a70072210c1d64025869e02c400789c909a201fc5668025090207e414a804104dd009626884cf0962024c421807f010e07fc22280bf0529004e005834b002607e41668271004a1b94397805902da01ac069850b0a3a2a8c3ec402580260b34138800b004a006401186e302da1774285851d15461f3a012c013059a0a44015870f0e6e00941a581f9059a09c402681b908a20002026c00b0d860284380852f0a82151429f85cd0a1e16c404081690132007439c842d01cd0096387800b0d860b34138845101420614067850b0a66070c0cb80248057004c00580790056013402986ef003a02c411c883280a710b4447404d859a1bb414886d7030a013400e86ef00ee11cc4bb88171445013616682910dae06140588239013203fc0348a5d117d00ae0b6834b002607e402c82cd052209c403580d30a16142428e8a8d08a200940cb852f15461e02012c2cd03f2002c03c834b004a254c52d87b100ce063c003848f03b10096227800b00f200940508372804b002c03c834b007207ec05880cb01ba0e6c1d2401388a2002c009807906961efc36f872500d602e403e80d30a1614cc2848a8d00560134138859b0f7a014c01287c70142016c216883f0072217a012c01d004a0a6202dc1830366254c05a80eb04e9014e3de8869038610b402381a70f8d013613881970a5e070c3bd818303da11ba015c00b00261b7c1a587bf017201f4392806b01a6142c29980790056082c3c883c1032e06140e1402b8016004c36f834b0f7e02e403e872500d6034c284859b0f7a01e4015801d0f8e10b4145888080571b7c03587bd0eba027c01287c701621182012c4810546132c3e082a5025e1ee2009c02506960b0c0058013009a00ac1388053058a15a4287805b0156008a02dc359016d014e161800b009a02640938762804b002c009802b0da21b8c02986ed09e62b1c01286e880a71b8c36882550dde0e3c02d86e90da21bbc4a585650b2a1b0c16182990dda0894373826b06a6084c1c180ac802700ac138800b069600740328013012e13cc0478acb00ca00ac138834b003a025c05c872f00a61f62009c00b00461f3400987d680cb00ac16180e500160074361816f00f211440ff86ef0dc609c403b818712a61ba413181f101d900ae161800b012a0a2c01580c7003a0194361816f09ce158c29b845100ee22044fe81bf0116026c0f14065801613cc161828b00ca2a1c01184f305860a2c050811c80cb0b0c145817109ce159428e834b01721cbc0358aa300c900ae04a82c30516002c02684e70ad2143c1a584510056008c37180b78bba1f32015c00b00f202c411c802b0f620312055c0c300d61cba04ac00b0dda02541a5801d012f0b0c1458096812b05c4161828b0696049404a409780161bb43f5857b00261f72047c08f0ddd02563b587d501861f72047c17105861ce408f806b01f60b240ac8ab281030164068407d82da1c9203bc6e3085a1bba032c34b0fb1017e0058206806302dc3f380310f861cd414587e100a705bc27385650a3a01ac551403180621f8c029801d0fd21f4c141831480a700c43f187690fa6014c1c580a31585016e0b589c5012a0cc4401403180622b1c3f440318fc200c402d80a50f85016e39a87e709d60444146809700c900c639a805b00621f0a02dc4bb00a61bac04087d301620a0c242891480631da40b784ef059615a400586eb01821f4a016c02d005e22fa016c36912ee026c4b981510906017a000c00113ca00b40018031048a01a2016c02d01360bfa018c0f900d200b404d8a1f00b62862016c8f5005a00044f28067011e29b403b402d8002279450f8067075d000603e8a05006200b404d80010b762882018c975143e09c40058031076d00b650c807d140a00b403488f501e2054419a801480fb287c0178a19005a01a447a805b81e2054402f402d80fa002c0af88f5143e0da45028361142e00b42b78549049a2884005815f11ea287c10781df13ae26fc02d8223135500c601883ae80fb287c0258abe80ef0ecc4d18a1f05fe0ebc019c1ed006602ea018c183018e15fc0d7400191ea000409c8275143d000600588f502be01a4018803f14c615bc2bb85790a2e04e406b8a1f1422285c03b8001063a0dd43d78069027e167c07b89d68003000403e8a73015501de236807681af002c47a815f00d2298c2b985af079611b450f80d715c601de119807704b6279206bc4c11431033649788b903be2522063c34f00f1030e04f8510816f002c37540ad8dde1b7414e86d080bb0e3c48a4059816e02e43bf405194ba0db2024c05d0921011e0c180628017))) (q (q (ReplayFast.packedGroup 5 0x1e743d74017845e094c005400f8032007400b80a1002a0084216800f005a1ebc02e400f802e0054010842d003a028400980a5004a0e2400a8915001e00bc01a804b00ee074c3ce810e802f00a421580170f5e0074050801501aa2452014c42b003a005c05087af07fa00e200bc013005210ac00e80a1002e005414285bd0a1e033c0358030802f0294014842b003a028400b82850b7a143c067806f0e65005e00b802980aa1cda00ec015009e018c00e805300321ebc051805c803b0074005801500c6015c23980290076016c1fd812c80530054031803b094a01340528019084e007403382f900a1007600a8063007600642158109096a286c1c4804c801700740058037001e01b4015400b8052135402c842707fa1fec2f4800b1165016600e84d500320fc43cd4029802a00a426a801d0e2e0fc43d240398ff6245a00ec4d500720ff400e405587fe00763fd8000802b134400e848106d60d9c3d787fb0bd2007c00a80550045013e0318429007500c6030802a801f003c0184045801e0ba2020c00f050500ee00780648073003c02c4037801e1c4a016c00f0df900a600787aa804b003c3a64021801e1d42009c00f00bd0046038800f801e00e400980f506ce00b42f4804506d200e4228802100ea004403e80248023114401681f900220092010c00f06d2004c01c845100760d9c010802d0bd2011414a8029006d00e6011802b8bd200aa016c0c7005a0b3446c802310f100b6009802d001e01fc02089fa805b1fec009800f007607040638013001e07643fd87b1039e003c040885e8053100401284d504ba0e72012c00f0755004e0098025001e0c1422880c7008d004e012800f11ae00b4012800f0f6200a40018027031e296c1d1800706460d041a281db00260b9c03c402d804a003c22882cd11ae1ec40148003031e296c1d1800706460d040ed8036804b0d2c075400f806a114401c802d009e00940098037052e000c0fc87af00ee003c25a80af035100b6016802b037e0002027c2cd005e0f04228803903fe07b4043828b01660f040ff81ed009d021e1e081ff03da00e41d6408190560cc442c407f80820c0419789f8807709d447a803b065e291a02ac15300aa03d2016c2cf00590126081804880fb039416e407388820004183802a80d701bc031402d805a25b2030c73900d6018200bc42702fe16d4142401589a211fc2688ac7099e12b403e8325000e2b2400b80bd1506007410b84d1072a116c00a879700d22964039407d89a20d9c10b801d00fa00543cb806901fe006203ec01d0f5e03d201bc0130529002e0058036801b021c0064079801604d203bc00b03f5) (ReplayFast.packedGroup 3 0x6c011400980320f3c0068815009601a41d6800908dd0036125803f14f21ebc046814c800f001c106800d102e235c04887af00ee0b9404e810a801b001c3fd820d001a17a412685bb0f620c1400f800f02420704066400d91ae0eb4436804b08de01a4004c121001d001e00b807b002e001c52d80030272083418285e9008d001e00b80430012001c0028139002207c40f9820d001e00740d1800d031e0e8c0108263022a0c941be81648043251c182400d8086001c03a818b04ce003200ec2e7035601d41d483ef01b629f41924017802e083446b4017812229e401e80770f5e005c4e482df05ca01240b240198096)) (q (ReplayFast.packedGroup 2 0x372003c7fb000e268a006c7fb002a17a402282b2801317a4004801500821fec1594009802a010400685e9001100363fd800715d10026003802706b5001e003800907aa0042004c013010a088c00382cd102e02a400180e30016020c00489d903be26da004c08311bd001e004800d005e00cc40a846f000e) (ReplayFast.packedGroup 1 0x900061fec2008000800717a400687fb0012001c3d88a5d0006205c0c78a5b0022074400583a1000a01cc17e83470192)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14307 : (runProg 6 (evenMask 217) (s14307,get4 s14307 0) p14307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h30 h84 h86 h88 h94 h102 h104 h106 h108 h112 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s14307 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6014 u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z7689 u30 30) u94 94),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u20 Z2667 20),(R Z4016 u102 102)⟩,⟨⟨(R u1 Z200 1),(R Z6827 u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1407,(R u106 Z3010 106),(R (R Z4554 u100 100) u102 102)⟩,⟨⟨(R Z483 u42 42),Z6998,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1821,Z3324,(R (R Z4956 u76 76) u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7255 u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R (R Z2343 u110 110) u111 111),Z3665,(R (R Z5467 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6525 u30 30) u94 94) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,(R (R Z7731 u30 30) u94 94),Z1286,Z1286⟩,(R u113 Z2745 113),(R Z4104 u76 76)⟩,⟨⟨(R u22 Z263 22),(R Z6854 u118 118),(R u22 Z263 22),(R u22 Z263 22)⟩,Z1490,(R Z3097 u44 44),(R Z4628 u107 107)⟩,⟨⟨Z579,(R Z7049 u110 110),Z579,Z579⟩,(R Z1919 u102 102),Z3437,(R (R Z4992 u76 76) u100 100)⟩,⟨⟨Z960,(R (R Z7296 u30 30) u94 94),Z960,Z960⟩,(R u113 Z2525 113),Z3746,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R Z7794 u118 118),Z1322,Z1322⟩,Z2855,Z4316⟩,⟨⟨(R u79 Z331 79),Z6907,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u127 (R u79 Z1599 79) 127),Z3194,(R Z4740 u76 76)⟩,⟨⟨Z689,(R Z7135 u118 118),Z689,Z689⟩,(R u104 Z2004 104),Z3539,(R (R Z5026 u76 76) u102 102)⟩,⟨⟨(R u20 Z990 20),(R (R (R Z7442 u30 30) u94 94) u118 118),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u49 Z2544 49),Z3842,(R Z5712 u100 100)⟩⟩,⟨⟨⟨Z148,Z6763,Z148,Z148⟩,Z1371,(R u113 Z2952 113),Z4392⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z6971 u30 30) u94 94),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,Z1712,(R u127 Z3254 127),(R Z4857 u124 124)⟩,⟨⟨(R u79 Z749 79),Z7218,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u108 (R u106 Z2166 106) 108),Z3614,(R (R Z5148 u100 100) u102 102)⟩,⟨⟨(R u22 Z1095 22),(R (R Z7633 u30 30) u94 94),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u49 Z2597 49),Z3876,(R (R Z5776 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6174,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1236,(R (R Z7696 u30 30) u94 94),Z1236,Z1236⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z4044 u124 124)⟩,⟨⟨(R u1 Z213 1),(R (R Z6833 u30 30) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u20 Z1411 20),(R u63 Z3024 63),(R Z4572 u100 100)⟩,⟨⟨(R u106 Z504 106),(R Z7007 u118 118),(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1839 u40 40) u44 44),Z3392,(R Z4963 u76 76)⟩,⟨⟨(R u22 (R u20 Z877 20) 22),Z7264,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,Z2356,Z3683,(R (R Z5475 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1296,(R Z7739 u118 118),Z1296,Z1296⟩,(R u22 Z2768 22),(R Z4120 u76 76)⟩,⟨⟨Z284,Z6862,Z284,Z284⟩,(R Z1494 u94 94),(R u63 Z3140 63),(R Z4676 u107 107)⟩,⟨⟨Z618,(R (R Z7071 u30 30) u94 94),Z618,Z618⟩,Z1930,Z3458,(R Z5009 u76 76)⟩,⟨⟨(R Z966 u84 84),(R (R Z7343 u30 30) u94 94),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u113 Z2530 113),Z3771,(R Z5584 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6737 u30 30) u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1329,Z7816,Z1329,Z1329⟩,(R (R Z2883 u24 24) u40 40),(R Z4330 u100 100)⟩,⟨⟨(R u79 Z346 79),Z6914,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1629 u30 30),(R (R (R Z3224 u110 110) u118 118) u128 128),(R Z4748 u76 76)⟩,⟨⟨Z702,(R Z7170 u118 118),Z702,Z702⟩,(R Z2029 u111 111),Z3553,(R (R Z5034 u76 76) u124 124)⟩,⟨⟨(R u22 Z1026 22),(R Z7451 u118 118),(R u22 Z1026 22),(R u22 Z1026 22)⟩,(R u49 Z2548 49),Z3854,(R (R Z5723 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z6777 u118 118),(R u20 Z157 20),(R u20 Z157 20)⟩,Z1389,(R u113 Z2958 113),Z4420⟩,⟨⟨(R u65 Z434 65),Z6979,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1737 u42 42),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z4863 u100 100)⟩,⟨⟨(R u15 Z760 15),Z7232,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u108 (R u106 Z2177 106) 108),Z3618,(R Z5154 u100 100)⟩,⟨⟨(R Z1153 u24 24),(R (R Z7642 u30 30) u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2632 113),Z3881,(R Z5787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R Z7709 u30 30) u94 94),Z1254,Z1254⟩,(R u49 Z2706 49),(R Z4068 u76 76)⟩,⟨⟨(R u65 Z227 65),(R (R Z6838 u30 30) u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1421,(R (R Z3068 u107 107) u124 124),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R u15 Z519 15),(R Z7023 u110 110),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1873,Z3399,(R (R Z4970 u76 76) u102 102)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z7271,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R (R Z2369 u42 42) u48 48),Z3704,(R Z5532 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1303,(R Z7763 u110 110),Z1303,Z1303⟩,(R u63 Z2815 63),(R Z4152 u100 100)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z6879 u110 110) u118 118),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1499,(R u127 Z3154 127),Z4700⟩,⟨⟨(R u79 Z645 79),(R (R Z7096 u30 30) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1934,Z3467,(R (R (R Z5015 u76 76) u100 100) u107 107)⟩,⟨⟨(R u20 Z973 20),(R Z7375 u118 118),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u113 Z2534 113),Z3823,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6751,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1339 u94 94),(R u104 (R u88 Z2904 88) 104),Z4358⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6921 u30 30) u94 94),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z3229 u94 94) u110 110) u118 118) u128 128),(R Z4758 u100 100)⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R Z7184 u110 110),(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,(R u104 (R (R Z2079 u100 100) u102 102) 104),Z3564,(R Z5055 u76 76)⟩,⟨⟨(R Z1070 u86 86),(R Z7483 u110 110),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2570 113),Z3862,(R (R Z5756 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6790,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1394,Z2976,(R Z4516 u100 100)⟩,⟨⟨(R u65 Z447 65),(R (R Z6986 u30 30) u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1773,(R u63 Z3269 63),(R Z4873 u102 102)⟩,⟨⟨(R u15 Z766 15),(R (R Z7242 u30 30) u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2212 u44 44),Z3633,(R (R Z5159 u102 102) u107 107)⟩,⟨⟨(R u88 Z1161 88),Z7649,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2636 113),Z3915,(R Z5835 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6250 u30 30) u94 94),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1262,(R (R (R Z7727 u30 30) u94 94) u110 110),Z1262,Z1262⟩,(R u113 Z2738 113),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u65 Z239 65),(R Z6846 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1446 u76 76) u84 84) u124 124),Z3093,(R Z4601 u102 102)⟩,⟨⟨(R u79 Z555 79),Z7035,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1892,Z3432,(R Z4980 u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z7289 u110 110),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u63 (R u15 Z2421 15) 63),Z3722,(R (R Z5549 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6723,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1314 u30 30),(R Z7772 u110 110),(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u127 Z2841 127),Z4180⟩,⟨⟨(R u15 Z309 15),Z6898,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u63 (R u15 Z1573 15) 63),Z3175,Z4728⟩,⟨⟨(R u79 Z657 79),(R (R Z7118 u30 30) u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1944,Z3530,(R (R Z5020 u76 76) u100 100)⟩,⟨⟨(R u20 Z980 20),(R (R Z7423 u30 30) u94 94),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u113 Z2538 113),Z3829,(R Z5653 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6756,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1364,(R u49 Z2932 49),Z4368⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6936,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u113 (R u65 Z1695 65) 113),(R u63 Z3238 63),Z4823⟩,⟨⟨(R u15 Z735 15),Z7192,(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2108 u42 42),Z3591,(R Z5117 u100 100)⟩,⟨⟨Z1075,(R (R (R Z7586 u30 30) u94 94) u118 118),Z1075,Z1075⟩,(R u113 Z2577 113),Z3868,(R (R Z5762 u100 100) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z6818 u30 30) u94 94),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u20 Z1403 20),(R Z2990 u42 42),Z4536⟩,⟨⟨Z459,(R (R Z6991 u30 30) u94 94),Z459,Z459⟩,(R (R Z1812 u100 100) u107 107),Z3318,(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7247 u30 30) u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2318,Z3642,(R Z5429 u124 124)⟩,⟨⟨(R u88 Z1217 88),(R Z7665 u118 118),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u20 Z2662 20),Z3990,Z5970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6022 u118 118),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z7693 u30 30) u94 94) u110 110),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R (R Z2694 u100 100) u124 124),Z4020⟩,⟨⟨(R u1 Z201 1),(R (R Z6829 u30 30) u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u20 Z1408 20),(R Z3013 u124 124),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R Z484 u42 42),(R Z6999 u118 118),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1822,Z3325,(R (R Z4957 u76 76) u102 102)⟩,⟨⟨Z864,Z7256,Z864,Z864⟩,(R (R Z2344 u110 110) u111 111),Z3666,(R Z5470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6527 u30 30) u94 94) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,(R (R (R Z7732 u30 30) u94 94) u118 118),Z1287,Z1287⟩,(R Z2750 u118 118),(R Z4109 u76 76)⟩,⟨⟨(R u22 Z267 22),(R Z6859 u110 110),(R u22 Z267 22),(R u22 Z267 22)⟩,Z1491,Z3124,Z4632⟩,⟨⟨Z586,Z7050,Z586,Z586⟩,(R Z1920 u102 102),Z3451,(R (R Z4993 u76 76) u102 102)⟩,⟨⟨Z961,Z7304,Z961,Z961⟩,(R u113 Z2526 113),Z3756,(R (R Z5575 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6731,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R Z7812 u110 110),Z1323,Z1323⟩,Z2860,Z4318⟩,⟨⟨(R u79 Z334 79),Z6908,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1606,(R Z3199 u30 30),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨(R Z692 u30 30),Z7144,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u104 Z2006 104),Z3540,(R (R (R Z5027 u76 76) u102 102) u124 124)⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R (R Z7443 u30 30) u94 94),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,(R u49 Z2545 49),Z3847,(R Z5714 u100 100)⟩⟩,⟨⟨⟨Z150,Z6764,Z150,Z150⟩,Z1375,(R u113 Z2953 113),(R Z4400 u107 107)⟩,⟨⟨(R u1 Z414 1),Z6972,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1724,(R u127 Z3256 127),(R (R Z4859 u100 100) u102 102)⟩,⟨⟨(R u79 Z751 79),Z7224,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u106 Z2171 106),Z3615,(R Z5149 u100 100)⟩,⟨⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R Z7639 u30 30) u94 94) u110 110),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,(R u49 Z2598 49),Z3878,(R Z5780 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1247,(R (R Z7702 u30 30) u94 94),Z1247,Z1247⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z4048⟩,⟨⟨(R u65 Z221 65),(R (R (R Z6835 u30 30) u94 94) u110 110),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u20 Z1412 20),(R u63 Z3025 63),(R Z4577 u100 100)⟩,⟨⟨(R Z506 u76 76),(R Z7012 u110 110),(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1843 u40 40) u44 44),Z3394,(R (R Z4964 u76 76) u124 124)⟩,⟨⟨Z910,Z7266,Z910,Z910⟩,Z2357,Z3686,(R Z5478 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6714,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1297,(R Z7744 u110 110),Z1297,Z1297⟩,(R u22 Z2769 22),Z4130⟩,⟨⟨(R Z294 u86 86),(R Z6870 u110 110),(R Z294 u86 86),(R Z294 u86 86)⟩,(R Z1495 u94 94),(R u127 Z3151 127),(R Z4684 u107 107)⟩,⟨⟨(R u15 Z621 15),Z7072,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1931,Z3460,(R (R Z5010 u76 76) u124 124)⟩,⟨⟨(R Z967 u84 84),(R (R Z7350 u30 30) u94 94),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u113 Z2531 113),Z3773,Z5585⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6744 u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R (R Z7838 u110 110) u118 118),Z1330,Z1330⟩,(R (R Z2884 u24 24) u40 40),(R Z4334 u102 102)⟩,⟨⟨Z349,(R Z6915 u118 118),Z349,Z349⟩,(R (R Z1630 u24 24) u30 30),(R (R (R Z3225 u94 94) u118 118) u128 128),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z7171,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R u112 (R u104 Z2064 104) 112),Z3559,(R (R Z5044 u76 76) u107 107)⟩,⟨⟨(R u22 Z1027 22),Z7458,(R u22 Z1027 22),(R u22 Z1027 22)⟩,(R u49 Z2549 49),Z3858,(R Z5750 u124 124)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z6782 u30 30) u94 94),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1390,Z2961,Z4472⟩,⟨⟨(R u65 Z437 65),(R Z6980 u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1761 u100 100) u102 102),(R u63 Z3265 63),(R Z4865 u100 100)⟩,⟨⟨(R u15 Z761 15),(R Z7234 u110 110),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u108 (R u106 Z2178 106) 108),Z3619,(R (R Z5155 u100 100) u124 124)⟩,⟨⟨(R Z1154 u24 24),Z7643,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2633 113),Z3882,(R (R Z5788 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6218 u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1259,(R (R (R Z7710 u30 30) u94 94) u118 118),Z1259,Z1259⟩,(R u49 Z2707 49),(R Z4080 u76 76)⟩,⟨⟨(R u65 Z232 65),Z6839,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1441 u76 76) u84 84),Z3073,(R Z4588 u100 100)⟩,⟨⟨(R u15 Z525 15),(R Z7031 u110 110),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1875,Z3412,(R Z4976 u76 76)⟩,⟨⟨(R Z914 u84 84),(R Z7279 u110 110),(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R Z2374 u42 42) u48 48),Z3716,(R Z5533 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6720 u30 30) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,(R (R Z7764 u110 110) u118 118),Z1304,Z1304⟩,(R u63 Z2826 63),(R Z4156 u102 102)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z6881 u118 118),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u63 (R u15 Z1563 15) 63),(R u127 Z3162 127),(R Z4704 u124 124)⟩,⟨⟨(R u79 Z646 79),Z7098,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1941,Z3510,(R (R Z5016 u76 76) u100 100)⟩,⟨⟨(R u20 Z974 20),(R Z7392 u110 110),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u113 Z2535 113),Z3826,(R (R Z5608 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6753 u30 30) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1340 u94 94),(R u49 Z2920 49),(R Z4362 u124 124)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6929,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3233 63),(R Z4759 u102 102)⟩,⟨⟨(R u15 Z728 15),(R Z7186 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2083,Z3566,(R (R Z5056 u76 76) u124 124)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7578 u30 30) u94 94),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u113 Z2571 113),Z3863,(R (R Z5758 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6791 u118 118),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u20 Z1399 20),Z2978,(R Z4518 u102 102)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z6988 u30 30) u94 94) u110 110),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1774,(R u63 Z3271 63),(R (R Z4874 u102 102) u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z7244 u30 30) u94 94) u110 110),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2214 u44 44),Z3637,(R Z5162 u102 102)⟩,⟨⟨(R u88 Z1162 88),(R Z7650 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2652,(R Z3934 u100 100),(R (R Z5860 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6298,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1264,(R (R (R (R Z7728 u30 30) u94 94) u110 110) u118 118),Z1264,Z1264⟩,(R u113 Z2739 113),(R Z4092 u76 76)⟩,⟨⟨Z247,Z6848,Z247,Z247⟩,Z1447,(R Z3094 u44 44),(R Z4612 u102 102)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z7042 u30 30) u94 94),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1894,Z3433,(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R u20 Z924 20),(R Z7290 u118 118),(R u20 Z924 20),(R u20 Z924 20)⟩,(R u49 Z2511 49),Z3733,(R (R Z5553 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6727 u110 110),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z7773,Z1316,Z1316⟩,(R u127 Z2847 127),(R Z4184 u124 124)⟩,⟨⟨(R u15 Z315 15),Z6901,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u127 (R u79 Z1589 79) 127),Z3177,(R Z4732 u124 124)⟩,⟨⟨(R u79 Z659 79),(R (R Z7125 u30 30) u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1977,Z3533,(R (R Z5021 u76 76) u102 102)⟩,⟨⟨(R u20 Z984 20),(R (R Z7434 u30 30) u94 94),(R u20 Z984 20),(R u20 Z984 20)⟩,(R u113 Z2540 113),Z3830,(R (R Z5678 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6760 u110 110),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1366,(R u113 Z2940 113),Z4380⟩,⟨⟨(R u88 Z391 88),Z6937,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3241 63),(R Z4824 u124 124)⟩,⟨⟨(R u15 Z741 15),Z7193,(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2135 u107 107),Z3593,(R Z5128 u100 100)⟩,⟨⟨(R u22 Z1082 22),(R (R Z7587 u30 30) u94 94),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R Z2593 u118 118),Z3873,(R Z5765 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z6819,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,Z1404,(R Z2991 u42 42),Z4544⟩,⟨⟨Z460,Z6992,Z460,Z460⟩,(R (R Z1813 u100 100) u107 107),Z3319,(R (R Z4912 u76 76) u102 102)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7248,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2319,Z3644,(R Z5454 u100 100)⟩,⟨⟨(R u88 Z1218 88),(R (R Z7683 u110 110) u118 118),(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2664,Z3996,Z5990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6059 u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z7694 u30 30) u94 94),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R (R Z2695 u84 84) u124 124),(R Z4028 u107 107)⟩,⟨⟨(R u1 Z206 1),(R (R Z6830 u30 30) u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u20 Z1409 20),(R u63 Z3019 63),(R Z4560 u100 100)⟩,⟨⟨(R u106 Z492 106),Z7001,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1828,Z3327,(R Z4958 u76 76)⟩,⟨⟨(R u22 (R u20 Z875 20) 22),Z7262,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,(R (R Z2345 u110 110) u111 111),Z3670,(R (R Z5471 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6558,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1288,Z7733,Z1288,Z1288⟩,(R u22 Z2762 22),(R Z4111 u76 76)⟩,⟨⟨Z269,Z6860,Z269,Z269⟩,Z1492,(R u63 Z3127 63),(R Z4644 u124 124)⟩,⟨⟨(R Z588 u44 44),(R (R Z7057 u30 30) u94 94),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1922 u102 102),Z3454,(R (R Z5002 u76 76) u100 100)⟩,⟨⟨(R Z964 u84 84),(R (R Z7332 u30 30) u94 94),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u113 Z2528 113),Z3763,(R Z5576 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1324,(R (R Z7813 u110 110) u118 118),Z1324,Z1324⟩,(R Z2880 u40 40),Z4322⟩,⟨⟨(R u79 Z340 79),Z6909,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1627 u24 24) u30 30),(R Z3200 u30 30),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R Z694 u30 30),(R Z7150 u118 118),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u104 Z2007 104),Z3542,(R (R Z5028 u76 76) u102 102)⟩,⟨⟨Z1023,Z7444,Z1023,Z1023⟩,(R u49 Z2546 49),Z3848,(R (R Z5715 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u20 Z151 20),(R (R Z6768 u30 30) u94 94),(R u20 Z151 20),(R u20 Z151 20)⟩,Z1376,(R u113 Z2955 113),Z4404⟩,⟨⟨(R u1 Z415 1),Z6974,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1735,(R u127 Z3257 127),(R Z4860 u100 100)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z7227 u30 30) u94 94),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,(R u106 Z2172 106),Z3616,(R (R Z5151 u100 100) u107 107)⟩,⟨⟨Z1129,(R (R Z7640 u30 30) u94 94),Z1129,Z1129⟩,(R u113 Z2623 113),Z3879,(R (R Z5781 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6194,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1248,(R (R Z7704 u30 30) u94 94),Z1248,Z1248⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z4052 u76 76)⟩,⟨⟨(R u65 Z225 65),(R (R Z6836 u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1413,(R u63 Z3037 63),(R Z4579 u100 100)⟩,⟨⟨(R u15 Z513 15),Z7013,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1844 u40 40) u44 44),Z3395,(R Z4968 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z7268 u110 110),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,Z2358,Z3688,(R (R Z5479 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1298,Z7745,Z1298,Z1298⟩,(R u22 Z2773 22),Z4136⟩,⟨⟨(R Z295 u102 102),Z6871,(R Z295 u102 102),(R Z295 u102 102)⟩,(R Z1496 u94 94),(R u127 Z3152 127),(R (R Z4688 u107 107) u124 124)⟩,⟨⟨(R u15 Z622 15),(R Z7078 u110 110),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1932,Z3464,(R (R (R Z5012 u76 76) u100 100) u102 102)⟩,⟨⟨Z969,(R (R (R Z7351 u30 30) u94 94) u118 118),Z969,Z969⟩,(R u113 Z2532 113),Z3774,(R Z5586 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6747,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1334,(R (R Z7849 u110 110) u118 118),Z1334,Z1334⟩,(R (R Z2885 u24 24) u40 40),(R Z4336 u102 102)⟩,⟨⟨Z353,Z6916,Z353,Z353⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z3226 u94 94) u110 110) u128 128),(R Z4750 u76 76)⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z7173,(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,(R u112 (R u104 Z2065 104) 112),Z3560,(R Z5048 u76 76)⟩,⟨⟨(R u22 Z1031 22),(R Z7459 u118 118),(R u22 Z1031 22),(R u22 Z1031 22)⟩,(R u49 Z2550 49),Z3860,(R (R Z5753 u100 100) u102 102)⟩⟩,⟨⟨⟨Z159,Z6783,Z159,Z159⟩,Z1392,Z2965,Z4496⟩,⟨⟨(R u65 Z440 65),(R (R Z6982 u30 30) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1765,(R u63 Z3266 63),(R (R Z4866 u100 100) u124 124)⟩,⟨⟨(R u15 Z763 15),(R (R Z7238 u30 30) u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R u106 Z2187 106) u110 110),Z3620,(R Z5156 u100 100)⟩,⟨⟨(R u88 Z1156 88),Z7644,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2634 113),Z3883,(R (R Z5814 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6222,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1260,(R (R Z7711 u30 30) u94 94),Z1260,Z1260⟩,(R u49 Z2712 49),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u65 Z237 65),Z6840,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1444 u76 76) u84 84) u124 124),Z3086,(R Z4592 u102 102)⟩,⟨⟨(R u15 Z531 15),(R (R Z7032 u110 110) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1879,Z3418,(R (R Z4977 u76 76) u124 124)⟩,⟨⟨(R Z915 u86 86),Z7282,(R Z915 u86 86),(R Z915 u86 86)⟩,(R u63 (R u15 Z2417 15) 63),Z3719,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1308,(R Z7766 u118 118),Z1308,Z1308⟩,Z2829,Z4160⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6884,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3164 127),Z4708⟩,⟨⟨(R u79 Z647 79),Z7104,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1942,Z3527,(R (R Z5018 u76 76) u100 100)⟩,⟨⟨(R u20 Z978 20),(R Z7395 u118 118),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u113 Z2536 113),Z3827,(R (R Z5611 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6754,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1341,(R u49 Z2921 49),(R Z4364 u124 124)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z6930 u118 118),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3234 63),Z4815⟩,⟨⟨(R u15 Z731 15),Z7190,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2095,Z3575,(R Z5092 u100 100)⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z7584 u30 30) u94 94) u110 110),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2575 113),Z3864,(R (R (R Z5759 u100 100) u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z6807 u30 30) u94 94),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1400,(R Z2988 u42 42),(R Z4520 u102 102)⟩,⟨⟨(R u65 Z450 65),(R (R Z6989 u30 30) u94 94),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1788,(R u63 Z3273 63),(R Z4875 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7245 u30 30) u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2295,Z3639,(R (R Z5163 u102 102) u124 124)⟩,⟨⟨Z1181,Z7657,Z1181,Z1181⟩,(R u20 Z2656 20),Z3942,(R Z5872 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6442 u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1283,(R (R (R Z7729 u30 30) u94 94) u110 110),Z1283,Z1283⟩,(R u113 Z2743 113),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u22 Z261 22),Z6850,(R u22 Z261 22),(R u22 Z261 22)⟩,(R Z1470 u30 30),(R Z3095 u44 44),(R (R Z4616 u102 102) u124 124)⟩,⟨⟨Z567,Z7044,Z567,Z567⟩,Z1896,Z3434,(R (R Z4982 u76 76) u102 102)⟩,⟨⟨(R u20 Z925 20),Z7291,(R u20 Z925 20),(R u20 Z925 20)⟩,(R u49 Z2518 49),Z3735,(R (R Z5557 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6728,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,(R Z7791 u110 110),Z1317,Z1317⟩,(R u127 Z2850 127),Z4188⟩,⟨⟨(R u15 Z318 15),Z6905,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u127 (R u79 Z1595 79) 127),Z3182,(R Z4733 u76 76)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z7126 u30 30) u94 94) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2001 u40 40),Z3536,(R (R (R Z5023 u76 76) u102 102) u107 107)⟩,⟨⟨(R u20 Z985 20),(R (R (R Z7440 u30 30) u94 94) u110 110),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u49 Z2542 49),Z3831,(R (R Z5708 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6761,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1369,(R u113 Z2943 113),(R Z4384 u100 100)⟩,⟨⟨(R u104 Z392 104),Z6938,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3247 63),(R Z4839 u100 100)⟩,⟨⟨(R u79 Z747 79),Z7199,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2164 106) 108),Z3595,(R Z5138 u100 100)⟩,⟨⟨(R u22 Z1083 22),Z7604,(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2594,Z3874,(R (R Z5766 u100 100) u124 124)⟩⟩,⟨⟨⟨Z194,Z6820,Z194,Z194⟩,(R u20 Z1405 20),(R u106 Z2997 106),(R Z4548 u124 124)⟩,⟨⟨Z470,Z6993,Z470,Z470⟩,(R Z1814 u100 100),Z3320,(R Z4918 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7249,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2341,Z3654,(R (R Z5464 u100 100) u102 102)⟩,⟨⟨(R u88 Z1228 88),(R Z7685 u118 118),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u20 Z2665 20),(R Z4012 u100 100),Z5994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z7695 u30 30) u94 94) u118 118),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R (R Z2696 u84 84) u100 100),Z4032⟩,⟨⟨(R u1 Z207 1),(R (R Z6831 u30 30) u94 94),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1410,(R u63 Z3023 63),(R (R Z4568 u100 100) u107 107)⟩,⟨⟨(R u106 Z503 106),Z7006,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1834,Z3372,(R (R Z4960 u76 76) u107 107)⟩,⟨⟨(R u22 (R u20 Z876 20) 22),(R Z7263 u118 118),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,(R Z2347 u111 111),Z3680,(R Z5473 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6702 u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1292,(R Z7737 u110 110),Z1292,Z1292⟩,Z2767,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z275,(R Z6861 u118 118),Z275,Z275⟩,Z1493,(R u63 Z3128 63),Z4648⟩,⟨⟨(R Z590 u44 44),Z7069,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1929,Z3456,(R (R Z5003 u76 76) u102 102)⟩,⟨⟨(R Z965 u84 84),(R Z7341 u118 118),(R Z965 u84 84),(R Z965 u84 84)⟩,(R u113 Z2529 113),Z3765,(R Z5579 u124 124)⟩⟩,⟨⟨⟨Z88,Z6735,Z88,Z88⟩,⟨Z1328,(R Z7815 u118 118),Z1328,Z1328⟩,(R (R Z2882 u24 24) u40 40),Z4324⟩,⟨⟨(R u79 Z343 79),(R Z6913 u110 110),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1628 u24 24) u30 30),(R Z3201 u30 30),(R Z4746 u76 76)⟩,⟨⟨(R Z695 u30 30),(R (R Z7168 u110 110) u118 118),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u104 Z2009 104),Z3543,(R Z5033 u76 76)⟩,⟨⟨(R u22 Z1025 22),Z7450,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u49 Z2547 49),Z3849,(R Z5716 u100 100)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z6775 u110 110),(R u20 Z155 20),(R u20 Z155 20)⟩,Z1382,(R u113 Z2956 113),Z4412⟩,⟨⟨(R u1 Z426 1),(R Z6978 u110 110),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1736 u42 42),(R u127 Z3261 127),(R (R Z4862 u100 100) u107 107)⟩,⟨⟨(R u15 Z759 15),Z7230,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 (R u106 Z2176 106) 108),Z3617,(R Z5152 u100 100)⟩,⟨⟨Z1148,(R (R (R Z7641 u30 30) u94 94) u118 118),Z1148,Z1148⟩,(R u113 Z2624 113),Z3880,(R (R Z5786 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6198,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1251,(R (R (R Z7708 u30 30) u94 94) u110 110),Z1251,Z1251⟩,(R u49 Z2701 49),(R Z4062 u76 76)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z6837 u30 30) u94 94) u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u20 Z1414 20),(R u127 Z3062 127),(R Z4580 u100 100)⟩,⟨⟨(R u15 Z518 15),(R Z7014 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1871,Z3397,(R (R Z4969 u76 76) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z7270 u118 118),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,Z2368,Z3697,(R Z5506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1302,(R Z7746 u118 118),Z1302,Z1302⟩,(R u63 Z2814 63),Z4148⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6878 u110 110),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R Z1497 u94 94),(R u127 Z3153 127),(R Z4692 u107 107)⟩,⟨⟨(R u15 Z634 15),Z7079,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1933,Z3465,(R (R Z5013 u76 76) u100 100)⟩,⟨⟨(R u20 Z972 20),(R (R Z7352 u30 30) u94 94),(R u20 Z972 20),(R u20 Z972 20)⟩,(R u113 Z2533 113),Z3820,(R Z5589 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6749,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1337 u94 94),(R u104 (R u88 Z2895 88) 104),Z4350⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6917,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1659,(R (R (R (R Z3227 u94 94) u110 110) u118 118) u128 128),Z4757⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R (R Z7177 u30 30) u94 94),(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,(R u112 (R u104 Z2076 104) 112),Z3561,(R (R Z5054 u76 76) u124 124)⟩,⟨⟨(R u22 Z1032 22),(R Z7466 u118 118),(R u22 Z1032 22),(R u22 Z1032 22)⟩,(R u49 Z2551 49),Z3861,(R (R (R Z5755 u100 100) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6784,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1393,Z2966,Z4512⟩,⟨⟨(R u65 Z446 65),(R (R Z6983 u30 30) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1770,(R u63 Z3268 63),(R Z4867 u100 100)⟩,⟨⟨(R u15 Z764 15),(R (R Z7240 u30 30) u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2210 u44 44),Z3632,(R Z5157 u102 102)⟩,⟨⟨(R u88 Z1159 88),(R Z7648 u110 110),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2635 113),Z3885,(R (R Z5816 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6226 u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1261,(R (R Z7720 u30 30) u94 94),Z1261,Z1261⟩,(R u49 Z2713 49),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u65 Z238 65),(R Z6844 u110 110),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z3092 u44 44),(R (R Z4600 u102 102) u107 107)⟩,⟨⟨(R u79 Z550 79),(R Z7034 u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1880,Z3420,(R Z4978 u76 76)⟩,⟨⟨Z917,(R Z7287 u110 110),Z917,Z917⟩,(R u63 (R u15 Z2420 15) 63),Z3721,(R (R Z5542 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1311 u30 30),(R Z7768 u118 118),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u127 Z2834 127),(R Z4168 u107 107)⟩,⟨⟨(R u15 Z308 15),(R (R Z6890 u30 30) u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3166 127),(R Z4724 u124 124)⟩,⟨⟨(R u79 Z648 79),(R (R Z7107 u30 30) u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1943,Z3528,(R (R (R Z5019 u76 76) u100 100) u124 124)⟩,⟨⟨(R u20 Z979 20),(R (R Z7412 u30 30) u94 94),(R u20 Z979 20),(R u20 Z979 20)⟩,(R u113 Z2537 113),Z3828,(R Z5650 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6755,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1343,(R u49 Z2930 49),Z4366⟩,⟨⟨(R u88 Z382 88),(R (R Z6935 u30 30) u94 94),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3237 63),(R Z4816 u100 100)⟩,⟨⟨(R u15 Z732 15),(R (R Z7191 u30 30) u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2096,Z3589,(R Z5113 u124 124)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7585 u30 30) u94 94),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u113 Z2576 113),Z3866,(R (R Z5760 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6817,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 Z1402 20),(R Z2989 u42 42),Z4524⟩,⟨⟨(R u65 Z452 65),(R (R (R Z6990 u30 30) u94 94) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1789,Z3317,(R Z4910 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7246 u30 30) u94 94) u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2300,Z3641,(R Z5190 u124 124)⟩,⟨⟨(R u88 Z1216 88),(R Z7663 u110 110),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2658,Z3980,Z5962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z6519 u30 30) u94 94) u110 110),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1285,(R (R (R Z7730 u30 30) u94 94) u118 118),Z1285,Z1285⟩,(R u113 Z2744 113),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨Z262,(R Z6852 u110 110),Z262,Z262⟩,(R Z1471 u30 30),(R Z3096 u44 44),(R Z4620 u102 102)⟩,⟨⟨Z576,Z7047,Z576,Z576⟩,Z1897,Z3436,(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u20 Z926 20),(R Z7292 u118 118),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u49 Z2524 49),Z3739,(R Z5558 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6729 u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1318,(R (R Z7792 u110 110) u118 118),Z1318,Z1318⟩,(R u127 Z2852 127),Z4314⟩,⟨⟨(R u15 Z320 15),(R (R Z6906 u30 30) u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u127 (R u79 Z1598 79) 127),Z3188,(R Z4737 u76 76)⟩,⟨⟨Z671,(R (R Z7127 u30 30) u94 94),Z671,Z671⟩,(R Z2002 u40 40),Z3538,(R (R Z5024 u76 76) u102 102)⟩,⟨⟨(R u20 Z986 20),(R (R Z7441 u30 30) u94 94),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u49 Z2543 49),Z3832,(R Z5709 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6762 u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1370,(R u113 Z2947 113),(R Z4388 u102 102)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z6960 u30 30) u94 94),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3253 127),(R Z4849 u100 100)⟩,⟨⟨(R u79 Z748 79),(R (R Z7216 u30 30) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2165 106) 108),Z3613,(R Z5139 u102 102)⟩,⟨⟨(R u22 Z1086 22),Z7631,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u49 Z2595 49),Z3875,(R (R Z5774 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6826,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1406,(R u106 Z3008 106),Z4552⟩,⟨⟨Z471,(R Z6997 u110 110),Z471,Z471⟩,(R (R Z1815 u100 100) u107 107),Z3321,(R (R Z4919 u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7254,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R (R Z2342 u110 110) u111 111),Z3661,(R Z5465 u100 100)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z7688 u30 30) u94 94),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u20 Z2666 20),(R Z4014 u102 102),Z5998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14307 ok14307)

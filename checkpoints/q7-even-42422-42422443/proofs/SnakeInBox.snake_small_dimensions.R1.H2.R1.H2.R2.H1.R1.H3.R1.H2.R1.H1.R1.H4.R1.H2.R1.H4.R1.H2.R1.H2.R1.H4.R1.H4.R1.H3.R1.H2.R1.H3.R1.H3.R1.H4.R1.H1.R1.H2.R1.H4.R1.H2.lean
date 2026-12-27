import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s25937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913072144) (lf 57349) (lf 57349)) (node (lf 32438747488267) (lf 136353804058710) (lf 32438747488267) (lf 32438747488267)) (node (lf 103367511432038939215151126) (lf 666609712007053320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490079) (lf 7748515317645549535288) (lf 3490079) (lf 3490079))) (node (node (lf 13624369291) (lf 1117004867975086104) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 846753702135431180) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 7748299120674179547148) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 14429905047) (lf 136353132675118) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 1004410480049553444) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 6789167512429386874900) (lf 16040943787) (lf 16040943787)) (lf 918823944650850332)) (node (node (lf 221199) (lf 16913465408) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 1044940129259290680) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980599021) (lf 7453313358275015016484) (lf 16980599021) (lf 16980599021)) (lf 117658683834454))) (node (node (node (lf 1204363) (lf 117655261069328) (lf 1204363) (lf 1204363)) (node (lf 1351821) (lf 129755190755423) (lf 1351821) (lf 1351821)) (node (lf 5973401625) (lf 945837291111350280) (lf 5973401625) (lf 5973401625)) (node (lf 3359031) (lf 8560181066288524214332) (lf 3359031) (lf 3359031))) (node (node (lf 13892706439) (lf 109961632137244) (lf 13892706439) (lf 13892706439)) (node (lf 16711622809) (lf 1044940126306500620) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 8707610877302113878028) (lf 1925351) (lf 1925351)) (lf 3482023)) (node (node (lf 119309428007061) (lf 1008916279908368438) (lf 119309428007061) (lf 119309428007061)) (node (lf 12027664488512300269574) (lf 1062972118612672548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135037413930598604) (lf 8560117993903508357140) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1008906383028650038)) (node (node (lf 1826967) (lf 138552828035158) (lf 1826967) (lf 1826967)) (node (lf 1062962225558880396) (lf 1062952873400983612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105567) (lf 7748524313849688014884) (lf 2105567) (lf 2105567)) (lf 16913465507))) (node (node (node (lf 10000375941) (lf 8264843990133075312664) (lf 10000375941) (lf 10000375941)) (node (lf 133602945163411) (lf 122608700391432) (lf 133602945163411) (lf 133602945163411)) (node (lf 1117015867454570648) (lf 828755793682972680) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178821) (lf 8560235114981610897478) (lf 3178821) (lf 3178821))) (node (node (lf 14161240211) (lf 138548934606876) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 1004406080929234964) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 8707709956493916209164) (lf 7047274567) (lf 7047274567)) (lf 89620666875920)) (node (node (lf 14698111123) (lf 136352865140794) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147973) (lf 1044928579018416170) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712130803) (lf 7748542319452104507412) (lf 16712130803) (lf 16712130803)) (lf 117658683621440)) (node (node (lf 15100813465) (lf 8265105227498765598796) (lf 15100813465) (lf 15100813465)) (node (lf 7583948817) (lf 909835989198389318) (lf 7583948817) (lf 7583948817)) (node (lf 17249050849) (lf 7305757421183091310630) (lf 17249050849) (lf 17249050849)) (lf 109961631989776))) (node (node (node (lf 891803995751956615) (lf 918817891968090136) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3825508373) (lf 129749620613128) (lf 3825508373) (lf 3825508373)) (node (lf 14698520733) (lf 909830483788398600) (lf 14698520733) (lf 14698520733)) (lf 3211601)) (node (node (lf 85771907383428) (lf 1135030261869445148) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 1044916484390510612) (lf 516155) (lf 516155)) (node (lf 24160108649) (lf 6789140490831622602772) (lf 24160108649) (lf 24160108649)) (lf 16912769040)) (node (node (lf 10537361549) (lf 927853678659469376) (lf 10537361549) (lf 10537361549)) (node (lf 120410416455883) (lf 972882534818578482) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153058410315055288) (lf 6567806592340562624548) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 123158725681248)) (node (node (lf 30239724199943) (lf 8265123242996786741326) (lf 30239724199943) (lf 30239724199943)) (node (lf 981902380672499858) (lf 1044957722653294666) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293449) (lf 6936804531906789441586) (lf 3293449) (lf 3293449)) (lf 102262098051088)))) (node (node (node (node (lf 90119) (lf 1008918473160097808) (lf 90119) (lf 90119)) (node (lf 15772115115) (lf 1117015867520712794) (lf 15772115115) (lf 15772115115)) (node (lf 135804250415303) (lf 846753699786227720) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309861) (lf 7969903268128231079992) (lf 3309861) (lf 3309861))) (node (node (lf 42333143965709) (lf 927825093638864920) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925158) (lf 1004410478438940684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297)) (lf 3178857)) (node (node (lf 48929945329673) (lf 138553095569454) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840344261) (lf 909817291058266148) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 6789203541226405904404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 138549405122588)) (node (node (lf 86441664369572614215221262) (lf 1008918480139583564) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5167947789) (lf 882810542942093372) (lf 5167947789) (lf 5167947789)) (node (lf 16980484285) (lf 7231970443788607258660) (lf 16980484285) (lf 16980484285)) (lf 1008926174237950042))) (node (node (node (lf 7158066364012550996100) (lf 119854284357648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1941645) (lf 105013292728328) (lf 1941645) (lf 1941645)) (node (lf 123709622509769) (lf 747687700647411720) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440955) (lf 8707809062073997606972) (lf 3440955) (lf 3440955))) (node (node (lf 10035172900632860393480) (lf 7527091322972686172188) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 67623924949035) (lf 1062926485121916940) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 7969795157547918180364) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 972878684850667668) (lf 7896125297933001785398) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 127007486189767) (lf 1004410480183771174) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 7453331363877431509012) (lf 16040911055) (lf 16040911055)) (lf 102265520652346)) (node (node (lf 2214830105) (lf 123158725001312) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 909834883244310596) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056415) (lf 8707773020082839044132) (lf 2056415) (lf 2056415)) (lf 83567178874896))) (node (node (node (lf 13221666949) (lf 1008889885857529880) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177395601554) (lf 111063492804616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 882803388063301640) (lf 1794139) (lf 1794139)) (node (lf 3342661) (lf 8560262143176444936274) (lf 3342661) (lf 3342661))) (node (node (lf 1677893651) (lf 136352864895004) (lf 1677893651) (lf 1677893651)) (node (lf 9224227823600260169882) (lf 891794096455729172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375)) (lf 10939269136)) (node (node (lf 8043618171440365453450) (lf 1135019268766269498) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118760746303684) (lf 1062972119015325738) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880279) (lf 8560235087493820203028) (lf 16577880279) (lf 16577880279)) (lf 10939662400)) (node (node (lf 319523) (lf 8265123241897275113548) (lf 319523) (lf 319523)) (node (lf 7584096273) (lf 945864779774967878) (lf 7584096273) (lf 7584096273)) (node (lf 3187075) (lf 8707836071577133973542) (lf 3187075) (lf 3187075)) (lf 138548934311952))) (node (node (node (lf 1188963496369373188) (lf 136349642915864) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 499749) (lf 1004384090159480844) (lf 499749) (lf 499749)) (node (lf 16980385949) (lf 972885277557686280) (lf 16980385949) (lf 16980385949)) (lf 3342673)) (node (node (lf 5838675991) (lf 1008906378532012078) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 1062972117538930708) (lf 1564855) (lf 1564855)) (node (lf 15638241481) (lf 7453223277486374420500) (lf 15638241481) (lf 15638241481)) (lf 109964250251288)) (node (node (lf 10805813389) (lf 136353132675136) (lf 10805813389) (lf 10805813389)) (node (lf 129207314800843) (lf 1044957721042681906) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056315) (lf 7748398213060121411620) (lf 2056315) (lf 2056315)) (lf 16913072323)) (node (node (lf 15503646887) (lf 1008919573745631310) (lf 15503646887) (lf 15503646887)) (node (lf 5973368901) (lf 972892974609006674) (lf 5973368901) (lf 5973368901)) (node (lf 3326221) (lf 7231970451485188653106) (lf 3326221) (lf 3326221)) (lf 112155286831120)))) (node (node (node (node (lf 1106053) (lf 963883575726948368) (lf 1106053) (lf 1106053)) (node (lf 1548459) (lf 138555109933152) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 738671705165299720) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309863) (lf 8560262128882793775160) (lf 3309863) (lf 3309863))) (node (node (lf 9887797112474236461060) (lf 1117010365533306904) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1515577) (lf 909832137485139980) (lf 1515577) (lf 1515577)) (node (lf 1153045214564909216) (lf 6936714439023520940044) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309929)) (node (node (lf 84628054252200188107210772) (lf 16643915822) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1026932878649893058) (lf 1004418176631062564) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1639371844329750604) (lf 8560090972305744085012) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 16912769070)) (node (node (lf 1564833) (lf 1008919579651211342) (lf 1564833) (lf 1564833)) (node (lf 130305886871749) (lf 945859282216828988) (lf 130305886871749) (lf 130305886871749)) (node (lf 1056863) (lf 7969840206738331500580) (lf 1056863) (lf 1056863)) (lf 138553096167514))) (node (node (node (lf 2483101701) (lf 16643915792) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 90166329114632) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441666201) (lf 846766893925957640) (lf 119311441666201) (lf 119311441666201)) (node (lf 3350935) (lf 8560199085085080240196) (lf 3350935) (lf 3350935))) (node (node (lf 5570453523) (lf 837755300114546716) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124557991190806554) (lf 1004392886789505044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709733) (lf 7231952416195958210572) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 3959660571) (lf 138555109589046) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 1062972118746890278) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880275) (lf 7305793440084505690132) (lf 16577880275) (lf 16577880275)) (lf 981886984287633466)) (node (node (lf 2214797329) (lf 16913072240) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 1004418178778546244) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023615) (lf 8560262117887677497380) (lf 2023615) (lf 2023615)) (lf 963853888912556048))) (node (node (node (lf 2617319431) (lf 7527091320773662916632) (lf 2617319431) (lf 2617319431)) (node (lf 466995) (lf 115455096930312) (lf 466995) (lf 466995)) (node (lf 14698569883) (lf 882806686598234120) (lf 14698569883) (lf 14698569883)) (lf 3260743)) (node (node (lf 204821) (lf 8265060165114212745244) (lf 204821) (lf 204821)) (node (lf 4094124061) (lf 1004413777510744084) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 7969939272735994298380) (lf 16040911015) (lf 16040911015)) (lf 112161125400592)) (node (node (lf 10477894764999764770828) (lf 136351925010490) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127557845983428) (lf 1004406082942500914) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577650871) (lf 8707908119275567382548) (lf 16577650871) (lf 16577650871)) (lf 16913031232)) (node (node (lf 1368227) (lf 1135030265090670668) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 1062958370959122502) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7231952432688632627242) (lf 3252619) (lf 3252619)) (lf 16643375120))) (node (node (node (lf 5033271307) (lf 1008916277895102488) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 860280996711710732) (lf 1499191) (lf 1499191)) (node (lf 138553499271324) (lf 1062964968028782600) (lf 138553499271324) (lf 138553499271324)) (lf 3359063)) (node (node (lf 10268893331) (lf 138550947823662) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 860285396368900132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 8707601874500905631764) (lf 7315742795) (lf 7315742795)) (lf 89620399128600)) (node (node (lf 12684861589) (lf 113257214492736) (lf 12684861589) (lf 12684861589)) (node (lf 8043708269824413548682) (lf 860290895269298232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980599003) (lf 6936777502612443775012) (lf 16980599003) (lf 16980599003)) (lf 136353133387852)) (node (node (lf 1515687) (lf 138552290443342) (lf 1515687) (lf 1515687)) (node (lf 5570600981) (lf 1062964968028889170) (lf 5570600981) (lf 5570600981)) (node (lf 3424537) (lf 7969876243231931924530) (lf 3424537) (lf 3424537)) (lf 16643522576)))) (node (node (node (node (lf 1597573) (lf 136353266909200) (lf 1597573) (lf 1597573)) (node (lf 15906201765) (lf 107764958093380) (lf 15906201765) (lf 15906201765)) (node (lf 9076798002144061472918) (lf 828743699054886920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3359023) (lf 7969876248729490063420) (lf 3359023) (lf 3359023))) (node (node (lf 13758603405) (lf 1117015863091527704) (lf 13758603405) (lf 13758603405)) (node (lf 4362543129) (lf 945832893937762316) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 7748371178268217606156) (lf 1925349) (lf 1925349)) (lf 3244397)) (node (node (lf 119307280507029) (lf 918834384642506806) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026932878448541828) (lf 1044940127917113380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726093) (lf 7305739396888977145876) (lf 15906726093) (lf 15906726093)) (lf 109964250497078)) (node (node (lf 1564827) (lf 981902379933450326) (lf 1564827) (lf 1564827)) (node (lf 130305886871693) (lf 1044940129527726140) (lf 130305886871693) (lf 130305886871693)) (node (lf 115457138689183988937637950) (lf 7748515306650433257508) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 138553498820704))) (node (node (node (lf 4630618117) (lf 900805697581842456) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 105015708942344) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 1044925280483049480) (lf 136904298930329) (lf 136904298930329)) (node (lf 3473729) (lf 8707809066472044118084) (lf 3473729) (lf 3473729))) (node (node (lf 14161191059) (lf 918820090991345692) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 860285395295158292) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906676901) (lf 8707691942095406694412) (lf 15906676901) (lf 15906676901)) (lf 112161125400643)) (node (node (lf 10537361547) (lf 102262098100282) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 1004410480452206634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16309182643) (lf 8560172037099036901396) (lf 16309182643) (lf 16309182643)) (lf 138550948683834)) (node (node (lf 6509830161) (lf 8265069198701746569292) (lf 6509830161) (lf 6509830161)) (node (lf 7583948877) (lf 1044942872669577284) (lf 7583948877) (lf 7583948877)) (node (lf 8657969249) (lf 7231925408891845099558) (lf 8657969249) (lf 8657969249)) (lf 136349642588176))) (node (node (node (lf 13355835527) (lf 7527109335172172431384) (lf 13355835527) (lf 13355835527)) (node (lf 417829) (lf 127556167467016) (lf 417829) (lf 417829)) (node (lf 15101288653) (lf 972878680487821320) (lf 15101288653) (lf 15101288653)) (lf 3195211)) (node (node (lf 702645114753925252) (lf 8043708243428550230044) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 139100906021021) (lf 972882532805312532) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 8707836057283482812428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 123156241842192)) (node (node (lf 10478020867438799912972) (lf 123158724870208) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 99739700883462732043010058) (lf 891817741525762098) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303956054201) (lf 7305658340891777351716) (lf 141303956054201) (lf 141303956054201)) (lf 113263121031246)) (node (node (lf 160531180961796) (lf 8043744299713359953998) (lf 160531180961796) (lf 160531180961796)) (node (lf 133605361377491) (lf 1004418179181199434) (lf 133605361377491) (lf 133605361377491)) (node (lf 3350935) (lf 8560136020396645777450) (lf 3350935) (lf 3350935)) (lf 100063074762768))) (node (node (node (lf 13624254603) (lf 7896125281440327368728) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 1004400582834143244) (lf 65424633159703) (lf 65424633159703)) (node (lf 794719) (lf 6789068428839538032652) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 12282159251) (lf 112163608428590) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 860290893927120932) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 7231871355800711905300) (lf 16846266603) (lf 16846266603)) (lf 138549405089816)) (node (node (lf 270359) (lf 136354475016256) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 891817741928415288) (lf 1679437) (lf 1679437)) (node (lf 16846250203) (lf 8707664933691781955620) (lf 16846250203) (lf 16846250203)) (lf 113257214492707)) (node (node (lf 1908901) (lf 1135026967226826838) (lf 1908901) (lf 1908901)) (node (lf 565269) (lf 1062968266563772504) (lf 565269) (lf 565269)) (node (lf 3440925) (lf 7969840217733447778360) (lf 3440925) (lf 3440925)) (lf 119860189937680))))) (node (node (node (node (node (lf 90117) (lf 927853678659469328) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 138552827314262) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748167) (lf 738667307118723080) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178789) (lf 7969876246530466807864) (lf 3178789) (lf 3178789))) (node (node (lf 13624500363) (lf 1135019266484568088) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 1004406080392364044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 7969660049559096819724) (lf 1827035) (lf 1827035)) (lf 3162467)) (node (node (lf 7896026202252887867526) (lf 138552155930670) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 891817740586237988) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 6936741465019331723284) (lf 16846250187) (lf 16846250187)) (lf 981874339434151964)) (node (node (lf 778267) (lf 927853686846767180) (lf 778267) (lf 778267)) (node (lf 42336231399437) (lf 1062954527768805432) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980598973) (lf 7969822192339821985828) (lf 16980598973) (lf 16980598973)) (lf 136353804476502))) (node (node (node (lf 1335435) (lf 136353803845648) (lf 1335435) (lf 1335435)) (node (lf 1941669) (lf 105012755791880) (lf 1941669) (lf 1941669)) (node (lf 53332287348761) (lf 972858889278226440) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424567) (lf 8560199080687033729084) (lf 3424567) (lf 3424567))) (node (node (lf 113259295359110) (lf 1008892084880785436) (lf 113259295359110) (lf 113259295359110)) (node (lf 136351858475160) (lf 1044912086343999500) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990887) (lf 6789203536828359393292) (lf 1990887) (lf 1990887)) (lf 3539313)) (node (node (lf 119309428072601) (lf 109963377508406) (lf 119309428072601) (lf 119309428072601)) (node (lf 12027736546106338197510) (lf 1004396186532397094) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 8707691946493453205524) (lf 1957999) (lf 1957999)) (lf 100066497790006)) (node (node (lf 1564815) (lf 1008926176720978010) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 891820491177246788) (lf 1695823) (lf 1695823)) (node (lf 2105535) (lf 8560181053094384680996) (lf 2105535) (lf 2105535)) (lf 16913465539))) (node (node (node (lf 11074117765) (lf 702645112269930520) (lf 11074117765) (lf 11074117765)) (node (lf 133603213598867) (lf 108864469516296) (lf 133603213598867) (lf 133603213598867)) (node (lf 1117012018962432152) (lf 846770192460890120) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195205) (lf 8560235117180634153034) (lf 3195205) (lf 3195205))) (node (node (lf 14161436819) (lf 918844285615964188) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 882810540257738772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 7453367388276404027404) (lf 7047274535) (lf 7047274535)) (lf 10939121680)) (node (node (lf 12550627467) (lf 138551888396346) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906183) (lf 1044957720505810986) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712130791) (lf 8560199058696801173524) (lf 16712130791) (lf 16712130791)) (lf 119857706909760)) (node (node (lf 123156108116120) (lf 963882477960216652) (lf 123156108116120) (lf 123156108116120)) (node (lf 7584096333) (lf 909835982755938374) (lf 7584096333) (lf 7584096333)) (node (lf 17249018081) (lf 8560136018197622521894) (lf 17249018081) (lf 17249018081)) (lf 918820090991050768))) (node (node (node (lf 9739988966106397196292) (lf 927825091357048856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 466981) (lf 129757338238984) (lf 466981) (lf 466981)) (node (lf 16980336797) (lf 1044938474622779400) (lf 16980336797) (lf 16980336797)) (lf 3244369)) (node (node (lf 85772108734596) (lf 136349911744540) (lf 85772108734596) (lf 85772108734596)) (node (lf 516151) (lf 1044957719029415956) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 6936714443421567451156) (lf 16712016103) (lf 16712016103)) (lf 819744752580083736)) (node (node (lf 12684861595) (lf 963882476215304256) (lf 12684861595) (lf 12684861595)) (node (lf 129206509478091) (lf 1004421476105519154) (lf 129206509478091) (lf 129206509478091)) (node (lf 1121531562716496056) (lf 6789167521225479897124) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 13423370352)) (node (node (lf 56628540203047) (lf 981897975981359182) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089988771729391762) (lf 1062960575552520266) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3326217) (lf 7231952437086679138354) (lf 3326217) (lf 3326217)) (lf 136351924568080)))) (node (node (node (node (lf 155655) (lf 112157702848528) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 136354072494170) (lf 15771984011) (lf 15771984011)) (node (lf 119311441649815) (lf 882782497342062600) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326245) (lf 8707773031077955321912) (lf 3326245) (lf 3326245))) (node (node (lf 9887797105876965343236) (lf 1135020365996212248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 891817738975625228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450662432) (lf 6272631652368769122316) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3211625)) (node (node (lf 48932092846101) (lf 123152819290158) (lf 48932092846101) (lf 48932092846101)) (node (lf 112713432342661) (lf 1004413778584485924) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 6936777493816350752788) (lf 1941613) (lf 1941613)) (lf 112161125400622)) (node (node (lf 1319067) (lf 112163608723532) (lf 1319067) (lf 1319067)) (node (lf 7315496973) (lf 882808887433527356) (lf 7315496973) (lf 7315496973)) (node (lf 1153060609606910140) (lf 7305757420083579682852) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1008926176385433690))) (node (node (node (lf 1089541) (lf 123152819290128) (lf 1089541) (lf 1089541)) (node (lf 15906152589) (lf 81370235961352) (lf 15906152589) (lf 15906152589)) (node (lf 136904298930391) (lf 765702099425329160) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473723) (lf 8560262131081817030716) (lf 3473723) (lf 3473723))) (node (node (lf 1204243) (lf 900822190524940316) (lf 1204243) (lf 1204243)) (node (lf 67623924883483) (lf 1062972117002059788) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 8560090967907697573900) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 972878685320454294) (lf 1117004869988352054) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 113812943986823) (lf 1004413778718703654) (lf 113812943986823) (lf 113812943986823)) (node (lf 131407344877774) (lf 7969840197942238478356) (lf 131407344877774) (lf 131407344877774)) (lf 109963646361658)) (node (node (lf 2214830097) (lf 136354475868256) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717199) (lf 1004413780731969604) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056383) (lf 7969939285930133831716) (lf 2056383) (lf 2056383)) (lf 109961363521552))) (node (node (node (lf 13221798021) (lf 83570400280600) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376418857106) (lf 111057050353672) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12765570287405265141786) (lf 972875381952888840) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162439) (lf 8707836095766389784658) (lf 3162439) (lf 3162439))) (node (node (lf 1946361877) (lf 138551888150556) (lf 1946361877) (lf 1946361877)) (node (lf 1548349) (lf 1004411578487455764) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 7748542315054057996300) (lf 15638257863) (lf 15638257863)) (lf 13086752784)) (node (node (lf 1286173) (lf 927843785336537146) (lf 1286173) (lf 1286173)) (node (lf 127556839325892) (lf 860288695843356722) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577880247) (lf 8707809040083765051412) (lf 16577880247) (lf 16577880247)) (lf 13087146048)) (node (node (lf 352291) (lf 1135026966555738188) (lf 352291) (lf 352291)) (node (lf 1513271053890732108) (lf 1044943978019749958) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 3195139) (lf 6789203553321033809962) (lf 3195139) (lf 3195139)) (lf 102258474074128))) (node (node (node (lf 1188963496839159814) (lf 138548666171416) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 499733) (lf 860277698176778252) (lf 499733) (lf 499733)) (node (lf 16980222109) (lf 945864778902454280) (lf 16980222109) (lf 16980222109)) (lf 3162451)) (node (node (lf 3691175955) (lf 138550679355438) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238779568160) (lf 860278799299035172) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016073) (lf 7748371182666264117268) (lf 16712016073) (lf 16712016073)) (lf 918823944382414872)) (node (node (lf 12684894365) (lf 138552155930688) (lf 12684894365) (lf 12684894365)) (node (lf 120410416439435) (lf 1062954527366152242) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255135803) (lf 8560054952304818077732) (lf 8255135803) (lf 8255135803)) (lf 981896879892283468)) (node (node (lf 1035927981061849222) (lf 1117015866715406414) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 729171) (lf 1044950569250971730) (lf 729171) (lf 729171)) (node (lf 3457297) (lf 7969840214434912895026) (lf 3457297) (lf 3457297)) (lf 113254932676624)))) (node (node (node (node (lf 1138821) (lf 981897974504865808) (lf 1138821) (lf 1138821)) (node (lf 1400973) (lf 16913465456) (lf 1400973) (lf 1400973)) (node (lf 9076798002144061571270) (lf 747678904554258440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326247) (lf 8707836081472738623544) (lf 3326247) (lf 3326247))) (node (node (lf 10537246859) (lf 8265123213309972791320) (lf 10537246859) (lf 10537246859)) (node (lf 4362543159) (lf 909804096918732812) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 7231862344203410636812) (lf 876647) (lf 876647)) (lf 3342697)) (node (node (lf 84628054252196339615170568) (lf 16912351278) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 918844288368394372) (lf 972882533879054372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 200118431989836) (lf 8707664924895688933396) (lf 200118431989836) (lf 200118431989836)) (lf 837769597188259894)) (node (node (lf 1826977) (lf 113263120351310) (lf 1826977) (lf 1826977)) (node (lf 112713566560397) (lf 1004418178241675324) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 8560136017098110894116) (lf 1007735) (lf 1007735)) (lf 123156241973344))) (node (node (node (lf 4630585349) (lf 16912351248) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 122606552645640) (lf 61026049810471) (lf 61026049810471)) (node (lf 136903762043033) (lf 882795691481792520) (lf 136903762043033) (lf 136903762043033)) (node (lf 3375425) (lf 8707773037675025088580) (lf 3375425) (lf 3375425))) (node (node (lf 10134659219) (lf 1116994972638724124) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 860278798225293332) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 7453313345080875483148) (lf 15638241477) (lf 15638241477)) (lf 3506559)) (node (node (lf 6107144219) (lf 109963645550650) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 860285396771553322) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880243) (lf 7453367392674450538516) (lf 16577880243) (lf 16577880243)) (lf 1008908582051905594)) (node (node (lf 4362346521) (lf 16913465544) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998050958) (lf 972885278027612228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1958111) (lf 8707836070477622345764) (lf 1958111) (lf 1958111)) (lf 981868287690473488))) (node (node (node (lf 4764803079) (lf 8264961083723387158552) (lf 4764803079) (lf 4764803079)) (node (lf 4094058533) (lf 122609640030216) (lf 4094058533) (lf 4094058533)) (node (lf 16846119115) (lf 891813885987192840) (lf 16846119115) (lf 16846119115)) (lf 3293511)) (node (node (lf 237589) (lf 918820093407363100) (lf 237589) (lf 237589)) (node (lf 4362575901) (lf 945860935041040404) (lf 4362575901) (lf 4362575901)) (node (lf 16577781959) (lf 8560235083095773691916) (lf 16577781959) (lf 16577781959)) (lf 117658683621392)) (node (node (lf 10478020867438799962132) (lf 138550948266042) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1663051) (lf 882810542271004722) (lf 1663051) (lf 1663051)) (node (lf 136905775456473) (lf 6789149506826970382372) (lf 136905775456473) (lf 136905775456473)) (lf 112163608428579)) (node (node (lf 1400995) (lf 136353132970060) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 1062972120894373958) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 7969822195638356869162) (lf 3285391) (lf 3285391)) (lf 16911810576))) (node (node (node (lf 5033517067) (lf 109961364242456) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 765688908842614796) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553096503452) (lf 1062968266563715080) (lf 138553096503452) (lf 138553096503452)) (lf 3277145)) (node (node (lf 10268893319) (lf 123151745286190) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 1004400584444756004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 6567788569145960087572) (lf 7315742763) (lf 7315742763)) (lf 107212585173016)) (node (node (lf 12684861581) (lf 136353803845696) (lf 12684861581) (lf 12684861581)) (node (lf 8634004080183119200394) (lf 1004406083345154104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980598971) (lf 7231925407792333471780) (lf 16980598971) (lf 16980598971)) (lf 136353133649996)) (node (node (lf 1908903) (lf 8265123247394833252438) (lf 1908903) (lf 1908903)) (node (lf 679957) (lf 1062972121699680338) (lf 679957) (lf 679957)) (node (lf 3490073) (lf 8707746006181656166450) (lf 3490073) (lf 3490073)) (lf 16911958032)))) (node (node (node (node (lf 1138823) (lf 138552290164752) (lf 1138823) (lf 1138823)) (node (lf 12684976269) (lf 111063492976714) (lf 12684976269) (lf 12684976269)) (node (lf 9076798001593970114710) (lf 846758097832804360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408175) (lf 8560172059089269456956) (lf 3408175) (lf 3408175))) (node (node (lf 918820095354028164) (lf 1135030261601009688) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12416639129) (lf 1004418175020449804) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 7969732107153134878732) (lf 1990885) (lf 1990885)) (lf 3309933)) (node (node (lf 119309428007063) (lf 1008906378532094006) (lf 119309428007063) (lf 119309428007063)) (node (lf 1630279) (lf 1044925280483532836) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 7453313349478921994260) (lf 16980484325) (lf 16980484325)) (lf 918834390481076278)) (node (node (lf 1826971) (lf 1008923977697722454) (lf 1826971) (lf 1826971)) (node (lf 15906480325) (lf 1044938474623066172) (lf 15906480325) (lf 15906480325)) (node (lf 2105595) (lf 7969876235535350530084) (lf 2105595) (lf 2105595)) (lf 16644333680))) (node (node (node (lf 2483200005) (lf 7526974227183351070744) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 105015977410568) (lf 3959873587) (lf 3959873587)) (node (lf 136903761928345) (lf 1062939679260966920) (lf 136903761928345) (lf 136903761928345)) (node (lf 3506497) (lf 8560262135479863541828) (lf 3506497) (lf 3506497))) (node (node (lf 12013723795) (lf 1008892084880932892) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 1004400583371014164) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369543845) (lf 7231970430594467725324) (lf 15369543845) (lf 15369543845)) (lf 123156241842243)) (node (node (lf 12550643867) (lf 136351924617274) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 909832139498405930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126035163082014898) (lf 8707745989688981749780) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 13423108160)) (node (node (lf 6510092321) (lf 927853680941187148) (lf 6510092321) (lf 6510092321)) (node (lf 5302231057) (lf 1044957722250641476) (lf 5302231057) (lf 5302231057)) (node (lf 8657969217) (lf 6936804525309719674918) (lf 8657969217) (lf 8657969217)) (lf 138548665843728))) (node (node (node (lf 11208417415) (lf 837753101091291160) (lf 11208417415) (lf 11208417415)) (node (lf 417813) (lf 127550328922120) (lf 417813) (lf 417813)) (node (lf 16980386011) (lf 1044936275599491080) (lf 16980386011) (lf 16980386011)) (lf 3244363)) (node (node (lf 702645114753925252) (lf 8265069172313467502620) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980091037) (lf 972858889748545556) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841)) (lf 10939662352)) (node (node (lf 86322065875085) (lf 13422690368) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291179273090748661770) (lf 1004411580500721714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835801273) (lf 7969741127546529169444) (lf 136904835801273) (lf 136904835801273)) (lf 117661167542358)) (node (node (lf 1351813) (lf 8265105228598277226574) (lf 1351813) (lf 1351813)) (node (lf 133605092909203) (lf 972888576562495562) (lf 133605092909203) (lf 133605092909203)) (node (lf 3178761) (lf 7748524317148222898218) (lf 3178761) (lf 3178761)) (lf 136351656099856))) (node (node (node (lf 11476787339) (lf 8043699234030272217112) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 860288693293219852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 6936642381429482881036) (lf 778331) (lf 778331)) (lf 3408225)) (node (node (lf 14429642899) (lf 123158724870190) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1004406082002976804) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 7748380189865518874644) (lf 15906726091) (lf 15906726091)) (lf 819744752848519196)) (node (node (lf 270351) (lf 138553498271808) (lf 270351) (lf 270351)) (node (lf 5167996997) (lf 1004418177973239864) (lf 5167996997) (lf 5167996997)) (node (lf 16846250171) (lf 6936804524210208047140) (lf 16846250171) (lf 16846250171)) (lf 138552290861134)) (node (node (lf 1908921) (lf 1008923971792142422) (lf 1908921) (lf 1908921)) (node (lf 1531272257321074708) (lf 1062977068226936936) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3473693) (lf 8560136028093227171896) (lf 3473693) (lf 3473693)) (lf 123158724870160))))) (node (node (node (node (node (lf 155653) (lf 963882476215304208) (lf 155653) (lf 155653)) (node (lf 10994736881380117200906) (lf 138555109851222) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804250415315) (lf 801717702841434120) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195173) (lf 8707746009480191049784) (lf 3195173) (lf 3195173))) (node (node (lf 7453250302387237781643) (lf 8043708241229526974488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 882810539720867852) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 8559955859918876213260) (lf 1827031) (lf 1827031)) (lf 3309923)) (node (node (lf 1253401) (lf 1008923970718318638) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 891802892548751396) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 7231889370199221420052) (lf 16846250155) (lf 16846250155)) (lf 1008895937198424092)) (node (node (lf 778263) (lf 963882483865796684) (lf 778263) (lf 778263)) (node (lf 59928551710733) (lf 1062950674377728056) (lf 59928551710733) (lf 59928551710733)) (node (lf 17249050861) (lf 8560118002699601379364) (lf 17249050861) (lf 17249050861)) (lf 136353804738646))) (node (node (node (lf 1335443) (lf 138552827101200) (lf 1335443) (lf 1335443)) (node (lf 1548429) (lf 76972189384712) (lf 1548429) (lf 1548429)) (node (lf 6510288921) (lf 1044916484389896200) (lf 6510288921) (lf 6510288921)) (node (lf 3359035) (lf 8707773033276978577468) (lf 3359035) (lf 3359035))) (node (node (lf 1140973581) (lf 85769423536156) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 1044957718492545036) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 6936777489418304241676) (lf 1892515) (lf 1892515)) (lf 3252619)) (node (node (lf 828750302635278484) (lf 136352865108022) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12027736550504384708614) (lf 860285396503117862) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 7231970434992514236436) (lf 7584210991) (lf 7584210991)) (lf 136351656992822)) (node (node (lf 1826959) (lf 119860190117978) (lf 1826959) (lf 1826959)) (node (lf 5302214727) (lf 891820484734795844) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 8707755005684329529380) (lf 2056439) (lf 2056439)) (lf 702645106632753168))) (node (node (node (lf 13221601413) (lf 1116978479695626264) (lf 13221601413) (lf 13221601413)) (node (lf 837769598262853778) (lf 108858027065352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9150593986187843141784) (lf 828760191729549320) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227973) (lf 8707809069770579001418) (lf 3227973) (lf 3227973))) (node (node (lf 7748434236364146507923) (lf 1008916278163537948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 882786897200971796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 7748515293456293724172) (lf 6912794663) (lf 6912794663)) (lf 100066497314832)) (node (node (lf 14698111115) (lf 7896125300132025040954) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906181) (lf 1062954526829281322) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712130775) (lf 8707773011286746021908) (lf 16712130775) (lf 16712130775)) (lf 123156241842240)) (node (node (lf 1335331) (lf 1117010369022967884) (lf 1335331) (lf 1335331)) (node (lf 6510190609) (lf 1004413780866187334) (lf 6510190609) (lf 6510190609)) (node (lf 141304157634784) (lf 7748515307749944885286) (lf 141304157634784) (lf 141304157634784)) (lf 1008892084880637968))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857677336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 466965) (lf 860268902083624972) (lf 466965) (lf 466965)) (node (lf 16980385997) (lf 1062952873400696840) (lf 16980385997) (lf 16980385997)) (lf 3260753)) (node (node (lf 1237015) (lf 138548935000092) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 1062954525352886292) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 7231862348601457147924) (lf 15638257865) (lf 15638257865)) (lf 837759151089598488)) (node (node (lf 88521223348365) (lf 1008918473160097856) (lf 88521223348365) (lf 88521223348365)) (node (lf 113813212455051) (lf 1044940128856637490) (lf 113813212455051) (lf 113813212455051)) (node (lf 9445854497302006923448) (lf 7231889378995314442276) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 16644636867)) (node (node (lf 10847144912192639614982) (lf 1117012568180473934) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 1062960569982378058) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3244301) (lf 8560118010396182773810) (lf 3244301) (lf 3244301)) (lf 138550947823632)))) (node (node (node (node (lf 155659) (lf 136353132675088) (lf 155659) (lf 155659)) (node (lf 1053944578863022218) (lf 136354475147360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164807) (lf 945832893064773640) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162407) (lf 7969939296925250109496) (lf 3162407) (lf 3162407))) (node (node (lf 9887797112474236461066) (lf 8043744270026546003992) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 9076653869361651826838) (lf 891789698409218060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821465) (lf 6567779557548658819084) (lf 17248821465) (lf 17248821465)) (lf 3228009)) (node (node (lf 48932092846089) (lf 136354475016238) (lf 48932092846089) (lf 48932092846089)) (node (lf 125907571875973) (lf 945860936114782244) (lf 125907571875973) (lf 125907571875973)) (node (lf 1639371844329750604) (lf 7231925398996240449556) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 123156241842222)) (node (node (lf 1319063) (lf 136353133690956) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 891816086688284732) (lf 59928551661581) (lf 59928551661581)) (node (lf 1056891) (lf 7453331372673524531236) (lf 1056891) (lf 1056891)) (lf 119857707090010))) (node (node (node (lf 872488965) (lf 136354475016208) (lf 872488965) (lf 872488965)) (node (lf 15906349197) (lf 122605478772744) (lf 15906349197) (lf 15906349197)) (node (lf 123709622509721) (lf 801730896981164040) (lf 123709622509721) (lf 123709622509721)) (node (lf 3506491) (lf 8707908141265799938108) (lf 3506491) (lf 3506491))) (node (node (lf 3422724115) (lf 7527109337371195686940) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 860277698713649172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 8707664920497642422284) (lf 1990819) (lf 1990819)) (lf 3416479)) (node (node (lf 972878685320454292) (lf 1117015865104793654) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 127008023060679) (lf 945860936248999974) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194665) (lf 8560136008302017871892) (lf 7584194665) (lf 7584194665)) (lf 918836589504331834)) (node (node (lf 4362346525) (lf 138553499123808) (lf 4362346525) (lf 4362346525)) (node (lf 131405532684431) (lf 945863686705791044) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023663) (lf 8560235096289913225252) (lf 2023663) (lf 2023663)) (lf 918817891967762448))) (node (node (node (lf 882795696851353733) (lf 138548666023960) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8929061901273685835922) (lf 122609103093768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696389844703002650) (lf 1062947375842476040) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211591) (lf 8707908156658962727000) (lf 3211591) (lf 3211591))) (node (node (lf 1946361877) (lf 7600977378459460927516) (lf 1946361877) (lf 1946361877)) (node (lf 4362575931) (lf 909832138022010900) (lf 4362575931) (lf 4362575931)) (node (lf 15638257831) (lf 8560199054298754662412) (lf 15638257831) (lf 15638257831)) (lf 13423108112)) (node (node (lf 33537050976269) (lf 1117012566838296634) (lf 33537050976269) (lf 33537050976269)) (node (lf 1044953874296258756) (lf 1004403883919212594) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781975) (lf 8560262109091584475156) (lf 16577781975) (lf 16577781975)) (lf 16644333632)) (node (node (lf 417827) (lf 1008918474234003532) (lf 417827) (lf 417827)) (node (lf 1513262256589733904) (lf 1044957722384859206) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 3219847) (lf 8560090984400371990570) (lf 3219847) (lf 3219847)) (lf 4295344144))) (node (node (node (lf 1188963496839159812) (lf 918844285347528728) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 303125) (lf 738667311078342668) (lf 303125) (lf 303125)) (node (lf 138553499271372) (lf 972892974139195400) (lf 138553499271372) (lf 138553499271372)) (lf 3277139)) (node (node (lf 3691175943) (lf 1008908577555300398) (lf 3691175943) (lf 3691175943)) (node (lf 11806492703664705601592) (lf 860280998322323492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117020816129425608) (lf 7969732111551181389844) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 918841536568459288)) (node (node (lf 103914386137229) (lf 981897974504865856) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509461643) (lf 1062947375842844722) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980599027) (lf 8707628904894762926116) (lf 16980599027) (lf 16980599027)) (lf 1008918477656555596)) (node (node (lf 1368229) (lf 1135030265224888398) (lf 1368229) (lf 1368229)) (node (lf 5973368853) (lf 1044957723190165586) (lf 5973368853) (lf 5973368853)) (node (lf 3490065) (lf 8560136024794692288562) (lf 3490065) (lf 3490065)) (lf 123151745286160)))) (node (node (node (node (lf 1204357) (lf 1008919572671741968) (lf 1204357) (lf 1204357)) (node (lf 1941675) (lf 105012756471820) (lf 1941675) (lf 1941675)) (node (lf 8191327264458147414166) (lf 765693303332175880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162411) (lf 7453367414664683094076) (lf 3162411) (lf 3162411))) (node (node (lf 13758472331) (lf 1135026963066077208) (lf 13758472331) (lf 13758472331)) (node (lf 3825655833) (lf 1004413776973873164) (lf 3825655833) (lf 3825655833)) (node (lf 1594332549051072546) (lf 7305649320498383061004) (lf 1594332549051072546) (lf 1594332549051072546)) (lf 3178861)) (node (node (lf 84628054252200188107194376) (lf 16913465390) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8412634141899923931268) (lf 972867685841567780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 200118633341004) (lf 6936804515414115024916) (lf 200118633341004) (lf 200118633341004)) (lf 100066497396790)) (node (node (lf 1269911) (lf 136353267908686) (lf 1269911) (lf 1269911)) (node (lf 15906480331) (lf 972882535489667132) (lf 15906480331) (lf 15906480331)) (node (lf 1007727) (lf 8707709969688055742500) (lf 1007727) (lf 1007727)) (lf 136354475565152))) (node (node (node (lf 1409392645) (lf 16913465360) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 105014769303560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136904298930377) (lf 909817289648668680) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408193) (lf 7969939303522319876164) (lf 3408193) (lf 3408193))) (node (node (lf 10403094675) (lf 1135009371148206108) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 1004393986301149204) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241445) (lf 7748461250260765179916) (lf 15638241445) (lf 15638241445)) (lf 3539327)) (node (node (lf 6107389979) (lf 918836583665762362) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 1004406082405629994) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846315731) (lf 7748515297854340235284) (lf 16846315731) (lf 16846315731)) (lf 102265521045562)) (node (node (lf 6509830169) (lf 7896134317226884448332) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 1004421477313478724) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958079) (lf 8707908128071660404772) (lf 1958079) (lf 1958079)) (lf 1008889885857349648))) (node (node (node (lf 4765048839) (lf 819738702581776408) (lf 4765048839) (lf 4765048839)) (node (lf 499763) (lf 118760074313736) (lf 499763) (lf 499763)) (node (lf 14698504347) (lf 909828284765110280) (lf 14698504347) (lf 14698504347)) (lf 3342663)) (node (node (lf 86321931657363) (lf 1117004868243521564) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107357) (lf 945837291984273428) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 8707809035685718540300) (lf 16577781927) (lf 16577781927)) (lf 117660831105040)) (node (node (lf 10478020867438799962124) (lf 138555109621818) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 50033081294923) (lf 882803389875388466) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905775325369) (lf 6936723459416915230756) (lf 136905775325369) (lf 136905775325369)) (lf 112163609141324)) (node (node (lf 1466531) (lf 138552156225612) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 945866985240674378) (lf 6107586579) (lf 6107586579)) (node (lf 3293443) (lf 8707691958588081111082) (lf 3293443) (lf 3293443)) (lf 100059853537296))) (node (node (node (lf 9597722763) (lf 136352864862232) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 860285394758287372) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499156636) (lf 6051198665889813790732) (lf 138553499156636) (lf 138553499156636)) (lf 3359067)) (node (node (lf 12282175639) (lf 7516717102) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 860288694903832612) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 6789149498030877360148) (lf 7181262891) (lf 7181262891)) (lf 136350381834264)) (node (node (lf 6936696433977169445004) (lf 138552827101248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058123378647646346) (lf 882810542673657912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315739) (lf 7969795170742057713700) (lf 16846315739) (lf 16846315739)) (lf 138552156643404)) (node (node (lf 15637880999) (lf 981902374027870294) (lf 15637880999) (lf 15637880999)) (node (lf 729157) (lf 1044953867785855064) (lf 729157) (lf 729157)) (node (lf 3375389) (lf 8707908135768241799218) (lf 3375389) (lf 3375389)) (lf 112163608428560)))) (node (node (node (node (lf 1204359) (lf 981902372551442448) (lf 1204359) (lf 1204359)) (node (lf 15906201741) (lf 115461539487826) (lf 15906201741) (lf 15906201741)) (node (lf 1777753) (lf 882786895388639240) (lf 1777753) (lf 1777753)) (node (lf 3457327) (lf 8707746011679214305340) (lf 3457327) (lf 3457327))) (node (node (lf 3154255887) (lf 136349643309080) (lf 3154255887) (lf 3154255887)) (node (lf 16711622839) (lf 972854491702034444) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 8560027917512914272268) (lf 1876163) (lf 1876163)) (lf 3342701)) (node (node (lf 101715631349909) (lf 100063074844726) (lf 101715631349909) (lf 101715631349909)) (node (lf 56630687883271) (lf 1062954526426628132) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676941) (lf 7748461254658811691028) (lf 15906676941) (lf 15906676941)) (lf 927841589735833654)) (node (node (lf 1237135) (lf 117661166862422) (lf 1237135) (lf 1237135)) (node (lf 13758931085) (lf 1044957721713770556) (lf 13758931085) (lf 13758931085)) (node (lf 2105591) (lf 8560172045895129923620) (lf 2105591) (lf 2105591)) (lf 16644595824))) (node (node (node (lf 4630683653) (lf 7600761203478323494936) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 107764957872136) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117015867454570696) (lf 828753594659684360) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3522881) (lf 8707836088069808390212) (lf 3522881) (lf 3522881))) (node (node (lf 14161207443) (lf 85769423683612) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 1004403881905946644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1062977070777794724) (lf 7453331359479384997900) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 89620398407696)) (node (node (lf 14698127515) (lf 138550947872826) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 1004418177033715754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023543) (lf 7453376399873705295892) (lf 2023543) (lf 2023543)) (lf 112161125400640)) (node (node (lf 10805813401) (lf 1135020369485873228) (lf 10805813401) (lf 10805813401)) (node (lf 7584096335) (lf 1062957271447494724) (lf 7584096335) (lf 7584096335)) (node (lf 8657838145) (lf 7453313359374526644262) (lf 8657838145) (lf 8657838145)) (lf 85764994203664))) (node (node (node (lf 13355901063) (lf 1135009370879770648) (lf 13355901063) (lf 13355901063)) (node (lf 4094107685) (lf 127558314950664) (lf 4094107685) (lf 4094107685)) (node (lf 15101288605) (lf 1062950674377408520) (lf 15101288605) (lf 15101288605)) (lf 3293515)) (node (node (lf 85772108734610) (lf 927827292662120476) (lf 85772108734610) (lf 85772108734610)) (node (lf 138551150198940) (lf 1004421474092253204) (lf 138551150198940) (lf 138551150198940)) (node (lf 197919610052710) (lf 6272631656766815633428) (lf 197919610052710) (lf 197919610052710)) (lf 16644333584)) (node (node (lf 103914386186389) (lf 16644636736) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233316286277107722) (lf 909832140035276850) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1153058410315186392) (lf 8560036937906308562980) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 119860190797914)) (node (node (lf 1876133) (lf 963883577471844430) (lf 1876133) (lf 1876133)) (node (lf 133605361344659) (lf 1044946177043005514) (lf 133605361344659) (lf 133605361344659)) (node (lf 3211529) (lf 7748542331546732412970) (lf 3211529) (lf 3211529)) (lf 138550679355408))) (node (node (node (lf 13624270987) (lf 8265060162915189489688) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 1004403881369075724) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 7231790286609372577804) (lf 778327) (lf 778327)) (lf 3440993)) (node (node (lf 12282159239) (lf 13422690350) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 882810541331480612) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 8707610881700160389140) (lf 15906726059) (lf 15906726059)) (lf 837759151358033948)) (node (node (lf 778273) (lf 16643915840) (lf 778273) (lf 778273)) (node (lf 7315497035) (lf 972882535221231672) (lf 7315497035) (lf 7315497035)) (node (lf 16846119099) (lf 7231952429390097743908) (lf 16846119099) (lf 16846119099)) (lf 1008923975214694486)) (node (node (lf 127555698213028) (lf 1117015867252277334) (lf 127555698213028) (lf 127555698213028)) (node (lf 1761367) (lf 1062977062656868447) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 8707709980683172020280) (lf 3490077) (lf 3490077)) (lf 13422690320))))) (node (node (node (node (node (lf 548869) (lf 981896874993221648) (lf 548869) (lf 548869)) (node (lf 12550758539) (lf 1008926170815397978) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748119) (lf 828739301008310280) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227941) (lf 7969885253729721565240) (lf 3227941) (lf 3227941))) (node (node (lf 1155085) (lf 8265069170114444247064) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 882782499154460684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 8707529812508821061644) (lf 1827023) (lf 1827023)) (lf 3342691)) (node (node (lf 31337759285257) (lf 138552827101230) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459208065340948484) (lf 909832139095752740) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15772246187) (lf 8560054943508725055508) (lf 15772246187) (lf 15772246187)) (lf 89620667564060)) (node (node (lf 778255) (lf 981896882375311436) (lf 778255) (lf 778255)) (node (lf 7315497029) (lf 1062972119954849848) (lf 7315497029) (lf 7315497029)) (node (lf 17249050813) (lf 8707691955289546227748) (lf 17249050813) (lf 17249050813)) (lf 138552827732054))) (node (node (node (lf 1597587) (lf 1008926169741606928) (lf 1597587) (lf 1597587)) (node (lf 1941693) (lf 122604941836296) (lf 1941693) (lf 1941693)) (node (lf 1549291054346977304) (lf 1062930883167813640) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3391803) (lf 7969939299124273365052) (lf 3391803) (lf 3391803))) (node (node (lf 1140957193) (lf 138548934459420) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 1062954524816015372) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 7231925394598193938444) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 972865490711134356) (lf 138551888363574) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 118211393167559) (lf 860290894061338662) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 7305757411287486660628) (lf 16040943823) (lf 16040943823)) (lf 138550680248374)) (node (node (lf 8191210140627507527822) (lf 138553096470618) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 1004411581708681284) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056431) (lf 7748542328248197529636) (lf 2056431) (lf 2056431)) (lf 819738698689216528))) (node (node (node (lf 11074183301) (lf 109961363701784) (lf 11074183301) (lf 11074183301)) (node (lf 1089973376620322978) (lf 122608834625544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117015867454455960) (lf 846774590507466760) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293509) (lf 8560262138778398425162) (lf 3293509) (lf 3293509))) (node (node (lf 1220629) (lf 109961632677916) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1004410478975811604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040927463) (lf 7969876222341210996748) (lf 16040927463) (lf 16040927463)) (lf 102265520603152)) (node (node (lf 14698373275) (lf 1117004870256787514) (lf 14698373275) (lf 14698373275)) (node (lf 1044953874296258756) (lf 1062942977796333610) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712130743) (lf 7969939277134040809492) (lf 16712130743) (lf 16712130743)) (lf 123158389325888)) (node (node (lf 303139) (lf 1135024767532449868) (lf 303139) (lf 303139)) (node (lf 7583932433) (lf 945864786217418822) (lf 7583932433) (lf 7583932433)) (node (lf 3162371) (lf 7969885243834116915238) (lf 3162371) (lf 3162371)) (lf 136349911056400))) (node (node (node (lf 1188959098322862084) (lf 83570400428056) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4093943829) (lf 666609717040283660) (lf 4093943829) (lf 4093943829)) (node (lf 15101173917) (lf 945863679390810120) (lf 15101173917) (lf 15101173917)) (lf 3293521)) (node (node (lf 3691192343) (lf 138555109376028) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 1062930883168428052) (lf 1564859) (lf 1564859)) (node (lf 16712016101) (lf 7305649324896429572116) (lf 16712016101) (lf 16712016101)) (lf 89620398735384)) (node (node (lf 10805813397) (lf 112157702848576) (lf 10805813397) (lf 10805813397)) (node (lf 129207314784459) (lf 1044932977064927282) (lf 129207314784459) (lf 129207314784459)) (node (lf 1153058409375531192) (lf 7453250307880231714852) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 16913072291)) (node (node (lf 12282290311) (lf 1135026966689955918) (lf 12282290311) (lf 12282290311)) (node (lf 8929206034056095482002) (lf 1062972121162809418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3293453) (lf 8707691962986127622194) (lf 3293453) (lf 3293453)) (lf 13422297104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138552155930640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400997) (lf 138553498402912) (lf 1400997) (lf 1400997)) (node (lf 118211661586583) (lf 972854491231649800) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 8707809059874974351416) (lf 3211559) (lf 3211559))) (node (node (lf 9887797112474035109892) (lf 963853890657894424) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 1004411577950584844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 6789140486433576091660) (lf 15101272225) (lf 15101272225)) (lf 3260777)) (node (node (lf 84626873552489231146975240) (lf 138553498271790) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 125907840311429) (lf 945846088077295652) (lf 125907840311429) (lf 125907840311429)) (node (lf 200118633341034) (lf 7969795161945964691476) (lf 200118633341034) (lf 200118633341034)) (lf 10939662382)) (node (node (lf 1319055) (lf 138552156946508) (lf 1319055) (lf 1319055)) (node (lf 13758980293) (lf 909830485197799484) (lf 13758980293) (lf 13758980293)) (node (lf 1056887) (lf 7748479277853414228004) (lf 1056887) (lf 1056887)) (lf 136354072911962))) (node (node (node (lf 1409359877) (lf 138553498271760) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877562298508) (lf 105014366601224) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 136903762043081) (lf 828752495148040200) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522875) (lf 7969885260326791331908) (lf 3522875) (lf 3522875))) (node (node (lf 5570207763) (lf 8264979100320919928860) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 738671709124853780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 6936804511016068513804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359103)) (node (node (lf 1269787) (lf 136351656575030) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 1062940778773078054) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242088) (lf 8707709960891962720276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 963872585778118714)) (node (node (lf 6509830173) (lf 16644636784) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 945863680263340100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023647) (lf 8707809048879858073636) (lf 2023647) (lf 2023647)) (lf 927825091356721168))) (node (node (node (lf 1105927) (lf 900819991233216536) (lf 1105927) (lf 1105927)) (node (lf 4094107699) (lf 115461539381256) (lf 4094107699) (lf 4094107699)) (node (lf 14698569931) (lf 846777889042399240) (lf 14698569931) (lf 14698569931)) (lf 3227975)) (node (node (lf 1677893637) (lf 7896125283639350624284) (lf 1677893637) (lf 1677893637)) (node (lf 35738222026781) (lf 909808494965243924) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 8707773006888699510796) (lf 16040911047) (lf 16040911047)) (lf 13423370256)) (node (node (lf 85835946946058649289785356) (lf 1135030263882711098) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127557845983430) (lf 860290894866645042) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577781943) (lf 8707836061681529323540) (lf 16577781943) (lf 16577781943)) (lf 16912769088)) (node (node (lf 1351843) (lf 1117015866581188684) (lf 1351843) (lf 1351843)) (node (lf 1513271052682756112) (lf 1062958376529264710) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 3227907) (lf 6936804527508742930474) (lf 3227907) (lf 3227907)) (lf 13422149648))) (node (node (node (lf 2885787659) (lf 963880281621315608) (lf 2885787659) (lf 2885787659)) (node (lf 11363464596172407341076) (lf 1004393985764278284) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 123159933714588) (lf 1044950569250865160) (lf 123159933714588) (lf 123159933714588)) (lf 3424597)) (node (node (lf 5838921751) (lf 102262098051118) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 1004396186398179364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 8560027921910960783380) (lf 1925227) (lf 1925227)) (lf 1008913529116033048)) (node (node (lf 10537312397) (lf 1008919572671742016) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478226456770) (lf 1062972119552196658) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980599019) (lf 6789203550022498926628) (lf 16980599019) (lf 16980599019)) (lf 112161125695564)) (node (node (lf 15637733541) (lf 136353267187790) (lf 15637733541) (lf 15637733541)) (node (lf 680005) (lf 1062964973599031378) (lf 680005) (lf 680005)) (node (lf 3375385) (lf 8707709977384637136946) (lf 3375385) (lf 3375385)) (lf 7516717072)))) (node (node (node (node (lf 1335429) (lf 113257214492688) (lf 1335429) (lf 1335429)) (node (lf 12684976293) (lf 105013293342740) (lf 12684976293) (lf 12684976293)) (node (lf 9076798002144061571222) (lf 801722100888010760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326251) (lf 7748515319844572790844) (lf 3326251) (lf 3326251))) (node (node (lf 10537246853) (lf 1008889886931681304) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558553) (lf 945860934504169484) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 7453223273088327909388) (lf 1892581) (lf 1892581)) (lf 3195245)) (node (node (lf 101715094462613) (lf 109963377115190) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026930679425286276) (lf 1004421475165995044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484331) (lf 7231952420594004721684) (lf 16980484331) (lf 16980484331)) (lf 109963377926198)) (node (node (lf 1269903) (lf 138552291164238) (lf 1269903) (lf 1269903)) (node (lf 13758980237) (lf 972880879981101116) (lf 13758980237) (lf 13758980237)) (node (lf 974943) (lf 7453367401470543560740) (lf 974943) (lf 974943)) (lf 136354475827296))) (node (node (node (lf 2483134469) (lf 702645109048705048) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 105015306240008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709622395033) (lf 972867685371379720) (lf 123709622395033) (lf 123709622395033)) (node (lf 3440961) (lf 8560235113882099269700) (lf 3440961) (lf 3440961))) (node (node (lf 12013707411) (lf 109961632284700) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 1004396185324437524) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 7969822179145682452492) (lf 15906676933) (lf 15906676933)) (lf 89620667195420)) (node (node (lf 10537361555) (lf 1008908577555349562) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 882798991828877354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315699) (lf 7969876226739257507860) (lf 16846315699) (lf 16846315699)) (lf 136351925428282)) (node (node (lf 4362346513) (lf 8043708269816829296716) (lf 4362346513) (lf 4362346513)) (node (lf 6510207053) (lf 1044942878508122180) (lf 6510207053) (lf 6510207053)) (node (lf 9445859000902036996286) (lf 6936777503711955402790) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 83570400100368))) (node (node (node (lf 11208351879) (lf 1116992773347000344) (lf 11208351879) (lf 11208351879)) (node (lf 3422855189) (lf 118753631862792) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956382669815962) (lf 945857082320945160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 86321931657349) (lf 1135019266753003548) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980091067) (lf 1004418175557320724) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 8560262104693537964044) (lf 15503777959) (lf 15503777959)) (lf 119857706909712)) (node (node (lf 10478020865789331144716) (lf 112163608428608) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99740291233317385855918146) (lf 1004410480989077554) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 141303956185305) (lf 7231871364596804927524) (lf 141303956185305) (lf 141303956185305)) (lf 112163609403468)) (node (node (lf 1351717) (lf 138555109769292) (lf 1351717) (lf 1351717)) (node (lf 12470404365078690807826) (lf 945866978798223434) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3318163) (lf 7453331375972059414570) (lf 3318163) (lf 3318163)) (lf 109963377033232))) (node (node (node (lf 10403029131) (lf 138551888117784) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 801717705861644300) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 6567707499954620760076) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 14429659287) (lf 16911958062) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 1004403882979688484) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 6936723450620822208532) (lf 16040960235) (lf 16040960235)) (lf 136352529317912)) (node (node (lf 270363) (lf 123152819290176) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 1004410481391730744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315707) (lf 8560090981101837107236) (lf 16846315707) (lf 16846315707)) (lf 981897979403911246)) (node (node (lf 1515685) (lf 1117012568717344854) (lf 1515685) (lf 1515685)) (node (lf 729109) (lf 1044957723592818776) (lf 729109) (lf 729109)) (node (lf 3391773) (lf 7231970454783723536440) (lf 3391773) (lf 3391773)) (lf 113263120072720)))) (node (node (node (node (lf 1335431) (lf 1008923970718318608) (lf 1335431) (lf 1335431)) (node (lf 1548453) (lf 127556167467103) (lf 1548453) (lf 1548453)) (node (lf 6510288983) (lf 909808493555515400) (lf 6510288983) (lf 6510288983)) (node (lf 3375413) (lf 7453376421863937851452) (lf 3375413) (lf 3375413))) (node (node (lf 13892706443) (lf 138548666564632) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297241) (lf 1004421473555382284) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 8707601870102859120652) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 119307817394325) (lf 136351656181814) (lf 119307817394325) (lf 119307817394325)) (node (lf 12027736550504854511682) (lf 1062939679261450276) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484301) (lf 7969822183543728963604) (lf 16980484301) (lf 16980484301)) (lf 963870386754863158)) (node (node (lf 1564823) (lf 136353804779606) (lf 1564823) (lf 1564823)) (node (lf 130305886822541) (lf 1062954528037240892) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105583) (lf 8707745998485074772004) (lf 2105583) (lf 2105583)) (lf 16912769136))) (node (node (node (lf 4630814725) (lf 8043483061248158040088) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 107758515421192) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008925627905540248) (lf 846767993437601800) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 7748542346939895201862) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 136349911351324) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 860290892853379092) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 8560136003903971360780) (lf 1892455) (lf 1892455)) (lf 107212584452112)) (node (node (lf 12550627475) (lf 1008916280176803898) (lf 12550627475) (lf 12550627475)) (node (lf 119310502125765) (lf 1044940128319766570) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986667575) (lf 8707754996888236507156) (lf 7986667575) (lf 7986667575)) (lf 112163272884288)) (node (node (lf 15100813469) (lf 8043744298613848326220) (lf 15100813469) (lf 15100813469)) (node (lf 6510206993) (lf 1062972120760156228) (lf 6510206993) (lf 6510206993)) (node (lf 17249050873) (lf 7969822193439333613606) (lf 17249050873) (lf 17249050873)) (lf 85766202163216))) (node (node (node (lf 13356032135) (lf 109961363849240) (lf 13356032135) (lf 13356032135)) (node (lf 499769) (lf 129755190755336) (lf 499769) (lf 499769)) (node (lf 16980336845) (lf 882808885621522440) (lf 16980336845) (lf 16980336845)) (lf 3178833)) (node (node (lf 83572884127876) (lf 8043744272225569259548) (lf 83572884127876) (lf 83572884127876)) (node (lf 532543) (lf 1044940126843371540) (lf 532543) (lf 532543)) (node (lf 24160051302) (lf 6567779561946705330196) (lf 24160051302) (lf 24160051302)) (lf 16644595728)) (node (node (lf 10537361557) (lf 16913072192) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233317385788735498) (lf 1004418177570586674) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153058410315186360) (lf 8707610890496253411364) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 123158725419104)) (node (node (lf 1368103) (lf 1117010369157185614) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 1044946171204460618) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3227913) (lf 8560235099588448108586) (lf 3227913) (lf 3227913)) (lf 109963645501456))) (node (node (node (lf 11476885643) (lf 918817894384107544) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 860290892316508172) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 7453151215494289850380) (lf 778319) (lf 778319)) (lf 3490145)) (node (node (lf 14429642887) (lf 16913072174) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 882795693293994020) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 6567806583544469602324) (lf 16040943819) (lf 16040943819)) (lf 89620667170844)) (node (node (lf 221207) (lf 16912351296) (lf 221207) (lf 221207)) (node (lf 5167996941) (lf 1004421476508172344) (lf 5167996941) (lf 5167996941)) (node (lf 9298289549712696230074) (lf 7305739405685070168100) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008923977362178134)) (node (node (lf 1400875) (lf 1135030265761759318) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 1062977070374420584) (lf 48934106587207) (lf 48934106587207)) (node (lf 3359007) (lf 7453367412465659838520) (lf 3359007) (lf 3359007)) (lf 16644636688))))))
set_option maxRecDepth 524288 in
private def p25937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb22161c2e705850b0617382c083d707440f54e7583a639d2122c1d5048909260ea824887c30c0c1f0433b85fe0cea20dc485083510662428418882f121420b428785d20a1a145c2e9051509360ea824c848f0754123424b83aa092a106c1d304190cf617f833c86730bfc19c433585fe0cd219bc2ff066d0dce180837286eb0c041ba43e586060f92209c48508251056242841488af120c22b4f3585fe3cd278dc3031e353a8e2428ea28c9707543254eb385d23aca79ec17101b93cee088867d0be31a9c2f846238d4e188a79cc13b02e9135626a84cd0abd3a3e25b8e8e9e6f070421b812a9e6b017c26b833c9dd311e42de848a9cd30f0c7744e35828639a269bcd3707d60fdc1fa8d349a8f0b3c7934d379a8e0fcc1f78d369a8f351c1fc8e3487c70c0c1f14dc59e6a33ec1fc8dc49e6b0fcc1f78cf89c6f0fe41f98e369e4f06ec793444d826a15ac1e9844c9e6715cc1614f31890a120421e4f2f85d203d414343e38a720f8a796c139012605d2795c4850a9a0cb420c43e381860f8a794c88101121ee2793c4790b7a122c75f82f09e4b0c0428384ae9d4f011475342c585ce0b12791c18b032a049230bc6310c2d0c661c783189e43012c18c4f1f81720f9278ec4850902110278dc483090a0f7a268c4d509a216da78cc1bd02493c5e18180b907c53c562b982c4928f25a446a82cf128d3c4e27981cb0bb93c4618183e29e1f130402984df1e1b01a4785c6910bc319e42f04f09813a08da163c2e7058d3c1e1738573058d08160e5806f04093c1621189aa9e07062c0ca81268c8f19e43234f01831606540954eff8942128c2bf4efd81a6054a77dc52505ca027411a415b8132024c0ad805700513be617a8387060d3bde1c480a710113bd60378ed49de7185430143e78ada16fc2db412d85fe121c242833c825304a40c6812c85c7030c1f3427b85c609ea778c033060e0194777c5c90c853ad616f8eb49ddb00cc1834241805239ec120828a9dd701e41b84ee987920ef44014ee78c66186635886188bef1ab42fb4ee581ee04aa2b6c56f0ada12ba771c4ff0a553b3e03c83729d9701e41ba4ebf8c7619fe340867e9d6b06ec1794eb18ad604d4156469980920c52325c539018609222eec4951d9e144a2ebc4c500aa0c922e8c1d900ce173630285c98d561772207c5c9081e38442598e030962384c1c3840f1c2218242eb86470966380c25a82f51b0600fc18345c9881e38442598e03096a3aec6c1440f89b617340fe8c591d7e3ac4704840f096e384c2e68d8303b2181c2e88699093b13c424e4567820a01a224ec52d0a1d103e62c85cd1b063afc0ec849d18b2380c26d85cd097a3afc7588e0905f218242eb8647060e0de41c183f907de172465b8d1f1c1a01040b78ecb081e036c09581c10a3611d224ec4db093a125c2b385c99c0e130434585c90c951a2e34484de8c97316470380531d7e3ac470482f90c960e94748456780be0d4419d45638ace16742b145cd98b23afc7588e0905f212ec70184b91c260e0418386430b9a1a2c75a84de9d7f00cc0188ebf1c053ac67588e03097612dc6c18e131dc3076476fc52d1dbb18142e6868b09c119c676086068a1b184c28645ef8ce21ac42f74edb808205bc04d4eb187f20fbc68f8e0d01723ac276cc1d91daf181c2e885e51dab00b41c580a701153b4e1148cb69d63127424d83ef1d613b4624a8ecf8d2a1aa43414ecd89e21442765c0b907de3832764c4f30a213b1e1838ec58a263b0e3228ec18d4a1a6275fc4bb1b053af629684dc9d7700fc0ec4eb98c8e175c75bc60903b13ad626181ed1b7d3ace2a881010515195e32b85c90c060762758ce0d089e0f92757c6570d521902756c6450ba21a64755c52d0a213aa6255849b1d4f0e7418c4ea58a6e15f41254ea38aa2040420b40e3808a0c5206ec0e3002a0372248c4810921001e1be80069d37154c745c5570b6d395e180850701060dca18bc2fd068a0c5a309c49309b9183605a80b3034d0c4e74d860c82cb0bf4189415b82b6059404981a70166074404d802902b6059472b4007800e000c74543b3890e0eca2ecc5d90c25194e30886790ca53a8635486569d3f0bf418c4e9d8b92192a74dc6a90d113a6627984f11acd185635486149d2f00840704e958c9a1962336c0f7034d174e2e9866c9d27001c0008e9189820c8a747c39b06313a362e6868a8c9b17343264e8b89e20d6a744c2fd062d3a1e28986570d521a52307c6ab0c1d3a1605b80e08cbb175c32e4e838d521832740c4c309bd39fe05c80e08bd71a842f54e7d81f603fc0144e7b81fa03e40144e7981e603c40144e7789060d841d942f185be0bc273ac07b0419247e05b824890af215c48f829510d1215e149829910ad2246212841f112139ce44089cf08462712738c1bd1cdf03d40954e6d871a3852732c5a30b42057c0b381a683b3071c0ec4e6383a2128c11f81ea9cc3398c7328e609cd7329412c8c909cd3168c2cd8207058d398e12f8e629ccf168c2cd813b0589399612882631ae139867308e6384aa09a46b74e619af609646f04e5f9bf614b46fe4e5d93120f243fa4e5b93520f143fe4e5980ae395e02d81a69cab0a6c07a81289c9f01147274e5380820382728ce511ca600b40188c749ca7394460880371801394601780350076300a727c3930631) (q (ReplayFast.packedGroup 6 0xc440088013002a012402281eb076a12842518373049a40145668929085e07c442b81a30b6a0ed45bc8945814e0e944014929814e201243ccb5d0b622acc801819f0832251443c89291d3e01240688ad892532acc4a282e705d224a474f8011002a07ac251824c928b067c0c882e1024d24a61748b5d0b622acc801819f083224a4173894510f2042474f804904762ae25aecb5d1565402641187b9084620b22e6c5cd03b1401e32685ca96bb400c17385b503460ba41da8f211d3e00440098015009201140f584a109460dcc126900506fe2b365668b0704ae2d72802ca6514ea095c5354faf9f5e26441dd87faa0070ba4800c4d700be07aa7ffc4fb1d953ff600d809a9ff7180c30486071d42179c760835b01160f042884ff99ee6054a7fbc4b305c10c7e260831e9feb113c7654ff3814e019a7f8c0711da93fbe1a283109fdb0d147f5c4b306213fa617382e91fcf030c29c824c9fcb13ec2904b2789660d140714b25808a3a7a18bc049062d2bae1cf831495672c945598aeb04d62c9a592c2e905ce3e545928aeb04aa2c9a7f1c06f011d2cb6279820495d72cb410f8aea965b2cb412c8b249fc30ecc19e4fdf82de394a7eec4b707360c427edc4c100a60c927e7c19f03223f3c1a2812a9f9f12cc0cf81911f9d3f662018f169faf100c1a18fd589960cea7e9c19f032204aa7e8c0b901bd2cb617382e90c963e5459683f315653f3e744804902493f367e68fcf13220f043fd4fcf87920ef43fb4fcd8ffa264c1df89a89ec714dc7b14fcb811206ac0aa4fc981ee049a7e3c07d00ea0e827e2c5c30ac13f0e16b8f069e0b21c4782899a9f83040420d4137933e108c43a40c1826e05d205ec0c1017a069a7dfc0e701d224a27dec2e70276069a7ddc13b058d3dbe7318f6e9f733ee45068831077e27ba7dccfb907920f044f54fb9905a0ef440c413982723bb604f8eec9f1f03bc7c74fb7879226aa7dacf951cc13ece02480de9f63130c7c283069edb0b647b646a383761a8a7d7c3b7078a1fda7d5cfab105a20c41e1880c9f5b04ec78a461b88d2186c2358fab9f560f141e489d29f5728341e389ce8c3711a430d882c9f530a4c3ed461b90620f0c235880c85633bec30d82b09f4f04840fe4fa5836e3bec2dd86190c660bca7d1c1331df93e8602881e49f3f032c0d481529d4b1694752828a9f3b03e41434f9b850e152c1254f9984763ac27cbc23b05593e5605b82449f27040420c4f9181ee10627c7c53f04f53e36077853f0d09189e2fe862c8c37189c30d4f8b82420372355c05109861aaa7c4c08b1f0f17a43244f8589be3e0e74686429f0301147474f7f8af608241634f6585ce3d927becd2b07f238627bdc5f10c6e0bca7bcc1a307653dde21483de82a303340a84f7585e205547b9c5fd0c753dc609b813900513dbe14182489edb04ec7834f6b8bd21a727b4c20d045d3d9e2a485b69ecb15dc1628f638a6616da7b0c4df1ebf3a343024f5d8cba17fa7adc039011d3d66282820c9eaf15ec163466d890a19b27aac0d701aa00a27a9c42d1dc93d4674686969e9f01140b24f4d833a04927a5ce7b05193d262be84569e8f03d41454f458082026a33ac6750be93d0e0c7819d024d3d0607a828c9e7f12dc1884f0989ae0cea778c6710a253bb61b280849d8f0c9c1d84e91835a1ad62dd82f08d4716f4178463d8c7a1a8a359c1c1086e12422f9c5f30c751ac608c81a68d5f067409546178c8e17fa300c6170c011ab61d0836108e11aae00785fe8d0b062434246a986821062353c32708311a96061853904951a86008801d01c1056e020815a84830ba4120469f85ea3b1a343c2f51de11a0601885d0889b11ec226431986020c6233cc2e51e1119de17a8eec8c7f0bdc74842f385be0bca11ac2e504690d7e17c835e863f0bdc18f432585ee0c920f2c1c903c908de172823686b70be41ad42ef85be0bba176c2df05d90bae16f82ea860f0bd4183432185ee0c82191c2f706450f5e17d83d6889711ec225463d8c7e18f2317c63f0c5d062634081888bfb1a042fe46318d0219da2f6c6810bd917ce34085f28c1718c430545e98c6217a22f1c6310bc5003e33c800e8ccf19e433345e78cf2179a30ec6a10c3919be353866e8c4f1ab431346838d621a0a2eac6b10ba919d635886748c4b1ac431246218d621882339c69f0ce5198e35286628cb71a9432d45e58d4a1792330c6ab0cc1125635484948b8f1aa42e3466b8d5219aa2ccc6b50b311a1635985988d071abc2cc44958d061252300c687092917fe3428494831318040c445d58bfe0622007c5d5001d173e2e7800e8b97172c00745c78b8e003a170c0491d3d0ac617082b0855b0b8415642af85c20aba200c47d08010d6617c835886bb0be41ae435785f20d5a245c47909153a3e17e8e8e9dd306ec7744f3385ce3cca753c2fd1d4d3c8617e8f209e4b074c7924f1585ce3c5278fc3031e3d3ad62de8eb49dd70c0477542e38a720b8a765c3011d953a960ea8ea49d630b847584ecf86023b3a2ebc2f70bad3aa60228ea88d330bf434c40e385fa038a18bc4b3062d393e1808e4e862b0bf418a431185fa0c421bbc30106ed0dc6180837086df0c041b7491f83aa247a1d8c48707610ebe24383ae876b121c1da428985d20a22146c2e905190a3e174828e87bf0c0c1ef42c985ce) (ReplayFast.packedGroup 6 0xd741d183d307aa0ce467384c100a60c943a990069db301c476c4ee1990e3b8463a4d078a5a138260ac2b30495304e03884f11a0d18060e3849b04b209a41318c1718363064124824b04fa0a941598c13182a130c279860116593f0626080530645086e260821a9f43130c7d04ef38982137a683c38506b5081612c82691a2234b412582a50566341c27981d91de60812006c00d1da93dd61c683069daf15447e04e8780e213c41c28e8706b5302e01b803118153a4e10381430581183e3078604950b113c78f425384a63a4c1128a849d27094c1128e929d2b0e045534abf835a3dd2129c25317120fe455f4e9387f229925e7c381157313c42894253976e295455c8a5504a62d4a5e5c10900d12ae612983f915712ede57e901114aa2bf45358bb715ea01041f783f5161a2c4c05c812120292f061cb8ff4976f29ac5788225049e2be25d1c0b91fbd2b4e0fb8a7a94ab252c34583f914a92ace251849b09d929567f483ef15a5252e3458ac31fd20fcc5d6468b85ce0ba47ca46578cae013a338c05100d1195e0ef81fc8c7f0054010809a87330e647ff439f8ce2144210dc0532031013e10d863f0cae2acc0ec86051d1a2d2c4a5804f14aa0e4c1cf868b14bd2ace4a5804f14aa0e4c1cf8657043618fc1bc8ab320062f3c5e0852d09e22d662888a8b96661a7252aca550cae086c31f81d90c0a3a345458b4b89823af2545c21b0cae2acc0ec86090bce178452a900314862a2c76a80a70012019a52aced70cae086c5599003154e2f3c52f80530ba3029c2e84a3d80ce3c2c26e468b8c7e2acc8018bcf0d162f8c2608053074a3a74191494b8cae252c51e863f1566400c5d184c10436014c5ac494b8cae086c0ec804f06f2402a32bc21b007e00dc0188a23147a013c1cf821b006200dc01f863f009e2acc8018a3d1446290c52f8393000e292231fca551566086c0eb863f16962fea31fca5514b218fc5db8e950c92182c749463f94aa18fc4a58ab320062f2c52c821b0062013c1bc839317ba0e9480b8b3f00e6195c1ad50178426252a32bc6570435252e52a894b17f63b5e10d81d716962aca74ac21b0062013c1bc8306929729545508a5912962f740388ed71d27086c527c03103b1252e52a821b154229640188a4f167e07640378ed691bb179c76a463f89e613c459f8a4f17b9086e81590250435001e1d280071d2a3a4a10dd0310c7e000452a804f1566400c17385b503462c64581901715fa408c1c98aed076a2c1c10d852d074a026457c894b12e20b3c46e50318c7e013c812902b202e40c2815c63f204a29ac0168a2e96772cec019802d15092cee51e8039144518fe0278ab3167618fc81581ed20632bf41cf8b1ca0572acc0f6863f1676295402783791566400c58c8b0315fa0e4c815463f956607b431f4a7194e2293c548502d8982137231fc63f163a013c1bc8a5516322acc8018b03205a2bb4817c4f3204d40b652a8b191566400c581804f06f2293c815cb07205313c4813c4c10a5a13747a885108c7f18fc812821515d940960f68ab28c7f2acc0f68b3b14aa013c1bc8ab320062c645818afd14d60e440378b07074a13d41ad86590c9a18fc0298a2ea0470de41c9839f160e2c7427883a500e618fc810ce9506b52cee52a8ab3167607b458c4b3b809e0de45599003060e190c74686490bc6190474e81ed160628bc02984c11675407e01d8acd1451013e55981f3009d405e01f9016a03b129c1064b65815a02bc5788fe91619013e55981ed009e2d94559501b8942148280cc3a50645405e0198a2ea02b05bc06d4f0f80663c3a809c44f07bd2d965a58b64a0230fe4556500f80a601a25a5d00f16962bc412d8255155a2be42c482e702e20b725e3c011003a037a5b2d00f20222f1c58c825916c92f1e807900316962c0c58e8bc715e12d2e807825904c607c45a5501195fa09645a94bc7945e00cc26081cd05ea2f1c5838a4f15da13cc24a86411df1403e17382e9048e0914251801d03d54036037808aa01718243238306a00b3ae41834bc78066130417b81cd070213c430b830696b3076430186090c0a3a742f08e8d167718fc03383c109b92cce30581d88d1713043454a4f85ce21e628380830419013e559900305ce0ba443c84970932126c25d84b3096e07ac027801b003a093452782e705d209341068b3b16b22bc45b28b3316d60bdc26081c7006213cc0ec84950c052cee8028b3b04b22c6259dc2f7039a0b9c10684c120163a7424a8bc70c7e2d141d184f106e62cea805c68909ba09642968b1c978f130417b8bc6a00b09645814bc79d3a125431f84f509e60e8c1b98be2949f28bc51bc259146d24a6279849490f32acc43c89290b62400c0cf841d08320ba474f8011002a01240f58a2909463c441f68a4e94ab07cc559492990f22acc1748a55125213341a281eb16f3004418a49299566067c0c8892910f22acc0f885a30b6228e42af82e910ad2d7627a835a959b00c40178aac928b005474f48799566400c2da81a305d20ed443c8e9f0022004c0f584a106e521e65599003034616d41da887907fa2d742d582e703320ba47908e9f00220054024804503d6128c1268f11200a115c5668945178e029c1e9880690f32acc43c819f032224a674f804903e2049243cc87916ba2acc80182e70b6a068c1748f211d3e))) (q (q (ReplayFast.packedGroup 6 0x11c0fb81ed170e0a3459881c91f42171c13980ab16de03847ca8171041e0b1a308cb5700e20be40e385c703b202ac30485e10ace01244da8bbe801f180c5b48b57008e07dc0f68b87166207245bc80ab016e003c5b7861116552de62ed856796ae159c06f4b6983b22c825abc485090e014c0288b4397a63cd45984b2b84e63e82565c4c309b92ad62408483205528b63bc8ab50446411c81a8a2c956b40d401b8ab51d722a9255acab5208e09645ab4ab5a08e03248208223042a28b40e38037063a180c3048647154a2eac1aa8b3905f213d424a4aa5936a0fbc5ec4a2d96020fbc58849b587060c1a401c1bb0b7a0bcc75f8ee88ef3032456889b50ef22b1c01c8383060e190474e83a51f8228b23bcc2f90192218c243837f074a200c1cd8ae909e214b460987791eb9200e5168487014e200a4dacad101920684240819315962a945638a2d156a2ba425b839b16560cfc56e8127014e0dfc3d689b508462022595c485090e2de419b4ab5890e121479a8ab503922b8e17c886309e212543448ebc954b2b445168383090e12145658f35156a2976028802d060e19242f18ff290c7121424384c309822ad479a8aca8cbb121424384c309822cac79a8bc486ab121424384c309822ca479a8ba6863b00dc0ec42e3816e092a096c055098a0c8a067c0451d1e0c72064c35517760bf4096810509021214241865d15c6033c1f983f701922fb45fb82e31e360f8421f903f16d2126c7548015067e2ffc0e68319154a2f3452e8be105ee014c03883a5107b173c408c65b1825197609681050902121481a8bed07d62fdc823843f063a0cfc5528bcd14ba029c32e83a5107e2f8232ec4850906121c40883d3102517fe02380de87e33cec245412d968604b45dd83f117c20e0427889dd07f22b8c81a8bed07a6297401986770c82192475085e306ba0024034435587f20fbc41e8ae2863b16a42d0848109060e74236886308dd04b60968bed13ba0f4c0968bed07e22f841aa85a1090216bc241848707e60fac5718bf70242157c798833f179a0e944f089e30792204a096c3f117c2121424183e11e360074251849b025a2f3418e83a516860fc45f08c131d4e2a9218ec483090a0f8400e8f1b094604b45e6849b002a3a7c81a8ae305fa0b8c5b480ad039a2d0c1f88be109e20be44ee865d0cb617fc18e839d154a01c401a85ce96872ffc821903517da2d0c823c39b208b12dc170504395c640fe242848307f20fcc5dd8bed1d1e00541f043f1890a120c1f88bed090e40fc1bb802107c140fe1f88bed094e3c6a1f8c48709060fc45529023872e3baa34ec2c905b90fc61f88ae311261204241869d02e211bc1c78b4387de2eea34ecbff20462e745a1806f09e61204241846d08e20de41c7814b177600e404785e90d3a144a811c5a90b42162a5cec483090e2256041850706ed224e1ca902287e30fc45dd883f871e0dc241ed03517d90d5641e835513ba1214241883f10f60f4c5f683e3206a2da412d8ae2907f1204241846d08de2ffc2d485a1107e2eec1b88be1070a2a94431c1730b150dc6241848706e20dbc00984991d3d20fe81f838117c120f64ee8481090e20fc571904308d60fe45dd839d071e2a945f08893107a221c0a6841f1e4e218a449c481074a2f34449889707821ed2449c9dd083e0ef45fb833f10e520fe4ee8483206a2fb444983d311290d561aa883f2086224e23580dc907f12042418487107e224c44283b710f520fe1aa89dd206a0f4c5f643558906121c571904720462f8441f889511160d54441483f95c6411c8118be10b1220fc7c09044907f2e7457181930336120c2438aa502ea053441d883f06aa20f2823c39b208b0fe45dd50438902121c445889b077e1eea820c485090640c281dc0b701bd2776242848713ba40ea81fc483090e3bac8118aa5071a2ffa4dac481090a121c4da881f100a0edc40849b5890a121c81f83bf078a26d281fc481090a121c4ed83bb138140f62f285dea0771204242848713b627ec1e0881e93bb27741de83c910212776242848713ba0efc41042ed8b760bb281cc5cd00d940de81b83f914d140de81a83ef153540d62428483206702e41f0503186060b8a815c589204b05c423850238906121c80cc4fb06dd405e2be8147058d3c2602f8f08a02b0a6c1464f839f06137260bcc1704b2096c6084c17982e09b46164ffb80e213c47fd501189960ce275bc5e71d6d2a2e54587529da33b443a950038bd23f8a770c4fb06e53aae283837499cf3d7c0ec400d808a012c024802b002a004c00884b7061e0c3425983f300191d4e1c58eaa8c030e2c192c52d1315081603883850115003624d800d1aa233bc1028c84801b0bec0068c2718221804600411b8246046c0d3400d8932125c77083250ea612648018ce906ea0dcc22483a3092e404434a869b1d3a19ac2f38fc119ce0cec1fe800d07ad40461c5852d0a2904f6236813d08e9402e2368475200f04f422b500383b218242f385d11feb002476a475399e235140ec837506e6180c304844907463a7433585e11f8234fc19d83fd07ae029c0058066864b0c94678875309263fd27ffc2591a253fd66788ed99ec207623a9c1d90c063a840e3807105f612542608d3f06720e8c1eac37f06b50c9676c83251d421a5424e4325870a13c403882fb1826) (ReplayFast.packedGroup 6 0xd2a829c4cf067924e61c18d3a917b33c412d8d78916322c449c82d11179414602986809b8f014c0288dc6906f06ec0d781b5106d37c612c8df09e0b14041064de19a2a096c6f04137826e3c12120c0fd04813cee7b78f3a916b0b3416988b4a09f21940d488baa09b077425e504b896238924a6c13302622532824c2d3059a22ca458c2d3059a22c2821c2d3114d13462da85a70b66167c268504180ee01d40d3503f8022004c0515039817e0ad4122503780b20ce2815c23b1f1d408e1a5835108620cf2268c4d103d5407e0698840a02b10944d5500585a63e8a7fdd01708dd3fce25184a70a552f860d482ef0c6e18ec2f885fd17c13ec60c684169f27169c2d6823f051e0654164467d83a20754144467b8352122c33e867b0be217dc5f0cbe10221389626384ec946714a45194b359c4a2cd470e4f879c26380c1c68cb69ebb3d7476b4f838082036a7b7c30305fe104a7aec1d5060614e42574f5384b635d279dce7d08313cc600881ea9e43028c0d347bf835e1efa762c4191d8a104a78ec457032a106a78dc62304f53c4e06681149e1f008400e80a29da304041474d778b3e16b47684a6f9aee29ba777c0531fb63ba63bc80669aef096c1368d769da310d42ae4ec581f60f9275fc195051d3ae603385cb8b92172a75bc5f314c529be5378cee9d5b3cd41a5409180a602448164e4d8c1a040a688c2bb034d335e0189038995b0c9c2954c0b817e069a5ffc147027e0f925fbc10105192fb6215856497cf00fc8024179831a10620bbc18d092105667268cd7071a38ea0abc0371d6e4032087c0cb021d04560ab817702b1044e08a817902252f860bf815297b309646564423941a22742118a0097a7256c491829710e52f361ce8164978b096c66e4b399672367c1c48c9e9777051c164482b9dde01b2189c31309b9205e21a843705450ede40b882b076e202a4b8c971077e25da5d5c05d08160cea5cec42510e92e1e2ed806696f300bc6194b69822205fc0a740919e16019a046c091000602325abc03300ce2d26777867696870e5c7674b3d997a0e0465d4b39870e0e2c6494b3587063302598cf83060d056e0e8815a8b9b00c42e644ab86fa3fea120c4ab04812aae02d8f6e952b131c55540fd81fa2a52595c0f520292c8e01f8c0a9643075c80f4b0b83823d4a577c03f060d2bae227837495d305c40704ae38c1a0382568c365013e0ec2563c5511f252ade26384c90b6d2aae27b84b1095d2a9623083e4953f01640d34a9583ce0a32547c3c50792262a545c4250f5529be12c826d1a2117362e6806294d33d8c1254a6383660442529c1ad036e06cc3d24a4d8f06108c3ca4a4781a6034441b489191222264448842113f9141e283808308d6118c1ba4a338a4e12ba516c5a70765289e040845506e927762df855c928b06bc0aa492987c2224e24d894490c712ec790483f84da096c57943718976012c1b84829806201442e680688ef3178c32a4399896e011457540c9800e29a43bc8ae901920bec55883991f022b1a1ccc48307322b4417c81c710c600fc1bd83070c82125427a821d156d1de60038a690906121c3bc902315a11de617d8ab1038e2b8c06447539d1a3af234dc0451d111976756830685f708840038a6903ee0bec54790351536011c1f783eb15122a7c25d8371867e3a2217dc31b019207b453784c303921974555903515360bec2d085af0abe27741ff8a9f1e3a04141b884df107e1a2454a84f10929197681b90471511159e0e5892886e32a245138f0f151d0d5614c81110be60bba003c0071126001c1b88355173a2adc41f8779158d13be1c6856686ab0dc432e800706aa03245ce8aef09e61d4c34d85e71dea28ca1aac0c9000e0dc441f9035173a13bc59c83551762072c27982fb1da113be5ce84ef0ef30e3401c8567860e13cc1c68ec489df0e3401c81ed1f622c8a1b8c0c9000e2ba481a8bf3173a2d245238483090e159c1b784ef06e22efc01c87790c820e241834779839620a22b3c56706f203240038779060e0e3c5df47798c863a3452384de8cbb19743bc8a2c948f121424384c309822d0a516c03714c62d5c2e849b580420362414c2fb0929208602886808ef31de42798037151603223bcc007173a2adc3bc8b9d206a2cf4410838f07de2ce2410c481090611ba3bcc171173a09a459a465d9126001a2d4c0b701b10d761d2812c801f3e1c04740078ef228b400785a90cba0e142788007019240d4289869b0bce0814053835c8cbb001c0078b0b03b203243028e8d0cba3af22d4c821149a1de4516800f09e240d42d4882114820e340038ec5154920863bc8a2d0b52003c064882105f20e1441480c906aa083c7898b3890531de4516800f070a13c4003869e904319745d58611871a3e1433b45a9808e001c00790350192121424184bb1d3e0de41ae85a917b214b4053882907a620822d4c071093a3dac76a435d890212145268a5300e213c4296849d0d2a1a6c75085e718260d7410283bf07a627ea003c02d149a00dc0168039001e28cc520802b0192168424085af090e12ec0fb8e89000e291c19f85651f71003e0078567805a298a007ca6316ae2f9c03882f9001e190432485e30c16076459080470ace02ac05b85c7039a2dba007ca6317ce03245ab807105f216a40d0819b0b5e003c74186111642)) (q (ReplayFast.packedGroup 6 0x9a45c540af86b202bc25cc227171612e41348afe815f0d6423f8479177a2cdc057865f0d2a0f2c2968bb9096a2bfc3358397157119ae05786950c0619ac55ccab91751286e87d809b07e6286a335c49900f22f045d790fb013600ac0ec40af89323a843358357175201e45e08397015e2eba59bc359177a11fc23c8a87166e2ee429685158796198434b8514966f12d457f8b3704da2b1259bc4b515fe126c5a0803708fe11e41e686690bd240341348b3704b22e2c5aa80b718292a161fb83eb158a2a145d74b41814e28fa546c4f31de1286e0208ac48c7311fc23c838721c10d665a0849b08fe11e431c8359071200e41fa83ef060e19043218e9d1d42198418f8b47079614b454684b9161e2c145848a1b16292a365f88bd117ca2fe450dc44f08060f7a1acc3ef168218e450d849b093211fc23d8a8d09722c3c5e08b0906f60fd458a8b7d160a0c7c001c64f1d3a196c320835900060c1a5becfd907f22aba546cb4109b6413250dc49b08fe11e453684b915520e1c29683cb0cbe3a7418f83f907ea0fbc54646399682136c24d849903ae12f41f790e50c720dec134826d21fa08b61168b8f17822e42358c04108ee026c31f807900ea01dc06d8a1b0d6118e65be851d007e0c1c324860b02fa061c2c8851b149e02a413485eb0c720bc44b550e5807e0fbc1c483070c823a74750831f04d22d1c8728227171d43961ca822708fe11ec23e8b91171a113c4c389b7064e26fa5a3c47f08f643925a0c49b168212c425a91030c823a845a38a6114620e1c1ab83ef149629442278f1f04da28aa5a3c6430cc21904750849908fe11e41f78b47070e0d5c1e680a717ce29b45878bc1161143f654c8a67150a2a4a546ca9914ce2a347ec8a9c968f126423f847b21fa44045be80a7155243fc1ac807304262d1a881d103006619dc1f78ef92201440e5308a31007e3be25a0ca5b07de2fac24d821d1e3e0fe4570421d88fe11ec2278bdf06f619dc3208ea106ae0d645fe807100e62a8c10e8b40a1fb43f45fe84b9163544061c4837b093243fc2588aa317be2f045f550ff95522f945e08bf0a1fb12c425a8b1ea1f705bc87cc3f3158943de13680dd158902be23d847d07ae02bc76d8ac4a1eb059c82b50f3803a3c42878c379062143be05390dea1db004c74f50eb89f62baa874c07500f20eca1abc47f08f613c41ab50e78bc619a218fc47f08fa0c7a872c07106b1438e246842b2179438629683ca96fb11fc23c8aef16fa0f3286fc02d00cd3e162618f849d57020c75550dd80be437286cc5450abd396672c81ea9a1b436413682591a19437626b8338a1b7153420c50d999ca096c6b950d79ec6091a298c5350a6216da5bfc1a903561eb25bec6630c8917be5bf8b7d034d100625884ec8223033421081110bde100286ac5f70c6a0baa869c5430a8212ba868c58b20d7145c8354e0d9c1a0fbc701429f853e3d02867c545219b0c9c35390cb833a0ed2864c429218f0c9c1a745f38be641e26b0cc7504b632325e2cbc51ac14316011837480db151420c406b87ba115a000c06d000201aa861c045218312cc74450bf89a616da85ecab709d942ee25b8e88a17312ec74450b7853639c285ac1b705e1250e4af82cd128542ce07a8124a16307ec09250afa1560eba856c4cb09d942ae19d8059076542a60248164a14f07c414750a588d211ac41383c3100d428e0e084392143170c2484cc985fe3322470c8e112f542262dc897e955702ec5554fad82de42225fbc55117ed0b6616c8faca13f26ac20f899e9c670e2c1be8cb29993133c2574cc399920e1c1c5837d198532e665c8387071632c265cce05071232e2526ca4d0de9333e27f836e999333241bf83891c653326664837b199d131e263852aa13b0e24648509b87e6331284cc37b192d425e84b8c90911f0fbc1fc8cea90b70b3c42d452f8a5e41e231ec41f111d14be31e852e96bb01cc5ae4d659aca0fbc6b450979b120e0c6c6509580a2014c6ac50939a2e0fbc68e509189863af2847c3f907e63802846d08d183a0fbc610508d87f20fcc633508b870e2d5a844c04120ad421e6cc83f319c94216223843d01ee106a841c99b084221c255fc2cf157d420667681071b053b8e1d38ee2a0cf39e4095482b8cee00cc4154e4b9c9638f41f58e389c970fd41f78e4a8a7314e4833507f80763072420c689169520de4208836a0fb256c4ab83c312b1413e2188ee4957f04c455f4e0b99720dfc7054837906e413a83dc0bd07c1405643a8421133d2e765ce901510e141e62dd82f28a5f16ec29750778b7614bc31e86b4a0eb0bfc17e834c92ab0bfc17e8348908320dc0d981ad108123864a782cf11c1239e47382cf12a932b62678cac8c4f0b4475886271f453c160ca819d010a39e22d9c5b50b6614041068f0500f6069a0f2c6a51dad015602a81e4a0e70b444605071877627a2837c4f70a4141b609d82d5058941ae28d84aea0d31fbc1e187e89ebb149c1938f5ca0cf030c1f250658fe20a643dc4fa99f521fc20bcc1790921418e1e483c512cd418616987c886670ccc0304b698352032c5b4505f837e124282ec0170046026a195c32b00c13ff60088ffca0b713cc34f50598792200278ec5a70b5a3c7249dc2d1127524ce1688932981716d42d980bb18153c1603f8f04a0af02e406d50558806) (ReplayFast.packedGroup 6 0x123421584ed143e2ee42db8405084f0fbc5f5435f88f611e44e4846d08de0d661e390a4863f11ec23c8a07063e12840218429085613b218fc4ff0a06000c021847f08f611dc50f831f085212342db89e3080a0d8c5f5831106af0fbc5dc431f88f611e4503430f870e2ee2001c47b08ee11e4001852d061e0d641ab835f14320c7c1bc837d07162ea45438427081212e428184ff0b6e123426f832706d2268a26fc47f08f227a225cc40b143211dc23c8b431d960ea41938455034e123c4d44427975201e42138baf09723b2c23e847913f6123c22e86b121f112e623f847d08f2128425c8369067a276c22e8ffc897311ec23e89f4884f100c2278aeb094e0f7a1afc35706b2000c021833f0ce60c421abc003061e14b40218357084e2e945e1838f16360d7a213c4df00050f2e5d78ba9150e01e450d435f85c23a9c4318a3086b3000c187835906be2ecc1f58bae86bf0d64001852d00860d5c1af8be917b60e3c17083f315b50d7e001852d06ae010c1fb83eb15aa2f5c1c782e086b3000c296847f08f2199c001852d06b20d5c187838b06be2ea45438bc1094e2a121afc00307160de4296835706be2a4c22788630a7229b412c8a7686bf0de40218b2486b3000c187804317660c7c1c58ea715390c7e1e58002861f14b41c3863906ae0fd432f86611d3a190c18f8ef90cee00e45128a4b14ae0fbc33b8a4514a2100c23d847d072e1452001c35906f2109c1878bbd07ea2fe41fc83ef15ce2fc41af840317a20c7c74e80030c822f94183803914e50d7e05c847d08f20f8422c845f13fd0c3e114830e800711fc23d8002861f109c1ac8379142a12e4187835e942b0e541ac44b9950e2ea45a386590cc228fc23f84790971109e1ac837908fe11e41cd839d071e2aa45f28b470cb219845a0435986b2109c50a8a2b1f02411454e83f714cd28ae1ac8427208a0d642138a151572010c74f8f3f160a0dfc0098a2b014e2c247708bdb07ee2b3a584c47d08f20c9c40f847b08fa207423e845b104928ae52b83f714552c1623d847d08f22c144e089bf08b6271a582c47f08f611e419389b9136e2b2622d89bc9573285426d8043069e0c4250ac0431d3e218c79f8f81208a00ac19f8a3115720fcc50a4a3194ce09b45364a159e7e0cfc0218e9f002641147c0886308fe11e450a8ac914622c14053831f079a198e331864e959341140218e9f00563cfc19f826d157311f45158ac9014e3bba50aca1506fe09b456a90eb159d28565368b0f06fe43ac58444b9814e0f32213c35900860b84573842707ee2fe2213c86306223a9c58f84b9166e2aa21acc47b08fa0d6450a8ab9071200e41fa842707de0c1c5fc8be517e2190474e831f089e2f4420189be95730d6450a83ef1552288423b8bf107ea2fe41fc8ae7008205bc7d6811f0232410404d4a7386a62fc487f844f094e3c7c1fc8ae6942b29cc1c48229061e0d7c27d8a15155f0fbc54c4a15889e2bac009802100fa020450a83f51539285650a847707c20fe42038a67034e047c87a4a7394e600fc01c8223045229b2539c3f5061e0d7c1f783070c823a7418f8223044e2abc55c8a73161e09a45c84a73880629ca55ccb1504d22e5a557cb0504d22e32539c47b08fa145622789be861f08a41bd8427061e19dc512430f8c823a84187821514e5109e01c8b471d5e0c1a1afc223044e2c241348b8e86b32ef41118ab8861f11fc23d807309ea0d7a13ec47f08f611f423c89f3064e2782021c043097612641ac830f04fa14b4213867306ae14545848bc1161e2cbc0b783f3155d2cbe1ab8b0900f22986022809a8a2b293c76f827c879714b423f84790a290d5e23f847906fa0d5c1e588418cc21962339c52d08fe11e41bc8666884f010c1ac8673084d1a3e2a2855c8ce70d6420e804304fa14b418784b3092e11fc23e8479073a19cc4d489fb218e27a2339c0451e9e0d3c3398d772142170c0c781bf0aba026c7fe854500f23f82339c47f08fa27bc8648a00884f0c3c13e852d084e137e18f8e9d1081109e23d847914ae291419f89a9134a11647a7427d897612dc58f830f093609f45308bf884fb109c339868f04da2b9c12c826309be2db45c284c3123e09f45974a61950212ec25b8b1f067e29845e88031063e2ccc32a4a81873a3d3a332c01d01b5109e23e8479084e0fac1fb810517e23eb457344b988fa0cfc5308bd100623bba187c4b70cca14b425d8b1f09720c3a332c30f096e12ec23f84790cca199e1e586670d221382332c665071629b4134826d150205c45334665963e12e61348ba104da05c4573430f896e12ec23f847909722c7c536852d07160f2c32f86651d3a3a84339831f168e2c14584830f16ce0e3c4c54b67897611f423c833f14622c54213810502120fac5579057161d0c3e186830f131512e625c8b67009209b45334b6784da299c12c80e1016e29da5a0c3cd166f029c53044b9963612dc136825915ce12e45b64b1b88fe11e4296838b0a290d6602184b309762c6c1ac826d04b22b845b384b980923a121acc26d04d22b840b88b9a815f2fac1f98ae0808712641ac80af06f212e45de838b06fa2a1c5d4807917822ebc87d8043177212d457f826d1e8a2b12021c359015e12e45de838b150e12641be8ba917822ebc1bc807921f6136c25e804301352ae657f82270cd7)))) (q (q (ReplayFast.packedGroup 6 0x11f40c6818f1e562764194852907690d5e23d835704fb09f44d24357880a002a13ec987078e1fe2116c3f51771002e23c847b134611e423d800500860d6423c847b08fe278413e847d13e61e241818ad1001639f418583488017436c35385ad0a920ebc1b184ae800b11ec23e84790016001433089f2843b2fac1f783f3045902be1d783b10b5a067420d4005800a000c057835f043a0d5c1d783b10b4e065c22b421d815e001410e83af015e0c0c005804308f2109c22f851507b228cc3c986d9078e1db228ac47d08f214544fd421d86be000c1a1833f1772087452d451588fa11e440f845f078e2702213c35f015e002c021847d08f227fc18183d9085e1e54519435f80160c7e23c89ad1352117c4c483c70ff502be23f8479001602bc4f6430f828e3d22057c47f08f2002c23e89db000a000c02184630ae2117c4dc830f08ae02bc0a0831f08623eba18fc47908fe236c44383cb019a2ea4562837f01b60104543430f88fe11e4005800508be26e423188db08fa276c1878431084e221c1e580cd17522b141bf8fad150d0c3e23f84791321002e187800b086a0d7c0058435061e0c7a005c30f08f611f44fb830f08fa116400589c4884f00140018043068a3a7c02285788017109c21b830f000a000c021800b08b60f2c28a8ea71fde15e6551837f17bd1456002800300862ee45d4834306fa0ebc8378bbc884f0c3c23e899e861f10a4187846508f611644d3436f88fe11ec4f2430f885210b40218311061e11a41b7847b08b6261a1b7c00507960dba1ebc37d17790f2e1f7838906f60fe45498acf1f5a2f5a1b7c00517520df41bf8bbd150e08ac87b8afe861f10a4215898d08fe265423d89a700860c44002848d061e3de423f8995000a0f2c3b3804306de0c3c1eb83af0af20cc425743d7800a11dc18783af081216da1e5c30305fe1d6478e83ae86df11dc2a48575061e16da190c5750af212ba187c003008611dc2d385b520de42f41878bfc845b2ee457080b180923a22002c47b08fa11e40588005045a27cc23289f8845b11fc23e847908b20d844ed400581620dbc002800b88fe11f423c89db086a277a002c36f0086000c213844f0a2a3fbc1ab835308fe11f41b48005175e29445e4803300a60c8474e8641060e3be41c48bf1153208ac1168269161d0016001836f084e113c1ab80430a2a3fbc23d847d0cbe190c32a86510bc6174c1eb83ef000a002c51f806706a6029c1e5465f87de2e92321c47f08fa0c8402983ef147d14561ab80af06950d5e19f834306ad109e058837788f611f44df89f5078e20721b7c0b108f611f41bb836f13310dde23e847913350dbe058835f88b611f44d0435786ae2faa18fc47b08fa2662058c003008611ec23b8479063e02c41af83770a2a0dbc1ba801300fa190c18a8bb91432197c1da8427091e268a32fc47b08ee11e42cf85a7217a10ac4d1464388f611e4214835988de27242368359140d14561af800308fe11f423c8379071e0e5c5dc8a870a2a0d0c5d28a3f014e014c1e6866306411456058847b08f2268c202c47b08090dde1af80b1063e000c021819701020dd41bb838f072e2ee428a866b085618e671284ed09960ed228aca8708f611e42148515147d0d7e058831f08f6190c1af808106ea18e423d84790162197c335c47b08f2268a333c27d1345190e058847b08f2123c321842f1345190e23d8479091e28221afc0b1063e11fc23d847708f20d7c203864306ee27841b7801300fa10b423383f920ae285c0d3464386be100c32181a30b6a0ed2321c0b106be101c18f847b08ee11e40d3807d15d6190c330c9a30cbf10bc504464388f618e6214840588ca269a1afc0b1063e0d7c76583ef08f611e454c8389139210a44c3435f880a02c418f8003008611ec23b8479072e0fbc5f58a1d15320d7c5288515814e209a1afc301085210b421584670972137c1bb835f084e106c0ce8e250769109e20583a9034d10161f783f915a902c6001844f08a602c42028429091a10ac213804308ee42f41f78a1c880b10141b580b10a2a113c1fc83ef15aa11e476d8a991dee2942202c31f016214542278ecf080a0e24557451588fe11e428a40b188fe11e4058851588b2117c1b089ec8163114c2278003008611dc0578bb9143202c421490e289bf005c01280da8973004c4da40b181620d9c20240b18086000c22780af175e0fcc5628a191772114c18f830108ee11e41b580b10ebe137c25c898889bf0c041af8e7d0836132c1d38e8b09d912e60218041008e2a1c57f838b177a14842c4866a815f0b847f780ae81630c9c001804308fe11ec23e8bb9175e2e941f98a3f158a014c19086550ca2178c2e983d701622d540ea835f083639f402090ef150d0d9e23f847913d20f1c40a435f89921524257431f89f60c7c227836706d20d7c20283870006010c23f84790972137c217899089bf11fc23c89ea89731284214842b062213b45dc440588fe11e456489b886bf000c0218bfd17e23fbc1f78bbc863f13fc27d850309720c7c021800317fa3fbc5de8a2108ee0d7c24685b7080a0fbc5f8435f88f611e44e4846f07120fe4554816f15cd0c7e25c84ff0a061284001804308f611e418f835f1d4e0c447f7842915460e2c4e444b988fe11ec23c836313c210ac4f2435f8006010c23b835f0852) (q (ReplayFast.packedGroup 6 0x6b40998152942f0bfc1818a1682ef16740bb4a45833616da51fc9df198d28c62a3828894570e944ed8eaf1825289609d82c0944326fc7014a1f80622d6250dc1eb03f91d467c286768e33255417e8751143631a46cd82fd05fe38bc365871906ee38ea38cc2fd03f607cc38c8e029437255450d83030ea228761f78daa943725545f38763078e1b3a3a8c2fd05fe0c040fc81f703da088411186cb0e32384c7c38e111c1240a4703471985320a4c3748719053e1d923a5cb4900d1131614a8055898a01523a3c55f0e7f16942c546cb8e961b2c39f83c90e8d1cfe3a8874b0d9611941e3873e943313ac83a4a1781ee105250ac5451edd28262a2842b1edd058e1348d748293005400981630291281e134826b04aa337a501c5850b0216da4ffc2d51e7127f61c6838317c527ee27b84f90b6d27e68208f2093ef33b412c8d0e93eb147428c84ae85070a0c68849f381a2034c42149eb8b3614ea4a9c5470b7e1592472c97f12a60b3c47249e993d2367c1bd8da893d30e1c1be8d9693cb170c82f485590aa0a544f249e7884a27ea1b6c09f06d92796149886693c73df41fb83f51a4924761f58e0090ab215414c891c93c30fe41fa8d4e93bf0fd41f78cd093b70e2401c830693b30e1c1be8e3093930fdc69c408b80e2022a4e2c1c1092126fe1c38e12936f0e2464749b58072268e2618b30933f024c25c436d86da0eca4cdc3951fc922261df888893331a94759499582ca003418849918aa23b424b6c44f0a71252e104857b05912466086900e91bf135c0f88eb303d5236e281845306e9236643c82110589223629883e4910b11540af846e904f113c1f2482584b209a41368d0a903b10ec0944813838203d414d812a853f151c14f47f9859e3a420f2c1e51d651e261c5808e8eef1e245ca821f16260b9c17487768f131e241358ad88f130b9c1748f9504aa2d823bec39d05c11dde136825915b23e545b0475f890a3d9a376c49b0a411046208833c8b27164c15646eb8a8e1592358d08f21251a9e29c8ed68ceb1cfc39e80288ce71bb437580288cdf0a644404113822619ae0d98f7a8ccf0dfc1c48d968cc713ec1ba466190c20a5448c465f89c6139c25746519c9a069a321c64319620dec659464387120dfc6ff45fb83a6073c11745f987160e1c66345eb938a108444045d38942126427645d18a8e0a2a2c8c5a7058915e67b881748a2b012c25d8314849f2cb430a8603063905360a6824f04b22bf20a6c2e705d22d4c7f38f95029a2eb2127c94b16a607dc5ba821f049e2e220a6c3f3158500d601a814d011d0e7e1cf831c88ff13cc28944779ed63f8a226c04b2171109e242848706820c7a202c0a702ad0fee7c4867687bb00dc2e843d7896e3f921e5c39314c10dde5278f5f1de50dbe7d1867508990d86602825918050c7e2658334828b051418f435f83e60d2a1acc0f706af06f4093427d9d6608b629c8ea282a30c9c0a8421d85ba0c3c1b08474830f051c2be82c48307151421786a680871fec1e389a8801726bc1e387fe800b0e540be40038086000c002800b0306061c10e849108b2116c0c6818f06b208b41ab83b3076216b4294852720de0bfc193841704fa0f643aa84ae86b3060c005845b08b211fc1b7427d808600140058183043a116413e849103820d7a13ec44f04fa0b841ac421d88fe060c2e0821d001611641b7c9bd13e20f1c40d43678b3e1674866421d8086000c002800b030e167c0c185c308b208b41d7832706620c44276821c86bf0f2c1eb8ba886af0b84188835f06de0d041d841878306002c22d845908fa20940c389c6845b0d7c13e4187878e280a0c1c005030e08b41ab83270006060c10e847d08f213ac4fe4357800a060c1a4818683070d5c0218005001608b41af82fd030e000c1b3836f06820ebc1d885ad0306067404f80a10d4e08b417e81870016010c23e84790efa28cc4fd83dd00520f1c18589c086df2fd41fb8ae086cf012474f80b900921184070418388fa11e436c881f064e0f640c14357808600141168187000611f423c8ea706ae0dbc1f58beb06ce29421b7c22d030e0014001847d08f22fd452b83678682029c0a8881e86bf0d8474f8049089e0d661ac83f707e62fa21accadb07d62b521abca9907d62a7218fc141005109f613e83f507d6113c5d7427d97660fbc2278be8845b11fc23c800b13da117c1b389b8843b08b45fa4187863e002a0c1ca33075e0ed41b4819d21b612ba036c1970752115a005c00508fe11ec23e8479001601b44f989e10cce054620a8413033a16b41da406d88f611f40a889f900160014001804300da060c1b78327066213b410e4183a14215147d8417da18a12ba0a8c005001611ec2e0849108ca06341bb806d082e15141b7832704f9002e23d847d00160d5c0a889f908d217041f088df0d66005401080b908ca2074446809b137e03340448a6682a30014005835708fe11ec036832713ce11ec23f835700860014005835900da0c9c3bb896d081a0f441818477030605f40c3859108d217042b688d9092211944098191038226dc2db88850112333c0668151079617e42fd85f70cde17ac31a83fb01520434179406d88fe11ec1af818d031e106403685ad076a27921afd0a1092216742cf841921960dba1acc4a306b212442ce83df065a3b121acc47f08f6) (ReplayFast.packedGroup 6 0x7540e98f33004a005c002814f0e6a1c8c070823b01a6342a0a7c3c708ca116c3b54005829e04d407586d3015204cc00285bb078e428c0d58025003e008c00b846514ae03343394005889203ac05486d3002e1194747800520ba1dbc0448cbb06f632f20a7c0a903a61b4c0e7814f045d04d636980a90e9204d40a7c46520b904d636981cf03a608bc28f870c81d707540e986d31e660b441698728815302a409a8744815304d43a480a903aa074c3698f3301d504d605481d503a61b4c79986f7026a03ac383413583aa074c3698f3301520b3c37b873501d70f2437940a9826a02a4075872307921b12075c0a901d607540e986d31e661cd40ea81d30da63ccc1e486c681d707540e880eb047636da076c6a31dce08da075c2350d86080410180a9029e1b4c0ea81c50462078c076859501d6095c09883790a3e1adc2ee8dee81d71a8c31d81d5039e35c436181e1029e11e436982e5038a062407380eb02f6147c1148ca5006e311c52785cd0c060f1435c85c682f707540e78d711bde074c117905d188e0de42e683c9143d03b63618231046611e417282a701da09d20a7c1bb035e1bfa076c5bd0b721d22054c1350e4208d436181d503a61b4c799873304021c140bd81310d761b0c17281c50e8a1b6418187930ff2027431d80030bfa17b40c4814f0152039c07680eb005e172a0bdc6d3039e074c043822f0a3e1db404486d8826b04d436c81350e8a1c140bd876d078e1e4a0bdc1d503a206b40e986d31e661ccc09881cf0a3e08bc043817b0c760bac1488a310f2905ee2fe8154826b07540e986d31e6605ec12b86850dfa04d422f87028d0b07540e986d31e6604c409985f588be1cc212bc1d503a61b4c79982570e5a04c43804257878a095a157c72902621bfa12bc25702621b0212bc1d503a61b4c79986c682f71b0c157809d0d921b0c157809d0d821b0c11a82af0d4618ec2fe81d1039e08c46aa81d51b6e05ec12b8152855f1b4c157851f0bea1cf41e286c88beb1c2c0ea81d113223c9c2fa8685053639ca2fac70b03aa07444c88f2707861a1414d8422855f073c0e9822f010e17d4157847903aa07444c886c305ca06bc0aa85d50bee039431a82870d460a6c3a080e90dcd17d62fa8633128a1a8c37f42358daa08d43a287050d861b643c98efb1dce1fe211ac6d5046a165636483c90e9108d611a82af8d820f2438342358da61b0c16781310d4618cc30c8625055e16542b58235013a1b6c36b83c308be1b4236ac1d503a61b4c79987330d8e0f2439a46d383aa074c388829103f61d3c3cf86e10b7606dc179800307820f243b3877b0f32432438c873905860b0436a8569025e1b4c39347198e2207ec3cf86e10e9e1b0c29285bb036e0f043bd83c90f321d9c8648787078e1dd422c87910006027417281350ad63e3438c829b0e4d1c66361809d05220bcc31d82e50e32000c1e0829d03121b8c38b871d01ca03a40c1871e8e331b0c04e86330c760b940ea81d100061a0c0c4853d01ca0a3c39247138e261c2c39b471183aa073c73046d38c661b0c17285250b761a0c387853f0da51c3e31986190c760b9404e81b70cf209e613c81888e1b0f1c39e470b83aa074414e8a30895300e47f14005803212b424f84a9094a001236ac1d503a2074c16182c10b4a3afa342c1d503a226447978a31149909de0e781d10da909d6154827504ee1a1237bc705059e1cca379c6c90d8e0b3c36046ef836e41e2361c6c30e211ba60ea81d305ae3cca36fc1d503a60b5451246d585421b3e27581fc8d871c3c36186cf0792119438645fb8a3e02642fd46cf878e1c2a2c9c59304f50c060a383008d97100c78446bf82de01e47a245f38b5a167c2ae455b9e8a3f221f8c21105910c0e0d781ad03561fb2180c1d503a615f416442ff88ae15c423a42fd94a60baa0dac4b10a4102be0d985f314c5009e84a8b568033006437b87190dbe02bc0da843b004e037c18186cb05fa0bfc18086b0836b1e5c22d8768815f02bc37b87190dbe009c17e8019060606d421a84390eb61d7406f86e901a20f4c3b18d3506f61d5c2328768836b02bc37b87190d961b7c01382fd00320bfc18181b50efe1e2c3b0843b01be1bbc06883d31a3a0c062ad834a836b02bc37b87190dbe1b3c21d86f307921afc36a86f30b721b2c37b81b501d203441f840af8dee1c6437986df05fe0c04181842f141202bc3ac83bd0ec11d8e17e8301060635041f78d328de70bfc36f82fd0f3a1d8a365c6cb0de61ba436f877308721e5a379c6df0de610ec50c46f38d96255437786cb0de5255636f84eb05fa0bfc21a83468f3b13ac1a547978d9e1d82365c2990d951e162a3828c8de71afc1e486f28e9700cc3a547738dee1c622e5c5cb00d11b7e3b987970f3a0f2436f47738f0a1e743b983c70dbd1b3e36783c90ec5247666e825919fd1e8e78d86288f0b11943d1476587ea247237bc765083a255420f8785142e1bda4aac765083a2854536841f0eb51d963b28954903b0a8440e49558f2e29b43b04765883a25543b24a51838229823b2ca5114b6428c3b24a5b94b610843744a5b94b629b620e8a1894a3294453646f7884a1bda536c41d12aa1d6a533c5c30d6529862e0849094b7108437b4a579ff242d2528c41d142a0bfc18184151ede285c37b818d0b3a109424887969497))) (q (q (ReplayFast.packedGroup 6 0xd5413b80dc855b0d545b982ad03ee2bea209c7a705261ea21aac35503f20d5413282fa86ab104c81a8355016e098c588825f15f605c4070804907fd0fee0d08481090a064c1fd435584a20d52209c26304ca2ac21ffc3ef16010fee095889087e31214243830086ab098c579430189960cf2176c29512350bae1f882dc85630ffc2eb42af97ce2ed2156c25904d22d42155c0a707f509be2418485039e40c41378ad6854f12142418b6f20622fca0d9c1b306a909ee4dc83c1139909de58b8277156109e6337896884ef048457b426f84da2c420e7c83f1562096455d418982ca0c4400884970671061645e826d1ffd03ee643826d193d03be20980fb082903ae325830e81b3149483b4025991e0964651401f803e03ac155872305d609dc00281d5039e089c11280250d0a036411d86b91add036639a86e90f3d009638380050596075401281cf03a6005c0fd82a10de2036407380cb182e29bc48e84e10d121a4c30a860b149e22f46b0826f165903ae00f800505b61e7a011c26d1a11007e15583010d8600140ea81cf044e089407782a5003e16342dd87150e9e08ec16d82af0dfe03ac15880d31a2631dc35b8cde803f03bc3618525055609dc1808025003e008c00b81890e2a06141e38674830b08ec15280050e9e0b6c15786ff08be06ac3a1856b0d86027400282cb05ca0ab4314862d0c5618bc311861d0cf209e40c2859704f509e613c8598831303bc00282ab04ee0c0416582ed0c6618940c482a70e4e001407782a5060209dc15582cb05da18cc3128189054e0b747cc83c70eea11843c842a7800a0b2c16d86fb1f321c0c22f870108b60f14382418984ee001416582ed0c7617f418081b7026200141658efc81df001413b8301059603bc16b82a70e520f1c176872d0bea18ec2fe81ab000a0b2c7d140ef8d86149417582ab04ee0c0404e800505960b940ea81d30e9e1c9c39c81b70b760bb436f865f0c7618cc384847b02661c3c0c4868301ce03bc2b486f90f0e0b2415084331e010bae17586c10e6d0bae15587250f3609dc180800505961d3417686330c4a3e643c787a1078e117c3b842ab84ee1b0c180809d000a0b2c17281d503a2264438586c50f361e0c3a6852508fa06dc2dd82ed1f4a18ec31986c703120aac341853d16560bac37a46c783a207544c8870b0f060394074828705361bd2362c2710e161c4c360c6e90f4109de0ea81d1052209dc5188f2f0dea0a643a6427784ee0a5414c871484ef1b0436382770d8a1cea363c6e705261b8a362c2930e2d1b0639282930e991af62a285608d773d84527435581d20d5235cc2591bce328c35bc38b151a0c72342c1d5039e074c6e582591ac50c0636e8301039e074436786cc86031b6c00282cb05221b24176863b0bfa1b7438582a10d8a1af434286c706020b5436b86c102663e7a342c6bd01ce0014165823b055204c436082db0dc119ce4c882a28cbf0c0437487908c430db4093461f80ba2a7a307c1bd1e4605d22fdc25b1ae117b605080288bbb025c049832a8a9312cc022839306820c52209c413158e152412445718ae2162a0f2c1e521ba2fda2e6c5ad0b3e157a175c0d1053210840748eb705d5172e0248fd0805f00bc5e545c7899e42fa00cc01913e916e600c906a8b2b006432f4593803243420bec01902f90c8600c8320828b00640a24579803215e22b6c0191ee1150600c90d289a700647a544af8032419a256c0191e0911e600c8a328893006454a441180323d520adc01902b50f9e00c83e687af00642b643cb803239ea1b6c0191cf10cae00c8e7c8053006401442f3803212ba154c6370c66188c154426f826208ec137861f0c420aa63128592854f001437482db0df909d60cc8a4484af06dc179424180be237a11ac42f219d071625681c48467134c2084231886e204a101c079079505061c883d680d7050403542018a8227720f1c5bd21110786293836c838b152c12041af8a523d720bdc2cd20e504d6050832a815306b4802400582f6001436d86d101520f0c36c4005800a1b4c09a817b0ede11a41e2879282f700142fd86d2829f37cc1c58ca6826b00140e986d3039e02a41e483c70eda026428f822e8153001423486d2800b001436086d301521c1c1e384650e0103ae012801701c1001600281d5004a073c00b80e101a6342c12c8ce2800b00140ea81d30da63ccc3794005826a03ac36980a9000a05ec0a781d50d8606ac04e86d303a63ccc17285250b761ad431980030c323bec33c81c50baa04c40d741c58d8614940ea81d104e20b940728287051e14f434181c503aa073c1548d7103f637b46238fa10c1e293a0e2c1d503a61b4c79981af88b61cc20bdc1d503a200144c886c3026a03ac0d5809d0da602a42e081d31e660b9423d813302f614942dd86b50c7618cc0c480e5051e14f4341856b0e5e03a437286b30e5505ee361809d03aa07440bd82eb052228c43cd417b83aa07444c8878108f61b0c172863b03120394074828705361bc2002c13501d602a4002817b0f361b0c0d585250b761ad431d86330bfa18643128efb0cf204cc23d81ab0d8602740ea81d30da63ccc17284651f961cb438d82751d6105ee09a80eb035602a40ea81d30da63ccc0bd86b50c7617f4232845b0ed61cc40988fca82f71b4c0a7c45b0f19001607586d30152) (ReplayFast.packedGroup 6 0x1d360c881748e9311e41da47058b4a169c26c46ed894e1bb235fc18d02e91abe0c786ae8af300142bc4111835204422bac19f0e090e5e1cb86be84670174119406b8aea01aa3a2c44f071e12641ba802109360f923a1c01f00511d060d58a56822303a4088428385d20a0a1b7c2d106dd1b4e65b837f1c111b061bc86d28bf317e471e838919b104fe09f86c08e7b001420886d88e7726dc6be44d38cfa134a39cc29910e91a764ae82931249085e10b869c85db0bb414c829310a51cde1498299109d1b0600286c1058d1cd605f81a6840b08147b58ecc8d33380c34c8d1e8e671ccc16982d1126d1cce45d82cd115d15c62b8846e8d83082436082c482f705ec49e4731a09225ca397c32b082d1cb603f820c8def1bdc157472b98160912394c3f907e6385a393c387071632ea392c5a10e011c8e1a78717024d1c860ca808507951c761f18d368ccf199c38e8c928e3f0d2c2d090228a9b153426c471d8cce426238dc2e7034d1c6602083f08e2f017407b833c8627130c1898fa08e2b0df4666470f87161c3a389c4f500e60e94810835c8e23014c0288dc08e1f0e946098841079d1c367198e0a8e172cf41c28e6c8e1337f4657838d1bed16562a78f468af7192c2be45618b5a167c2b045778aee15ec2ca45098b4a1422383c5410ab91426284854e8e0b02ec328457d8afa2eea36ec01b0db91c0e4cc8ea28e03001c19d46ff8042028a373c5830dcd1bf62d282b70515096e6b7825b19c11bee218835881df192c07746f5884a1bd2176c2ed10c91be627c857705e51bde3af854d05e5193e4fb864f1ea51bd6210881e8de7113c44a46f1887e16fc86c40bd817a3c42374cc7d07de3202373c587055d1b9649c8d44870331f4643838118fd05ae0b586e3891e070a2a7c54f0a960bca370ce690dc1140e28182ae8dc30f141db46df93c238f236ec02102051b6e2aa8559055d1b3e08686ce8db306f40ba46d78a82157a36ac119023e069a369ce5719851b462a3855e8d9f041c695428583be013c1f382850a620bca366c40705fe11ba365c1df009e069c1e583fa8d9316fc2c546c78b4a166c2af46b982d205840d343d59b1a1ae403883d48d8b06f433646c384da3452360c24305e50c6e2a0831a8d7336341d28d8a8d1f0ecc7e6468780a2130c51e46858ada069a33dc0b7005119d606880d30f4919c63c2828d099213b2255c4ab0639022e1958414806f00dc045466f8b62168c2b0465f856a0aec117465187ce0922327c26d13ed050e0a1862f827e00a2040c08106e918b6258899a8c57063c7a64629838239ba2fdc8250bf6338a30fc42501a20a642de82d30cf5187679284fd0741185619f86ca80b7016c02b81a68c1b0ef43da42ab80660e2415545f59e5e2fdc1f145ef8042037a2ebc259169d171e2a284330ac116de03f81a6821f06b414c810e8b5f15142178564821716bc085810d02123382085cc2f021630422d7d081186d001e003861e8b43001c2e34599800e435a2cbc00713f114c600389fa890f001c4464485800e280a141c0070505120e00386508903001c74d411b800e046a23ec00720f511ee0038a68884f001c82043ff800e14c21fdc0071cb10fc60038ae287d3001c55b43e7800e3d8a1adc0071f7902f600380bc86ab001c7b2415b800e056a18dc00707cd0bee003860c855f001c2db41a7800e069a054c1ad05a6435405442ad800e187c19c42a78b8610ac347426f89260d6a0fac16f01b9073e1ae83a51022193a0d2c0a707121a1a0d0c6051d1a40b20cdd083083e109443740c989ca0bca006c09908d9001e00681f70336003400380c9032705c47c540c98326003413681fb0191064e13783f31561001e157800707d609ba067c4eb1121001e0cd8f3d033606840c9812702e2031c15781f5019e069405b8fdf01c200441fa8a89174e0fc400341a5855e069415640cf833605c406381cf0092033c07080b714f22d6c213800683eb066c0d08193024e05c415781a5039e0bec0fa804901c202dc15342fb834a11f20fac31b05f607d415642fb8b42120424285af0aba0d3484f42ad839e0a9e1f58b5e83eb066c0d08193024e2ad4082800d016e3f7c0fa81cf055a0a9c1f48bbe855b0bec1568a9b07d22a2217dc3f516510ab613b8a4117620ab43bc82b0855f066c0e7848109062d8c58b82fb15ba05c405b846f01c20de402482ae85f709b458b4277871a2f9a0cdc277033607ec00642ad806219c20cdc1cf16a2066c57d826d158202dc0038fdf150509de156819b04d20ffc134826b1562073c57980b706aa012406f83eb04ed0ab60cd81a5162209a45c941a587a240d4137419b83ee00361aa800d16e609a413582ac801b0d542d785a1034200342b0819b034a064c1fd85ee801b0d540e78b4d08f62bdc1368abd001a120c242903116f60c5c17d447b83f200361aa8483090a073c5a6903116f6003417dc3ef16ed00361aa800d05f609b424342fb957a001c3be8a7c801b0d542418485039e2d348188b7b08f6162417d8af7097a09b40068abd0ad702dc574447b86aa11ec17dc2fb09760fe45bb447b86aa12042418af704da409455e41cf84aa073a156caf703f20bea0e7c25b04720d54156847b157a07dc0e7447b86aa096423d8487843e2bda23dc25902e207dc23d81f7206a11f61f58b1088f7)) (q (ReplayFast.packedGroup 6 0x1b621c1c6410e3a07ec1a8834b03e2085411182270b0a1e441518555085e0e0c0b38ad68f23190423181fb06a207c4111822704520484091843101820f8422b464183f60d440f882150446089c2ebcf8b15ad01ae03582448a77175c57c453187f22a221d6c3ad15622f9c3208d64875b09a46b286410f210e0e2988227000a085428d858108c6121456d8f6d19920eb4395853a86ef20d47358ab1212e0e0c70f8e2306ee318241ac2690f220fbc560453b88fa14ea38ecae915ba20d410a8223044e07c414e829b15b226cc23480dd0e392ba641a8291053a0a6c5ce89b30a3e010a570c16702be069a56ec29d106a2b7414d844295bb2b7441a81fb042a088c11381f113222a5457084571f162b9e2338ae3953e263a570c227042a2b740f88991152a088c0fd84691f16115a56ec835053a0a6c2234adb8b0212142d0852a906b20d455a4ad993222b3e54a8ea2906b0a7411181f103f60a6c56782150446089c41a8ad788ae2b5654a85fa906b3e2c2338469106a275c1e38a128bdf004c2f74acf86960ba422089910202100c1938acf08af371422b908d104e1aee26186ba959f3e2c0b380b702be037c81f81a6950b1ba4846882717ce2a14564c0a70ce92b1626484849587322c0538c2a95832aec1c18c9890cb1da47f283208087219483e880300852af60538a2e922f0fbc54b464195762d74750864113b6245a55dc3ef1b4d2ae61f78cca956f20044d683c913612ad60fd83509563362412c8de8955f3e5448f8aa98a6e3eea15fc1a7057e22ba147c3cb051d2a8e20189f6932f20044d883c1132d2a7e40083c713612a760538c9095370ffc78b494f92f60b344a74535a02e14e416182c10a6a2ffa54cc5730b312a5654a85388aeb247c2ba8126952b405c352432d8a320cb465683e700312a4e12a8c2c951b09ac6774a8998f60e0c6944a878dda11cc80b824694f31bb453c84728ca7194c02a4a8599f2341469987131a61023e7f1808f00e2375a541cfe3011e01c46b34163950609540b14a839bd609646c84a7d8b4a16b42d886f6810313ec040471b8e36092253cd017049529de2fd8a418c9634da38ec71d0bf51ec61e4841f084a1ec23e3c7e3059e1f1a2cbc16902c2165a288ca410a21165624b84a109460b8c2ca4a5794ae183a22bce371a920fbc69c43218642115a374c6e907f2426a50ac051098628524dacc63187e26d462f492584ca0944685435586aa26e44924a7380f61b52536c1c121650f5e1eb858a855b001c0d382ad013e00a2534c007034e01ec014492d92f20a4c4964a6186da018252dc54f1e81295e04b809306da3c622dbc07b0b6d24961aa892494a702dc23d49378a8a2fb215ac2b5050d245e649867718051cde2a189368a0b1cdc42f8295122d0af615e85048667061c23640ff81fe0cca39cc73912b90cce0508332949b41843f94a4580fa0dd2520cec3060d1c860ce8720947b130c61e4a3380fa069a44cc899053225e250cc25504d6342250bc5a509b122064e784251101285678684dc941318fc7c14a07812e024c2694a03884e026a3b2c7651c1927ee1368c1893f33a7c00a848693ef0ffc1ef4989931220b24fac2511ae527b613182511859279e70c83ef1c4d26ee6f182591af926e610482f2936f004419d4999814e2a2c3fd431fa1560c7a4c4c41f104525ce7018be71b05239e6fb8be71af515fe47389808a0b14142bf496188b60dd24aac04907e1252646b88bc928b0124257470189961c0249eceaf16b924e62a7828c926f151419d445388a63bfa492cf5705e519960088664923b0e3c1d7491b806600f460c424d8176093246fc0492181235e131825f1b211b0e3618d7a917b360c1348df8915f02ec125488d88f20eba444c2cd129121fe1c48e1c90a7214c4af4875923a09b45e2486985ba210423848659312200c4ab485385a6232a420c57d0422061a41fc3c720e1209e4479086903f0fac1fb8cea90270fac1fb8d4890230fac1fb8cfa90131fa41e089608ff314c40da43bf877e1fe441783c113d91fe61de83c910351ebe5ec8c9e8f4f108450047a192e61084434479f9b560fcc676479d9d3a04b23cdcc7b06fe34a23cccd0319ee349c3898d288f2f034c068883a8f2b09fc15a81a6829f09640a747938a5a36723c8c2551ae51e3e12a8c8c8e9f145c3a7478d87d633123c5cd9b07d636623c3c3f507d6385a2fdca070bf51e0e4b582d311ad1e0670a837f1975112e099844a8eff0ca41b182f28d7f065435f477b828a115a3bcc60d079222220b6c00502da137a284c5ad0a111a9e35384408e6b092c7f9847a877f20cc50783bf13e102ee05d87348eeb0bec06f477384b23792375c5c30dd51b962d885a30abd0e061c086e5070a0e34699477195d6129c413471b817e02ec38d824689ff13fc1ba45038b7e157a27fc4ff0a0509ee3b8827a889f113c1f047719cd2202c1df89ba8edf339c740460d8f6e18343d7476d87620ebc0c7819d0b651dae3d6887f079221f23b4c49720351d9e53d838d17051b5e28d86d68e9f146c3a7476391b60aba3b0c2bb203a093230ec4a10932129c30e463d8ec218f444b47618842279a3afce3b07f2353213dc27b10111cb609d872c8ebb16942cd855c8eb73aac0c388788eb30ed43abc5ad0b4e14ec23c46f38de60e823a7c5bf0e0d) (ReplayFast.packedGroup 6 0x1bb41248e608ca3011c1f845318b82194429889c48ca3145c28d853107c2085411482230ca2398406e8a950f421ac42e08e9f002a0914783818b09211e8606e86c3117a007c3cd87a105a60b342a782f3075a22ca3cdcacf1d65194646b8e6110ae037454a8ea30f420a644228f2901a60b4c63d46418f3609a4674837f18e9153e27281e903f914c621b80dd07c20854111854f0a6217ec54a86b08a63153c21b80dd07c2007c32884290b8209e483282230452085428d8517078e17ec29884e505e60eb445885eb84c61902298c34b03fa3cd426b828505e60e9c1d688b10a61153e1118229042a10dc06e83e10a36145c00f86511d3e0d1400985eb04f241940fe81e905e60eb422d8663078e22c42a7879a8bd7088c10a80dd07c2146c28b801f0d8607f40f482f3075a17aa328c2230ca210dc42b80dd07c217ec32586b08f930d2c80081fc8ca30f8428d85c11d3e0d14008801503fa077c268804f0ca2398205dc0bb04891f1e4488799951609a41358cec8907320c1f98cd087c300741cd848307c206fc113822904460074822871d13fe05d423481990dda22bc2fd43e1803a0e6c1f042cf8fe61f9416787c887c30f84383cf3f00390f8600e839b0906085411182270452007425b83e1067e10d440b84371f163a7c0f880130e0e050483783af10321e0c2a787988e0f007c28b899908b60dd4383883f0a9f153c33a4707803e17ac799823f08f2206440482d311a917ae45887c7078e251a242c86508e50f8600e83e1042a088c11384848a9f09b455c4485896e0b8474f801514f217ea1f0c48314a2007425b84830a2e007c1f081fb0e0d0f8600e84b71d3e004c28b8483042a088c1138229054607c40fd834f12c22b6425b801f0a9e0ba474f801505c2116c1f0848519923e4c54288430bd52a1629082690f3d26f64de89f1878e0eec4f849bd93aa0f044de48099012259a421ca850f8e0f1c42145219a560fcc7134483803a0e6c00e84b71d3e0054241852109f20b8437682150446089c558824b0bf5120e28f82150446089c00e90470b022a3c14e8e8f156200542414ab19f763fea547c51f1f552a2e695826d1b212a261d983b10a520cea4f7cc0304da300240cc819078e0eec4f7481990620ee440c4a8587ee1e6a389c37f0e25022e05c808a8e0b1c1417942b785020adc15744d989b20f0c1e2883294ef09b4692478184d609a463a838919c914c62988780906b20d43c04a618972415c397493f927e1fba4dac18f0921266628b851b05d2153c242485b84b231221e6c00121ce0f323e3c7c70fe1210e3d3885b108525be0a683f50eed03ae07582468edb21e43b6493f877a1fb22bdc4b10c5a11c40a3857b064124ee02c80a2926b0fbc63646738d4e19ca3f5c7eb06da04d248bc3b304f5219e530802890b7216c43348b5855a396c3fdc3c707861fea455c0a71055225e21b83508dff1a841f886ff01c1221e21b834c90bb03744f147078b861c1a3b1c48d0ec520fe3cd8798902b00cc01e8c108ccb2b8433247eb837a104431047df9e123a8c80046e188060f8a1dbc121207509ee13d86e1076d19ce33984408e9f278c69b853502f51c760cb818f02e90afe49d88be84eb09fc14082bf04ea069a320d09d1b1117b643582cd10b905ee45a817a877b0ef41e487ea8baf0f044b7454d8c1a221c1e08896876f20fc40a83b9076d14ee1d3834a89b320bc1e38a0e813f027c2f6445791720b4449a43d9859a22aa1d6c23f1e650e0e4ab82d311850dde2cf84d8866312b409342ad9cba262a060c3310a99007600e80c10e3a089c10a8223055a07c40fd83770542279406e8ad686ef0a8c4e2858513650ab60fd871d003a088c1138a7706ee0a8408b811d003a030438e82ad1366089c00282150446146c28f85170b0a0e0c84f8163155e3fec7ca438394fa105a156c2150446089c54a8163213e26cc7e680b9044e085429a80050446146c28f85170b0a41f453e8f91066216e41ec846f02be035c1568383059a14ea1c1c7df151e24fa1bbc71d018200741138005042a088c11482a30eba07c43a78a7701ba2abc7dd8163128626b47358ab1151626641c483c913690076111801d024207ec10a822703e22b5a021c475027a1e4200ec71d00860a8c06081fb042a088c113822903e20ddc1c1842b003a119c2eb401d8ed21bb419d8011003a037c12485fa86ef0e0c215837706f20e542338f8b15aa2a121bbc3830dda175c22e83df08ae17bc557866306ee263a1c1c41d052226c44d683c910061f9a021c2270446085406081fb0a3e07c402184690bad010e20e82910085030638e82150446089c11481fb06a20d2c40b8641029603040cc8191029a2cec3c88175054617bc2178383075a0de41ca830717ce19245db85e915050eb63768fd9029a245c1c489db17ce19248018d64870706640c88175029a16d40d1851f0a2e118c1ba9033076620d413d40c18c821c740fd835103e20854111822704520e0c5448395075a048409180c113fe120e12285fa875b11841a8834b054610bc56b85ef02ce2abc0af9033000e120c05183a307592ae654e8c3095130d4440b834b08da1da4376813d202e091c3c882a3085e17ec2369017048e04f40b38fd9000e0cf424183a307520eb61d68667106a09a43c0483587120dec55c47918242))))) (q (q (q (ReplayFast.packedGroup 6 0x11fa052c181014a05523c6c78d147d0d9e6aa82591b6d09d613a871a82f305e41b349b58842347a1b3c429064e0d9c4da83b482f30c9c2cf85ad085205e24ccc9a91006256a180c30106a121f64b2829910f926464fe8e95152120d67ea8834928b04a40e0894493070abc140859892e3035c06a81d3005215b4539405d881601724b0c98b0fea0f044c1494f8b3a27aa4a5c2591b71251e2df886515321b22116c22d132124fe2968cf0927b29dc6c449399872042467744cf899e3b8a02ec05d020524de29686868a8b15144ee44078882415422340bd880e02f215ec3e7057a0aba499c2f700a63ae23cdc8650f350cce16c833290cb167c2d3858a85670acc05d478b90ca28743c5485b97ce216a497cdb10a5a36ca492c5730b82162a3c6c9df0f1923964298f1507b121961fa878a87b3219416983d891c30fac63348d78b0e171245ec051189d22ce24b80b0915f15cc36448979a1a0e1c0c241d183a2017c0144289800a0a22444cbf7053e10f243fc4fd0835219649988b690bb09a454948439e16000241fc293125d1c2e3858b34906f128c24d84ed143520d678481fc904b313412c8c3a903330941368c388fcb16ac2c547bf9c920fcc6a64705800a0b144a58704818b0674062809e8f0322244b547278e4e1e023cdc58b142e0f5a3c0c87f198103be56380ee879b029c1e6476182c6247c3cc45d7927e25c41e485d68e9f09646f147359896096461b46f99952096464d46dd844e006236bc59b01c202d416446cd867e0ec21bbc59d06ed18be1608e930c5d15ee06a815a8a33267c76d430186020d221cac51706350ca61948748810b338c6818c1b080a31ea00cc3e1010a0e6c02d80190d950d364a784250bd9021600c86cb00b6147c111822900321b2c0d7805b0a3a146410a801f069a07f452d84e5003e016c1a48f010d5e3f4c0948395010a1b342bd86b31e6e167c1d987168d9b104402e8ae08af715ec29446cb89d6158a1a6c0190699134647282cf07922382047c0dd0d423d1c2684019803210ec111808f0cf70374320408f8446190400c84eb0d8e08547dd867b08c2052c00f85190a3a088c1cd8541072a0de421d842f045217bc81985291cc203f40ea802b03fa0d2c79a83a3011e1b2c6c4825f1af91b2e18386490bd22a0c3658c8a811f2f9c0ec86090bce09a40478cba8d970c1c49e8aba8cf7006427586c7086a0854558801f09d6183c37682230c820b8c730460f8a2e161436b401984520062294cfb50c8101fe03f8760818314a406045a98b8624da0eac1d50cf5164e0ca86cc8aff0744365428583aa0a12297c0050b25006602d839b003104e61318df6803306bc21b821500b6147c00c8471202e10dc20e817b13023c9c508401980b606bc00e82150446147428c8431003e183c06b8119003213940f9873514b63ed200cc215044614743e481fd003204e409f40198a3224e40e281e900310b0e0fe9001069d06be0d7805b07361b7416144238c8216a4730432d8c82247c73042c3842a016c28f839b035e0b0c23380dd0e9d0b0e02d81af07360f844a482150a3a147c00f83510692136c272878112de0b0c2bf885c8587007c02d81af0a3a0f8428589490f0220dc00c851f0b8a1be4161832d07ce08fc21190090a46215c1e4852f12f51e0639a88910c821e6c7da47358df23eea0d7c05b07361e0402d81af08ce03720d7c05b04461e0400e801f1cc2037405b8215035e247c5548244835f147400e851f0b8a088c0d7854f003106be17480b7047e0f9c39a81af08811e8611186408f03088c00e86408e771c84145471f813e0eca36ec1f906a1198e04086dd0cc5199e1248247017e3c1a316c1f9069502060408a330cc513e614d90b2827f07cc756400f8072003c4ed405b87c2088c27c813f003e199c02d8a57208a007c52b80d7042a08a479b88970c5a12b20adc1df009e056a02dc13f0cce13e439d85c501aa035c0de815f08da41143768769003e413c788886509620d440fe811903be013c0d383fb00b6027c752871e8e77007c52b46c3813e09ea333c4f90dda190473082e30ed2007c09f82151f761be425b90170452199c2f786630c86275a333c13f09f21bb43208e6105c61da400f821504523eec80b86f9096e09e42f78f1f11b620d412e86668c831904352c26304be099467146418d8614c6134826b19c113f62ce8a7c89f304fc2348faa857f412415f43c584f222641e29064890b418c834413f827e3eaa1f7c1b90f7d0d360f9835085131be4163422b864e09ea10ccc51036b0fbc62b413f844604fc10c80dd07c214c4376801f042a08a41158289096e0cfc0a0888d036a1b0c52689f10f050a2606e89d705121e04361428993ae03742fd8a79047a05ec2f5422b8ed208ac25b83451d3e3cc40fe422b90ae03744eb873b150e209209fc223027d05de4928de0827f08ac2fd813f02ee0f842988219045608a410a8351028206d4242817b0d8506d613c82650c8105de298813f07c207cc0da828902ee0a1a0dac1b509fa13a41a68485847a29e21a6c01f0dda092c35280bf090904fe115853107c21da409f81fd200207ac1a680111d1d04fe376876909d206d427c85fb049204fc123422b81ba08661188437038214c400f83e102561e840ee822b0432076c7f284ac8f431abc7e9812905f6) (q (ReplayFast.packedGroup 6 0x7e412981fb029a013c5568a2f15ea01440838227163a0e343a5486d844e05340fc82530f2207ec5f38767071a09845724791810e00a40fc82528ee3027c1d8473d837a1e4439e8007069d1d16028802f1e163a0201ac385006917a617c80730d55081629680a7040900d627880710a263dac01a450d9d823a342864065814e00b42f185e91fea019239dc38f0eb508de29282368ad7014c4cf455b80de0aaa263c38b06f2131c4318c9c898f036c1bc84c719a614063a28e9f002600543b844c7898e0fcc64244c7809209641348cab0ad632fa06dc37d01b50fbe07b84270ab5036e1bc89d907de3d3c1bc89d907de036c2808d43098e3aa41f98e4307ee391c26c871588ba3dda280c04502de18fc07044b98972026a263c4c707ee391a263c9d907de036c022837902ca3aa423a842907e6390c31f8f1081b70df44ec850b01b6089443240db80f601145ee83790c7e026c874827b08b617042438f4f1c861acc1f980db1a850fbe1c5871481fb140426340198a3e006205fc29101f901fe05f807e837706ec1f7467d8cfa1cea26fc4df14c1074e0e98a6886ab00141aa45938852164a2cac3f512691296252859487af00141eb46538ca604b23aac3c70776264a383cc8f17ce32c22d4c2930fad1506150856283670de43a540d9809239fa064c4e90191032e73182f303d2092200cc6dd0e0e2a1450b88c312ae262c2dd87550a36145c4c685410b7e22d4851886d003215942d4841d130a032c0d94019950a255c00c88c3035a136c4c5850b01b223e2542c019070514ae27b852a950714b450f4a7d90e21eac1e4887294f325641e4895a92d725ac2dd89d494ef0e8445a4a73907e259a3cec03103b2208430183c10f39297613d845d1dd5267e038802d014e09bc5c3496f949e0e7e3028e8d073d24ce7b58ec88de712cc753461380e609ba1cfc52d0716184c1cf40eb8de6395a035c47508e20e3c32580eb061e01aa3f5c4b1209613b456287688dcb029c343466f80de24ca191c0291db601040b787ad133d09be7508e9d00a60e94137832286570cac43f432f94ba0b020b6cdf704a237a2014c087005205b40fa8029065e04844b7432f844a075c17382e90a5105b61108bb6805319bc014812102de0e7450440298052394c1ce863e805306442d184910052007c539804f03be010404c80930fd609ea014c1910b46124453987770dca067c2d8804102da224420b8a61083202e41978093005129ce0208bcc8dcb19bc15081f48d53026413d466f8d5219bc18b86e48d53013c0ef89eb033e168c0c885b1062e1ddc248812b11be1aa44484a5d85ce062c0cb813b0ca128fe0f48a5a8f7f204c3df46d99e061b6250ec1bd003e0b544ff8f2d012e0db24fec01f095d254e71c83f31a7522f645e8dba926f096462249178a5a327213ac3e704e922b62968d849103358c6c3902f1afd1f962aa84428f8f0f243e145718b7e15c222bc45705a60b3445647ad823e046450147218e421424146424184823c223a9c7530c091cbe1138e608d4f0e2452e41a18342293a031d03d00c5165e0538ef50aa340f486f4507805a029c49b447f870e1442071c39301c5106e760847e863f13747a88ec884fb13cc2788ddc82ab03f400c807b01420b6c234846b08c61cfc2818155083a2244440827d1972001404b809302de1cbc325841a82ab006407e807b063e384c701838700f6380c0aa8cb702de0fe468f415582961544704850702aa374a2a8c071179e3dac7ad431f88d20b6c00c80a10e7e140c220844708d601ec18f441b943205da13ec41d04fa22421dbc5ef1e5903f607e885508d20bb423583b70cc20a641e487ac876f03f442a846907860bb207ec2e9003201ec16d8469076e1f1c22384411d6604042a88bf701fa11ac23182790d4e0c9c2cb86c108351f1e05085dd8b7e1b4220dc1ed045d0ede050895300f602841a88738863f08ac1a542d98dba22d203dc07b0dba1d3203dc2db08d617741708499009242a40af816710c60c7c11780a1000a106c0ce81a300f639d416c80b703aa29a402b834f076e07f220dc2db10ca11ac431831f083608ba38ecae11cca1f922eec2db10ca0c7c2358863045e1c7420dc507122d0c7e16d846b08c6219423489fd1e9e1264765831f067e0ebc13d431f863e0b6c0b7846b10c61cfc23180a1000a11a44ee841b1122177420b85390bf5106e16d846b02de218c3cc431f85b611ac23189fd09323b2c7a7816f10ca0c7c1d783b3067e3d0a050c2db014205a40b78093012e001450e82db003202840b784e30e7e118c2358469147e00142fd86410a7222d4151841b1d461f1a51fc22101430b6c00c80a109c700142df84e309ce0f5a050c01905b62194050871d1466141c1d9831f88d611a413d40a185b6006451985070e7e118c432846b000a11a47fb8a3f033a01ec13d80a10822330c1d782791102132c5398ab3088e0c7c78f841694e70d0c0fc81fb12e528fe16d801908d628cc2838865122f11a448b4a3383f208ba20dc3430882177420d4965890a259250ec36d2161286e2358a1788d222d200cc51f05b611a400c88b48e9b147c79f473f8b3a1cfa0ccc1990e9927f604c80971d3d26de1888165092e26da4f5c22103f902f605e81a693bf027c36a44a9a14e0a8a0aac155095106067f181559ed6) (ReplayFast.packedGroup 6 0x97600780d501ae057c4ef421b835606b43f441cf852621420d2c2990cc1068e00781bd0d09067e0a587968333169c8744127a0023a8c79a4085834634b40f981a31a5a066469281a5010a34bc0938ce319ee306c0188051033e152469382131a0613cc0ec8681025b1e743018a1f1d3a0eec096419f99ee068c69681991a4a306c028812719c600c469481cf0682349c1ae86550bb2178c0cf8068839f068c69681991a4a430c0d2cc7b1836049c671831d0c12179c0428d2f024e338c76a800907b9068e09380851a5e14b460d8ce300623b740ec41278332349425d804b1d3e049c0428d2f0332349460d81a3034a0cfc693805316961a243488e9d0bc2086c694839321de31ea0d2c0851a5e14b40cc8d2503ee345460d86cf09c21a442f08001014e0e7463d41a3833211346924199983600cc0428d2f1df2066467181f91a5a07b47c28cf6833f07ec0f98d15098a33da0cccebb0c12191c33b8085070e34ba093c1f91a5902161118ce31836293c3048647042a08a436e8127096e43c4042412798f6276c69240cf8dba3f7202ac74d0281013e0ca82b4805311242e6401d85ae2492007c04f03be00a402a81fd003a1134007405583ee033c02a8029024e2964018819917f6076400e800f02ca18242f38029001e0e741c78aa11fe22f720ccc029003a003c25b82150732066418a8b3f15420de40ab4199805200740078399014e2a82093c0cf024e06641368a2883331a2c51b41918cd6298a093c0cf0d76013a067c0cf003a2a0400740cf94d600a458c804f00aa28bc06785071639033e00e90bb001d01560078049008a00ac014804f039201541f08127019e29ac5178aad163a2c1c58c8b6505f201c427886aa819f09b40674127871e003a067c00f009200ac014804f15be2b94261875303b1015602a800f003a3cfc00982e7062212641068045045e033c22e845b05b9033e007801d0622126c24c89951e7e0114015801500260f941ba8bef152e2c342558bd480cf13d42f44055801e00742da81a300aa0e3c3474055803a22d2014c05500ce049c067802900ce299402a826103f629ea067c055009e01441ee4067803a237c0074055803a003c22680550052007400782e714d62c7455e822715f21d34167904703310156014800f0966007402781c90b6a068c2d1819100aa124418b844d1d12019c5568e5114d628bc00883b3160e2d940289011019e0e9458140cf85f201c441e4055834616d402a83b300cf003c00e838f1fd5015600e8fcc8053003c259869b003b00740fd8067003a07dc067804f1632130c0d28b1d0a5a3af4109868d15da3b040e7401d819e019c014800f009e067c1a0834503f21ddc0858a2f1606014456680690bb63a7474182b100aa2c347f4801c833f019c02781df13d5049e514826103f628e2067c191001e0b340338029033e0d1409387770b620d0420c825d019d0b3603380291642013c3b78067044a00a456f8267173106960338f81001d019e36e8067009e2a9c0d28aa1098614b475e868d1d82127453881cf89e6143a0d2c067001e0d140fd8a7b1fa624d2033c1a5009e014401686dd039e07ec0fb80a700ce178c2e486930c0a0b3418e8b18859b013c02884c30d023af458e41cf84ba003c0cf85b1039e0d041a284eb08321ddc7e98890839f069405381a5009e00b402880670bc61a4c02781df03fa087c0e786dd04ba003c2da81a30b460ba42d882cd1f52159419f843b076a1834176829907790b360278b8121222e0a0e7c2e705d21fbc3f087d9059a0a4c5b841a5801e013c17381a50682296451184c30dba297c1c5852d09ba0c7c3468a351d8221e424e8a48834b288c17381a510f208540278a431492073c52f41a5948628d40d185b5076a003c0278713149206941a28a590722297c1c5902e8723003c25b839121da3b820d2c19f0b621ddc20c834f04ba07ec27581a51121097612e85a3001e06442488345086a1acc1748817001e013c0ef82e705d207f4431846708ca215c0bd8b7084bb168c007819109220d1402781df04ba09ce10f81fc84bb0ba42d18191102e1242129c0510b2d06967e7800e829b0e3c280401d809e2bc41398af4801f0694007801d044e297a00ec1a504a628bc00e82770299007600e8253843e003a0d2c00f043e264c00eca55176e094c014886c801f0534007825d034a00741148af514f616ae01f81d90c12191c4ed41a584ba0a440d2865684bb088c007c00f14aa09741108a7504a22b4a12ecbb704a600a41348a7e801f0b9c0078879041e097458e8269173d09760a68087132200e45f38b0709e21a7a007c14d007206942d185ab0b16003c1c6825d20b628d212ec38d00720b9c12e8b3f173206040a5817a84bb0e343a8804e801f021c11785a30b56162c1738b9f168a01bc0bd814b0332003c3458b6b04a207dc3b341a583f20694027825d145e01443c8814d157a422c3ff86dd1639069612e81fb15ea0ba42758505009e097451780510f22053408281a48f2309740fc8bb684bb1e4412e8a5510db096453a425d83f6264c4368a3b04ba28e249ac2e910ae13ac282486d829a24d443681fb130a1e4413b898a93270534353804e93171a2c53a825114f526160a68791044e013c55386a714bd24d60fc814d0f2229ac10881f9145e156c576486d90da))) (q (q (ReplayFast.packedGroup 6 0x5bc05e8ea709323b2c7548f8110c63d3c593818908521c5423480c5010a040c0a280db1a92272c1e989c6828b14b40a28ce9183e068469e414586fa2752081c26919e1031676583f3042603146d782691c51031613e81030d121a5406280db0a250316296902d0189040e08180db1c86390463786131bbd040e13e80c505ee13042b38495038e35a2062cc6b1b4238fc27a8dda818701ec23640bd817a05cc22e816f1d4e127c02288630312031413d83af0ee2169c80380c30bf50316022810300ea02f40b98213202e058422e816902de3a9c24f84991d52218c0c488db06e605341d580c5028a091c76b8441084e1902126c9d5079227420a2c4f9048d040e08180bd08ba3d3c366827a82073aa405e84dd02e60114109901702d205bc753849f10c601e41e5824d0bf502f6753849f1d5201144318f4f09723ff404d82030c7e08940a28075073e16c405e859305fe10dc081864104fe17ea1cfc48f05fe3c4421881c280cf072c033433b84d633c20c4c33f1e9e0cfc27d839f02ca00440098311132a06247ee8497067610242bb8c7119aa133c1bf8e45074e16622bbc33f116913ee19f8403136d133e05387f4896f167c1d9439f867e14547a7831102ca26548548fed092e004419d8403073e32643008dac873f12dc2678c0d063b0e7c18e44cf92de09b464044b799a6002463744778aee0f9a202c3a1198616ba1c2c4771d910a166c38d81070a323a0a0c285028231e41128640850b1bfc0a0cc190282348c142800919c10a1614286488283182c68b82851a42029c0fc8ce10dba07cc3a68cf50282014468d90df06fe40f401b4285814e1a1c69182850dba1ff2142c4db0dce07f43058d170d0e348c25b80a7005a10141bc837f0772346c12d84fb133634641138a2700f6161436e84d72002133c68a828511c910163738ce10d0e348c20282151a011b9e34382231a451a1e053802d0a5a25bc67086870dcd182e3058d23183208541148d010ab631e2305c3050a160e1c3058d2103f22f9c67046ff844231e2373c1ed19e919260fc8d208c17348c3058d17070e14b40f68cf51236268a305cd17070e338457786490c161b9a37bc01f092e128451f46e799c23aec68b44f589ea0df454146db9f1617ea36cc039006600fc60146d58daa098c4fd46d5985e099460846cf81a2034c41c4009814e0c743408609001223722d7c8d30f8e235446890a31076234c2d7829d1152039c3e188c30daa108446781790d9d1b5614888b9214620ec06880ae8b5f235446184eb086a428c41d88b90b8616bc37588cf11520a5c41d80dd01a226d2367c3c111991b161f18bf70c95175602685d501b91af636e822e8d730fe467643bb80820eec50446ab806241fa2eac4490099000e00185d48d07000c341469f82e21cfa34dc0d703451a4607a81a28d1f250c512885284eb09d42fd43ff87fe035c04f468b8d42001c5e343bb8136045c08e83ba8973195c25c466d8856170c35e466780723dd2310c6dd041208ba290cc8f0716361a257c08507ee14821f7c2451126091a194c92907bd05d610882130e5a05d2180c1f7045d078611181fc800f001c21b8469012f10e44d94007812e04a40fd866d0462078423380970df6117480081bd07de001c16a8f4301760d4443187bf0c9e305c40886bb103d07863368097025205f60fd834e812f05c4003c66d000e076c0be80970d6505f60de801f1e5a188204bc59f000e076c0ee866d0462119c0de801f01aa0b8422e81f70d5e04ac77289fd01e60fbc71a824506020ecc4a781e1065205f2003c00702de007c003809701260db41ab40078db2119c33686dd045e06f406b815f000e3a7c7fb84970d1e12bc34585b6895f19b423381bd01ae057c0038ff7003e199c2574007800e19b423384690dba08bc22e8eab0e16299c4eb40078cda119c23486dd045e057c22e8eab0d22001c1038cc30f01001e06b866d037a007c257841103f6001c443469188ce035c74f80d508ba126c1f28ff708ce19b423486dd0462150448f89d70d2209a46d783eb1b651a461c582690f1d1a3e11883988d1b218c1a8468b822e07f2342c2a1136519b6234866ba14626ca1f7d0331e860f7212dcfc100a63ba2011c25b04b2008a007c00f07dd199e007873c849b003c1264665801e1dd2331c00f0fd5195e00787ac8b6f003c2db4655801e27e2328c00f128d1836007898284eb003c13a45e9801e1e522f3c00f12e1176e00789548567003c15945d9801e1c622e4c00f0ca10af600782bc8177003c05d42b7801e0ada1cac00f0729020600780808b6b003c33145b1801e280a2d1c00f1535168600786648b33003c3b14565801e2a8a2a4c00f15c1143e00786fe8a03003c52944ff801e27da26ec00f0d71074e00781d2898b003c3fc44ab801e1c02243c00f09fd120600786f688fb003c392447b801e1b9a224c00f0da9109e00786da87ff003c362431b801e0c6a003c00f000d0fee00785a087e3003c2cc43e9801e121a1f3c00f0901046e007811a87bb003c23e43bd801e11ea1ddc00f084d0e6600783fa8723003c1f8435d801e19b218ac00f07d10bee00783e685d3003c17d42af801e0aba0d3c00f034d02f600780bc85cf014c3a542cf801e3fcc1ff42cd8cce3cca15ac0131d2d0ac60f9829e84c3003c5e380a30ee9) (ReplayFast.packedGroup 6 0x189c12880a910c11146234876a878b04240a04373833e050219cc26504c633c2166c5a90fcd082649683c9041108c64708c68817f005c06b80bf0462119c16683c9067202fc14c889a8673119c4bd42cd817e1fcc14c87ba85070f044454231817e25fc05f8299113d032e1e48898802f032c00b80d7043b419413c813d878e013e4be82991139005e00b813d03e60a4406e804f1e82086e797854b05c5013e0658fa9009e082641f897c809f013c14983c71255013e1e38968802f04f40f980cb0522012402081db002e089c16b80dd009e1a7410486c508ea10dc3c68e4b0716275a104c84108e5013e148804f01ea082400980110baa028c11882910bea08742374209852204ac0e08474802f04f40658291009201040ed821b01ba005c10482150e4d082611786bd06721da455986f70599005e10d813d03e6032c148804103b6005c1418f410dee16742d2854b0a5e0ce410480c910a50ce611786bd08010a0e7d48283078e25f2141c3c7107d086e09e81f301960a4402081db002e16bc06e89010436263435e862109d207fc52d896914e63ea42dd8efb0c3218cc16982f0827b032c09e82830672114414180cb04f10ce60658faa85070a4409e833906e6076c0fe804900820f1436e86bd0d820d441a58cc3023e0ea43ad828310f10f1645a813d06e60ce414880cb0462012402081db00b608bc22d8eab19850dce065804103b60ce406e83c508ba1ce41b9804900821ce436e8cc286730ce42428f3d01ae11d2242c339027a032c79e8231846226ca228c23113190ce6113813d0196012402081db05b603747d58231131a098c59c42bd8d6a283209ec29103b6012415e829103b607f480080cb0092215c443869c81970a440ed8011019604f40fe81eb0672170c26a433983b6012414880cb027a0af63e488b4834b150c281413d89d622d422884390aa6155c06580490082004c06e81a5017e117426284871985032e22882910082076c00980110a8e032c0f984e709d6155c3388bf7053e28c40ce843f1e7a037405f845d098a121c1178a8901fa0af2065c2910a8e157c14881db03fa07a4228841d00920104008859b0b7e170c242849f01ba22d436e834b097a0ce40658cc31e7a04f40b383a9092a1af2065c0dd10fa3c9c02081db002e005400882cb0f02399c31080ca893f10ec45a448588a222d4242843b0fda25dc1e3887c892b21e414188d8890313ac1a8447da14622d2228c2910d9622d44f281cfa14603720d2c661034a073a222c845053222fa221c5c30da1106e1288c8c8517169437e85010515103e81f850e87cf0c241a343e58dbe27841fb8d3a834f045c08e81a687a7007c3b843bd8db22c8c619802d1925006e009801b0bde15e219cc339085e0cf21d6c54709a504de09b8445006d0e7e07480ae859f0b3c1f2439588ce3a7a1bac1311f2d0dce75586bc862b0ebc3b880b70ead0bfe284867c85ef0d8c4464229808e04a20b4c403206611447ec84a302d23f5c02c84490b4106be3ab871e8033020402d801917a60f1c3d587e7052e1f5a02dc05b0b1208a40d78739010108a6040805b017e16242ee81f90cf5016e28f821500b61bdc2c480810b0a1604297822904460eb417b9047116a11a400c83d90bd50bde53688b480b7147c2c4805b04fb13ac2ee412d9f6e26ba080c0dd0d9e0502040c12d0b12001430786dd04fa0bdc22380190dba0bdc7ee82290c86088c13e812d0b120014307851f0a36145c2c2858108b6123c221837520320204240801b08f2040441b42f784fa055436e8019025a1624002860f042a3f743ff89af12ba23242dd8089157e1d9429a894084ff0ee43fb427d8dba147c13e8a51116909f611482150b121b7400c851f0a2e3f743218a271e0e22d428b851f144e146c2c480050b0a160422d81c1085a40640408a4508fa03d41ee83b50e561d62133c447173a00da0d0c1bb060622ea096c6dd0b121e8428f8fdd0b0a160418a84b109da04b41f384f701420064114852b0c860eac513844901b904b62c28581062a12c42768589000a15841ca40e38b3a16942d68fbb077900de01b8c5880ab428c7e64037806e038c7088055218600dc09682291c2504b670180e31c2207e41c3897280ab038c70881f904ce04b402a8e02825b099c70980370426374c27980e31c2207e46c18031068207cc7038dc703b21a040968dbe80ab26fc4b9403783421b740d080e31c2232dc0f98dbf006e1a9c02a8e02834306846c18cb70012384a01bccb70342360c05380511c121b4c2a880368343038c0fc8e1081c7136c07182671c260d4429681a1196e00b4053838b040a382413ac38f1015068611082671c26136c0718351081e360c4b78a4f196e181c760849d0341038e1338e13081e09d46c1803112de293c65b86090c0e191c7608ef9093a380c0718e0884eb099c13a83790a2a288213ac275089a380a13ac2671c2619dc322820f0836374a133ced30dba103c0538223042a089c6c18dd31bf2055c2ad826706f21a62123c4c31d7a3d4424e41a19c9e38220b9c7790a9905a61a18baa82c324dc617414589d61baa01ec03f102900ee01e803b16f1040e06e8084818b15642e240c3848a2aa412440bd817a030c237848d091e11cc02284b91f02218c112804510ca026c03a82750c81030e05e80c302e6)) (q (ReplayFast.packedGroup 6 0x137228ac0631b26002465f429787262974101410780c6386c1c3851480c7145c6318221197e029c0fb8dfb00c604140839065010a3ecc0c080dd0166174403d829680c7145c6318221197e029c01680cf1c5a07b41078dc31bb201440318ef48a2f386c0f68c631b861a9c1108cbe8a2b2f9c6c943a587460e9486e8e208a27364c7168cbf0012318a288c5110927124c5984181809206020bbc5c102ed07be2e981ef096a296a130c5ef04c106ae0d581b7116d142625181e9123d0a5e3ee87f3052e1eea280cc53074a315227ac3e10e5d135e82383e10045134e15084d709d6134a26bc4d30876158a269c4d30ac6134c25980b10251134e21984d3062e18ac86080111fd60e3c544805489a710cc02a84d70c56173426983b5071e062226bc0b12152125c1c785cd215d134e1d990af116618aa264c81f0f3d130e3948084896f1d7c1fa89c888a7114c35c8d9a89631b3c04244ad85ba05ec042446d85ae22ba1adc68f10a6250c555835a884b03440cf4357935210944cc433d8a8e3f1203ac39d0efa05bc24b8475001f05bc1cb8edb0a323ff403a89c5001e12dc19e424b80920d5a106c20d1372092a1f6c70d06f205341f682e102810fb623683ed196911b61c583ed1c1d114e1fa83f719c9078619f81e0886300dc1fb8140882334341fa864e881309ac1348c10827b04f483241358842208a04ac09502690ffe29383b28733034480f403b807633921bfc9ab12ba25046a388c886db09dc61742ef81ba047c174400f838210b400742d188760dd2154c43f006d08ee20487e4835b03744f98140826304c414c81ad05a6039c11d82a905de16342c787a305a10dae02c8f1886bb356c61b86e51b610d5e02c8e8481b3172c02c80d883c3100c0f043558eaa258219bc4b3068242b219ac5bf09c61d1a18fc5bf0542171a167c0590df50b060e0842d1f9104b609687fe851b0164094425d8dba198a12ac9c3100a0f244e04251800e067a118ce8500b240ea106c4a7047e08320e1c11d0385086e02c835684130dfc2b541e58f0e279a0f0c335066e128c87941d3899210020d1c43107c5060605b8fb300b203820bbc0810b15008e011826304a1057e27a817682bb130c18f413b84ca31d206bc05914ad035606a800712f103560038059103a2562045c59504610086010808a80c33e6c7a04059803e035406b8059022e152404f815f1fbe05c414d81210542018400381bd07c20c040e9813b08d611847ef8301112a07dc2e282cf082a0e841a780b1213e126c3b0413b81ae035402c8117000e152400f86c28127086c146405980c201642a080590876001c00f825d1f99017e780839880b301640498007037a26cc4c08a11209e281420f880280b3016402f801f01aa035c0f38691013e04ae0038fb880bf024c4c0829312610166030800703fa083c10f805f01fa0162050c5e50f11016603081fd041e087c02c805f81aa3cbc0718f4080b301840fe822100b2083c10f8aaf195e0954651405980c207f40f0814b00b2218c107821f06f22abc02f80a11b9e09546e540a189ee0954622802d0301017e6f382551bf901660de80610126016402f834b0275016604981bd00b2017e82789b280b301640ae80d7037a03d426b801f00be15b41cc40598276024c03080d7000e07f40f082210b8a016408c80a1041e007c1b681951dda1a32050c0f501e6046411080d7037a007c38b905307f6134c107821f095a12c42294059800e06f400f812b01420cfc2a4805908223f1c13d415d81aa035c00f805f02ba3cd209dc007087a427c85b813a82bb027c34d40938126057403081e10d3e3d020aec0931ce2068c0f6815c8347035406b8007003e222421e81e70ada179c1ff8f6d03c9024e06a80d7000e007c04981a3087a082416083ff1f990b0621e801f0ada03fc7e64209800e10f40af9001023206f400f8399092e1284251887f08c63c7a0d1c093000e06f4772909f02771a7401b409380c2024c09d81fd02bb15ec08c86dd05b61af42f380570e3904ee0498119000e07b4050846b04f5024e030807b06a1018609d81bd03f6413c03086af01ae27f40fc90b7000e13ac04981a302ba3e5438d82d5040e0b020d1c0fd006d05764c48209004a029c0b0413586ca0e8207ec2091f51018608c813b03e60184050c0d501ae007c04f8135034501860b8813b09d6046418b843103f205740f9834309d2139400381bd01421af42e280fd0b6e179c2d18061032e0d541068f5910f21874805415d800e1aa209dc0d501ae001c00f813b013e3f3209dc0a10276035c00381bd0892069c1ae89fd09563f3456883b106d611b209dc1950276057400381bd03f607cc0fc812b111214a227dc387134513de6dd8dfb189e141c6fe437585421b2a0e7c467039d0b461688374834b13340d2427d853a09f227ac25f143113b612f853089b700fc35544d585361bda160cfbb027614dc1604005800a1e6a047c5ad011d134e17d8574899f00b437244c184c61d3a25cc03308fd02960d580a489630014317449f8082195a128c25104ca337a24ac14104da3612244c8ad1b0d106e24488b4804b0094131841a890b352c2968d48833f067c441445184f20dce2d780dd06e5067e22885af01ba067c242808505a62182242c48505ae2162242c76b08b621ec2d78b7f0b5e) (ReplayFast.packedGroup 6 0xf840f4831f049209142998289026e1b747e2805f0dda08541cd8379044e033c0cb818b1e020d6c42b88e680bf04dc14481e9063e092425183e102ee070402f41378dba07a418f83e104920a240f98563048a100409b8f010737126c251839a88030a240f4900101dd0a260f484790dba14141f081e9063e0924251849b08020854122822708f21b7432585330512065420b819a880307a418f82490a66128c1f0840082ef07a418f82490a6e0f842998fc510ae11941f086ed044e05da200c6dd1f8a10040fe447983d20c7c12482450936128c1f08f01073708541138288826f215c09b431f8dba005485d80b703d2290212ec26504c633b20f4c6dd07c211e4314847f0736097437581e9063e0064376431f863e26ca23fc3e108f209740fe439b88f2119c1f08459073614e4314847e84bb0f8419e825d08020f8426684d508ce0e6c362847f81ba34da23cc2d907c2147423f81f30ce22fdc0ca818d033a12ac258856108f112c616c851d07d911fe1f08563025911e61da8fcc88ef29e43f3441384c6099467243ed8c723f3214ac41305320a543ea42cd801e36220e8c1d105990f3e1f68cb880cb029c0328669079d112e8098cc281db0894234801d01d90d5642980a4810b034c042403d836e1f1201dc03d09b600ea13fc35504fe2582076c3d90149007e00f80ec83df007c0f7420d803e0832010c01f0041111e00f886685ff007c17f4315803e0c5217bc01f05ed109e00f8476835f007c0d740d7803e035a014c01f0051032600f80c88287007c0a1432b803e0caa147c01f051d100e00f872087fb007c4a243d5803e1dea04fc01f013d0cc600f83308797007c27e43a5803e1dfa1c9c01f14b50c8600f832086f7007c4464357803e1d2218dc01f06350c7e00f85b885f3007c2b642f5803e3cea179c01f08f10b8600f83ca8553007c17942978a5a131a149c26d191d066e0cd82a884df06047304135826a1ee2104cc830716353a0f0cc0f071631ca0e8c09114f20f24149892081f3011c118403f81f200fc62f800103c209bc632403f83a2000414b803f18620824110838b181109be1c3803f186208841374297807e30c407c80010a5a088c632426f981200e432e84f3041e310a104c1ed041e30fc0ae8c4283c300fc1118c3081f300fc0fc8c30807f00fc13180f8835709b404240f983f6313a01fc001007e03e40678c6504260c7460440f998be06ac07c8c648357317c1c38be6807f000462181ab18be00fc07c8c650a5a13cc23f40f997ce0f84627838906f63024630839701f107460678c6483930e1c32e41b985ea185c33341ab84da09640428181188d041e29686070a1a181207cc1d70d4903de12c8de681db035c0aa40db847241b205ec1b9036206ac4ac800710bd029606e84b0812326c44ad80a508d202f44398091053206b205ec9af214602964d789a9014a02f44ad89b11006107c18f899c817b02941ab8872814b0294439829912b5029605e89a9118e1ff40dc89af0122256c2de88b51f9a036c79382f1083a107c31d899d0bfa03dc05286af05263e8c49189a50f0a39dc0ef88fd0a4603b206dc95b05a6231a05eca1b13610246148809106ae26bc15088728123256c1488091118e02a44d2845b1361024623489b0810f0f4422540798b6e3d642d9842680eb1bc4223407389ee32ba031c52d09f5014e3e083c9118d003e031800f00a636446188075000212cc86180b100e62a740428337021201e203ac091001e42a42968075001e014c618839d071e324454e8d8d0a0e1c3c6aa87df1b1501d60078053186201d40438085009242a405880b909363c442068aa509be134c1ce8a9d0ffd021e02983f71b2101e626987aa80eb362c03c8075000101e6039800f218501d6618814d1b1a01d41ce8c91153a14b43874075801e014c6c890a907ee0212007c00f00f200040298d9118622a7429680751af6043442184e080eb01e4000800f192230c42838086801f01e42858053069e0e7405e82e102de01d424b800f0ae23eaa05ec0010123014c6c88c31010a19043a2808783e2355203cc3410de601ce0298d9118623244039814d07d6363a039cd8b04123632029c053192201c61ce80bc80a7014c031c0cf1b29014e0298c31010e2a740318d8b067e01c2031c08700a60004618852d153a018a038c0010a5a1ff2029cfed07360e3c18b80851862021c02983f31b1d014e6ca8d8d09e232440298c13074607841ea405380a632446c68071005a196432d864d00e602b46b883e307fa100c6c58fdb000207cc0fd86c480a701440298d550c2a362a039cd8d05f2173c0e481cd1aaa35c430a83e31b160ff47ed81f30001018e0168090805f12ec058400180c6364c0008e2d019e386c0178be706f6388c1cb803187f20212017c0011c5a033c70d80631b2616ac65f400198c61454000806318c6370c02881071b2600c40ec86090bc201cc1c98203017a05bc715802f010901ce06d80631b260004631803103b2181c7608e231d9a180c7508dc310420f045ae82131bb1000663185150426018c6c98c63006207643038ec10c1217843018515020e37647508c6303e237ec03c8e2301b601cc5ae8ecd04de0f041d28e2100020cfc0868e2a80f307c46fd804518c601e41c98203052e02f471589191c4240040e883a901f2)))) (q (q (q (ReplayFast.packedGroup 6 0x37422d80f5065214e41f48655002a12cc0b2834f081a11ec2fd40f581da002c2348a5101ba03d47518857054610c207ac00b08d2294406e80ed027a10c407a8133826a0f1c3d3889c81eb002c52880ed05460074431846901ba1e64327828108f503b600e800b01ea03b42b140f588d208040058a5101ba116c02d85c103f615142f984ff03e203d44f9820907d6204c4088c21099e320207ac0dd01ea0f1c33a820881eb03741f58485078e19d2076c4eb1fd50076234805b0016294400e80f501da11a42e0805b0016294400e80f506a20d24265822509d20f5a07ac0dd0bf20f941fa83f7071631f200ec00b08d2294406e845b00b60f9469b8539003a120419284b703f2104200ec279131a2ad41b9400b8266016c23480f50592002c431807103123fb422d8297012210a4234801d052e28045058951113a238c0d4836e852f03741e382970cea309c67890511a7d002e23482c901ba03d4099805b08b6002c11082b30a72225a159c46900b604cc07a82c901ba116c00582210b820acc76589e9044a0b6e13484c28567128424c822507ad002e159842900150b2607a81330b821acc00540f581ea11a485180dd00b6116c215813304020aca07ac4692146037402d845b085610d407a89950652024436784848567330c247823708960f742538a44846f1ba41c4838b12a508061128018826708dc099843508d2027422d841d00b61144148819f08d216bc0448179124a0b2c5f085bb13a504ce234809d08b616bc4c38133040108de2e090a30d66263202dc58900b505e60cf85af019a022422b89d3101a25340bc420584ca33ba0a1c1430591077e0b982990bad072e6ac8d5f169635720e3c7931b3d06c61368d388227071c0e58d6c813b11942124003840a26b4001866b10ed000e001829912bd000e4d98113083a08144d6800313ca232a001c0911002257c47f81df13660a7449380e70dde18cc0d882df013a000c10282b31359077e10289ad15ce2b8c46588010122257c37786330c320b7c0d88205135a11644d3813311fe027411b800303be039c074892717ee2682159c133134e11641e3898e82270acc048895f0b76034408942b392be200404886ef0c7617f431b85f1040a26b454f80a7131e0acc1658b6908ce232a159ca9f131e041410289ad08ce0d52102c20510010a1e068829908420e7a040c9bd077220ca02dc6dd0052020400c805b0d3900ce1c38033092612e213ac3990cea091e1e489f280a7014c4624219987214b461d4205879202420e6c2e1050d02e61e980b90629023681e808c83930e3c19041b9842233720dac11f0092143a0b4c85d007d03ae64b8c89048e327a067c38b12663bd203ec07d1275020e1e582f4807309b40a04035806a00e46288049010608c40b040838072314401a804909760884226831918aa301c01c8c51019e31741028c5b1d0e0d042804035828200e462880830daa03ac603803918a2033c62e803505d903ae62a814d07e6315a041c2210da900e601c8c5d010200a401c86dd18b900e60da81c917460fd401b81c9060a301c01c8c5509e228ac62981690dc2316c62281cd037209d451e4039860a072407581ed008e00e428582190172020a075c305056630ba041c0830e86113c07f80ea83930c140a083f918a100e66038c4109e6314401c82db0392316a176c21f007d0b6e0fc836c8567301c13b8c5084eb314460381ed06d908162968863071e315424e86971d1a07b45658c3c805b00b4053838b0a0e14b410282751b79080604485af01221fd41c181798b761d02088d0a300162632044c96912ca255c21a89e5086a13ac2b184eb054e428c06e8a4702f210d42e18291040211cc256855d0a7a1fcc460886b12ea0224088842107a2320c69b8203061d080627582a7214603745238179086a1b742e180190402116c3ae82250be60f7c69b886305660b5c30642b3830a0e2c15942a789d60a9a0bcd0a30dba16bc069843501ba067c0bc89630842353c4b384eb0a5a35320bcc17910110b6617582c48573327463a8c030e8a3222159cc7704b231d207ac4b301e90a5617683c905290abe16d8019803207dc14e83e10ca217ec157816f003207dc1f082a10bde1b242b9856f1ed10abe00c83e1053a1cfc27189dd0ca207dc10d4019866a05dc36e90a3003103d6232831080c303d4030428b831e103a0a2c29d0289048e09186e285130f8418041e98b3607a20ddc4d9037502f60db80bc803f0b6c00f4021802a00820d0c4990341016e1f0805a84ff05bc1dd424d80b22872124c059093d08ce27a8d7881030f84040422782ee1ab2102c38b0409086e36d8e60842b0b2c34741e98b4e0a2a0ddc24d101d05864f68160835f03e419741a1894e0bda0c5c1bd00b23d0c1ac846107ba062c2698d368317062c23589b2831707ec150846b000e17140de846100b23d0c1ac83dd08d6086c35f80f301ea03c41a7835106120e3c1858331056606bc119872320a60abc15c8efe82ef0b6428f8136807b0c0c0dd803d034104de36e8028814b0f8c413402980be26cc0148853156e10e411380a4805326cc048802920b226b2014c17700be0f8423385c3085610e40df87690dda117409b8029088616d485741778dba265c28f86dd04fe024200cc3e1003104de2a984c480bf088c1f0872f0446) (ReplayFast.packedGroup 6 0x5bc233845d05123aac66189d6807b001401e80dd02ce024c2a482e908160174220829d007a037400280930a92102c220816f02ce199402380e5003e107406380bf055e05dc65c80350e0e029c02d882f0fe6078c0c84093812600f406e816f0bde007c00280c7127605dc20e83a9064e0e8466180ae812700f406e8005087e102c2a4801f02de024c1d48fcc812705dc53b403d812600f40bb801f000a02e403ec07d074102e609082210081024e45a843b1f5500f608f805902ee007c22485d9025e024c2378885028e00f405c84051986259422b8efd083617dc4e686350d6902e601e8177083a10ec2028cc312ca115c77e8f270bee18d415e4093823e01642ec8449072205dc00f83a108aa11c404b807f823e01642ec8449072217241778119024208bc10d82bb00fe024c17184a509360522057c441055e028e0cf896512d60a640c880e904a9009e1108f8b0081007e002818100920cfc0c4841d018e090400f8291024208ec7c585ef051e119c53e84771006248423580e7015d007e002833f030209041b8831703f90016013801f000a03740ee804702ce0c6405c8260803f028c002802703ee07e410f81ed041e088c0718f9d01ba007c1a58091042a141472f40e3800a17fc01340a381f2009a046d095005e03ec64e8c8b205e3252017c0a7011a43ba014c3851855009e01380051e79009e0518e61030202dc0028029026e056c0f9802f0186084c11880bf004d02be23b8a7d100602bc5074027806a07cc65c870711ce09a405380271af9030e51980c301c6281a0adc0a31cc207f42848181016e001409b84bd02b6108c7c18149045d056e0518e61030204dc25e81fd0a1202dc0ad822f046205260088013041a07aa051c02f03e20014051800b0032118c33982a281470f84017816f045e028c0028fb3016a060402481670e7609843b68591075d028e0fd834b0005023e1f08ed9059a32443088d94805f001406e4029803e037200bc177001600a2002c01706f2023c0028059005e1a8415a843b086e1b7408c8121020a18b40fe84e9008206a4049865f0892028c11381a105ae0e4c07e80350e0e239c0538269105635f200bc005005e0d2c0178437000a07e413d83a304921b740908105083a02c41188017006a32e4383896510060f32058c0f703520e24012409785ae117c0a4408f805e0d7c002c059005e00140da81210302023c1d7843b086e015e1c78faa800b00bc0c18197030201c41a2843b086e1b7409080591e5e015c24b84a306ee09cc382800509a203f40394057824200bc0c18197068a10dc02c805703fa00bc36e805910c6087c432891d0369015e06c81fd10c612ec0e48470805f048404b802f01620c5c0c084d30306125c73081fd032e0464090805900ae3acc0f482eb001610f204bc09703e6025c09080590d4207b40b6843902ee12f40d98179034a17740f54179839e0106112804102f1073e0bb82b505ba073c1178529016e142410641b38242025c0f6816d087205dc02c846d039e02dc1188e530365073e4348e608367197c224903f044e11f20b6c09703da016420e816d1366002c16b837e82db007402c81211cc202dc72982b5012e05dc25e822f13661cfc8428509041a192a04bc09702da048408c809303662acc48f8f410b3a16940e981cf05ae162a0e7c097136606ce0b681f90242046404980b700b210e414f842702ee394c48f846d0cbe3fcc22483ab044e330c156416d81f23e9a049c0931f29025e090809703fa0484797820f043e05b401a803f0d3a006410a416d80b2048410f820f020a073c21c8019042a1c440b681b308e9073e02c8121043e083c11182211e5e041434e81cf1e660f6438887090e9637da0e7c1211e5e1a7410f820f04460884082821502da1c44384874a812f07e4090810502c203dc0e7800b012d073e04887fb039d078681b83a90741073e5f390950e9506a60b08025115603da0c6c04901b20e3c1ea418380b2047c2ed4015887210ac00a84350b861a2c7ea87370abd00560c9843503ea15541f08291083a170c00580c7091e03740e7845d215200540cf808912d6064414e8fbe82f308c47304165820612520a6c2691519019e0338da8827b309c1368c3a8103203c040881a81ff029c10c40fb8f5e060407d40c1864e2b440d080ff01820d2c184830b05520cac1ed8742826b0f244e74133852a2152081c263040903de4dd84c113e903d613180f6815322d41138fcc813b0ce401c8d8680af015c0f5407d875201f2043c2db104d016e02d800b0f75016e3da87b90f5202743d980a90f4a1edc0b98a7d0f76006416586a31e4e18ec20e87b10c62016c0438150813b02743dd40ed8cea040a04ec7b700161ed422f809c81531ee415787ba813b0f0c0cf408786a6021a02dc183033a3b1a00ec00b1365006e2258236802b330c00d84868017119400e800b08d2294406e845b00b600542d78089013a067c05480ed003224940bc40a9900e0a6405440ed90c603b41f582cb01ea308429c8c1681eb029c0868f131ee60bf2076cc23044a029c641401581da002c00e85c1092206342348a5108b6016c00a85ad10ca03d420b82250266037424181e11592082207ac863065214e40a68419066e03740c28a6f044a0df41c5852d13e631fa00ac00b003a218c2e0846914a2)) (q (ReplayFast.packedGroup 6 0x209418e836080270f8452786bb19ae029c0838ca08023002413681d7182e29bc12c86bb19e50026008822500110046008818104d206aa004c0110302004c1f0801103e201040eb8e5103b21814746826d0012341c1368e8119f900260eb8819190a00246a840138022060401c4011802200c4009864b04d20792009c0a1046200ac009801f016e3f7c0fd83e10022075c14484bd041a12fc13481d7007e023c00040a1802200c413489e2806300440eb800504d200c449e401f83ae004405483f504d204e2008c0a1003e3e54002801103f60b5416b80dd0a820d444d9401f80220a6c79e80a0802302841088225002207cc3628005018e3e54152805f003e2f9c725838d0f19031e00881f301421b1405b81f3044a2c8c002805f03b218243238f3d00c20a9400f8e4b0cce1e32008c0a1000a0d44008401f84c60332008c0a1046200440eb81fd0a1207ac00f80c705ae26ca063c0a1000a1c0c0b880dd0c52427c1bf401f814200140eb80c70192192c00f8764819b3744702824f1961032627581f317ee0cf414f803d0335031e05080bb800a158a050c22500720f840508039017607ec0d886bb03e209b467c40bb84da3072050c1d7007607645f386090c8e02ec4b680a081770fe41c0403984c600e2050c9db0dd102661a78891064e3ee2006c0b10a4a0b940038059037a0b3c27c800d1f521fc42dd882d10461f6c75a853f0c6e18cc311868320563e3c2b480db0fc5003600683c901a9003630d80b1017a0a447d281ff037a0164003809905aa27fc80b800c813302c429285bb017a0a4412b86330c3219e431d867f1f4a07fc0fb81b7000e028435e8099078e04d2050c0bd000e07dc0de805909f2052c36e8225014202ec7a1841d09162842050ce51030a305c028882900d235842ef806f014102f60de805909f20dac06b862b049a087c05d8022816302c405e800b11ed02f605e80b10f9a0f2447a40bd91e602c6058800b017a2452058c0bd0162243205ec0bd0192031c1e487ce819302f406480cd11f6119c47c40cd817a228407280c701c606dc05e80cd20861ad431d85fd0c6e17c4069811502a605fc05390a3021e211a072c0bd11f5032606480e3817a1f3a066c00b11f502f606380bd0792038c1ba80e5019a006442640e5819a006448780c7050e033400c82a7120d038e06380bd086a10ec21780e310920a1c48240e38792031a066c0cd017b038c05e87d2819b038c06680bd8dba002c13e82d1055e11b44748849114604c405e40cd818e16ec16590b50c66189431d85fd01c6243c2e18435028a23ac07280c9114e240c22c86b3121221340668a4a81cb0b2c16a845d017a3e6448440e3818e0f243e982af05a21ef430f805a81930f1c063c0c91096031c48840c99226002c485861f01620abc45240c785a2024205ec0bd001623c205ec8ef0f960f2447640b181621f4205cc037000a0502058c3c91221020e193834703420f9c185808281532524049c0050c81022e25781f704d21322040c41304c60e3409d405580ba0ac402e90a300aa0e8c23e81f900be1abc0828041044a15841d083b506c6132c273831b012220040e883c90101017678086af051a04a402e8ab3011612d40f783ed123e002c4e2859b042d022e02e8ab3020a010411280b1051a04a4171891f05ae18a4054405d89d201041a484cb00be1abc146812900ba3cdc58589c503821c5c078859f07660e5c2e4844f1c96022c3c580090f19020601a8cb9079a1c1a02ec2250102010402e805f043e07cc1c980fd006a32e438380a71019020602083491f720174064805f051a04141bc82250742089c1d3858705f607e40d4405d8d5e0a347dc83ff06d20d8c2374041896601741a0834503f613ac0f980410d5e04a404980811f7203f41ab84a7072501fe185838f0805010602e84eb03e60104112821f03f60d141a08f3d00fd020602e8041043e07ec25981f3044a08441a286dd068200dc01a83cf010202e46b190950b2e361a05cc0a70012055c6ea408180920104112821f03f608c4012407f8daa01fc040805b014e02bc1498140815f013c42b8263078209c464486531929024e14682b507f901060fd805d068a07e43208e61016e01043578fb2808307ec0fc8e610c82017436e8041146612cc0f983410126082c10380af072614a2057c5ef0c81024e05b8049088e037a020c22103f60104320407d8506227a02ec1fb0122237c02e8129012602bc040885f0b76016c05e844d0c820b2c17886370c46008c11c807d14fa19b419e886f109e14147c740af91be113436a409380fa017446f81fb025200f401b4081821a0f1203ec44d03f6237c02e807d00ff097401b407d889a237c011805d066e03bc094901480bb07ec46f81f90c82084400b809d0daa01c40f9805d04c6099466d81b904a631d202ec071028209b46a98c8f04a6358a023c0190b7e0b5c1f8403d89d607ec0488505067a009e23b829900b60f24438401f84c61e2a00ac9bd01010016023803d0d1600140578015043e3cf42168834802b00f40058005002a04dc00f809300ba119c06e802700fa01fa049c047007a002c09b801f06f20c8c04940af808e00f40058005002a04dc00f84371e7a0374233816f00ba024e393825f1971017600589d6808f00f40058005002a04dc00f8f8b0326) (ReplayFast.packedGroup 6 0x3c0028013000e003459c834b03e2019c212846708d60e840628461077e14ec2b28826801b0024003800f000a3944009814b067e07c400a837908d60c241858467003e0efc006838f06f60ec41e9818f033a090c03c8077011a00bc014401f888203041df40158026003c03d8015086a06ea00acfab0012001c1518271001e07c419f80051ca2004c0a581bf13fe007c00a83a30eda0144017883101a22b0c6088cf1019e31d2017c0090a5a08640178d5e803f016c12883c711390036002801f0bf5001e00780051ca2017c004800f000a3944082833f03e2001c1bc843b002606f40a58031034205d4046800d005304f401489ee806310ec0954007801e0014728805f001e004c08280051ca20cfc0f8807b0062001c02182d505360fba018ca6f182e06142968068801f004c007816f044a07dc10985fb152a022a015c0091b623e146ad400f86a2004c0fb803108ce0c2c0c581f100b200ac81d800906162f1c17c846b08ce1d7479e800f02c60b141a64031801207dc009806303e20d3c01880492076037c059806d00b23cf4007801902c60ccc1a6406d93ca417c2ce84a8806301b41158e5101c600c431e808f0dea016a036c9e508ba0a8c116800908ba0ca426440638026001c2698faa807f00246198d9d1aae071c1894013807e07dc00981f100da0894004800500e200ec03e827519b633c4677806319c901f600285fb08520f8c043406d802600fc035c225000a07dc03885fb0346021a028c0091aba194c6d1403f83ee07c40098005007e394402840678012336c6788cef18ea33947c28666807f002400980051ca200fc0f8833f001e053420480670a5a01a40688cdb0a0e31d2034c009212a01a450a85e30d26072a033c009067500fe0fb803f00260014728805f83e2014602880c8807f002410881f7002600140f8833f00be00fc13a8c1119e231d40568cdc807f07c401f821103ee004c03b805f000a002c21a80670012284c068893e80cf002c40b82dd047e08f40338123091a17a415b809f061a0bca033c07d00b5017e00981f7007e0cfc10881f1020a10dc14d80772072046c0358009000a394416b824507de02ac787837907460e3c02f8c3b1abe019c6b6405f80123a6404d9027192900fe0fb8013007e08440028e51008b00240228d60807f004c0fb81f1003f084400480051ac2061460b88750142033a009c03f002609fc1ce8ab480272ad4004801f007e07dc02480d9001e037411880e1023a134c05a805f00163c54399850f02a2004c0b1405f809208c406e817b05b2061c2cd86b308e1007e55a803f01ba00fc024805f0016070c08284d30b061a841c8817d00da007c1c7821100120de40fb803f056a017c0f8828b0746020c03b80eb0012002c04d8c3b1b66029c4c4409b801214b47438065186901de00480cd1b6901b606c818d00da09ea02fc03f01ba00fc02f818106a1017e55a82dd042215f401f8471004b0124012403f807e2ad2022cd0d030a13bc43a403f801207dc02f800f0f32031c0158213008a0e7404d803f0016006404c403f80ee29340bd8783058e06644f8402b801207dc02f800f08121e6406381f101c600fc015405f818e07dc0f882250422394406d80e300be0164018805b02e617cc11a808f0c79038e00482b91935036e0048e51001600c415c805f00b6023c44f405f8012394401882b900be036c09e8c29043230ac1c5815c81b7002449c8db0806300240188c9a818f39540fb80c70bf6192c04540c78012089410880c7001229bc0c28c171ac221d429680ce818f192c264405180122ce4063402f80120144038833f193e3694053802f099e0ee412d40d58a5a0002066c009193a30e46ae82531ad500ce2968032818f031c0668009193a30e43538d5c8193002406440cd8a5a1442064cc9f1876357c3538d9e818f00246198d571b3a141c64940a18012394419f8219018e327c67881131ada08cc6d2808f0141031e004852d193a002461c8d6b015b42542cb40a1815a19ba044c089101a3e944e9408f801203fa02cc00900b1017e004803f021231d202cc0991ab636c46d98c370a0e326a01fc00912720424678850719b500e6004805b01fe2272018c009125e0d72015c0a700b500960e086d70921007e239800b08dd00461d28365038900260088031002200ac00f800500be089400481d7004a03d413b80f680570104008802b0012098c3b9402b802200ac018c1d700123982015c0110012075c0b08011044a075c00484d7004a25bc07a401f802200e2009c41f0e61004613481f103f600240eb801304d20f840fd81f10012075c00f83e103f6004401581f11e7a0f8401580051646076430486470062041401f83f507c200240a7403187c200240eb87350df237c4018838d02b21aec6e4403f8012216c5f38829129500c600481d70e6a19dc6f8402b801209b40eb81851a1a096413b8c76802309a40f881fb0012075c0088013844a05a40098000802309a41f081fb03e200240eb8011003f144c0b480138d760d9a008c1fb03e2004479e821103f607c400880050092002408e80590026210416b84710d16050c2cd84908027004402c811d020a0364002804905ba002c2c185db0a1e004c854846f00da0d3a009c3e100120de40098259195637d435b8dcc80270f8400481d70026))) (q (q (ReplayFast.packedGroup 6 0x4600680070ac50036003841d01520024003822504220034099802b00620084037801100820aac019401182ee0092006c211044a00140bb8007001e004402084e703e600340268671055a0eb40ca8eed1f9900460038009001e01d40014009801200442198005000e134c00e4011801e002400880138032000a008c009000e003c02a854080130024020800f000e006c0028f01020a005c314811100221a741bc8012802f002400781f31566001c00d8005002e0cb44a48bf7213d005e00d800f0012001400380548013006c002800f002e001c00f86290011007e007812c8037003c09680070c56003c0e08a6d0046049438d80f3106d00460e08b0b09550026048869d0011001e1f081fb000d003e00f801b0022003c36e802d03f239840f980b70052084c0618f828053007c007801109d61b74020801b005a07e4054802910ae398405b84e909ca08bc2f7820c805b003c00d801103f2190200fc00f03f2004400d800f01263c043208e61016e13a40f9801f00c23dfc1c9401f8022398400780930082192c01d401b803e3cf400d402987ea00ca00fc00f0036001400884eb00b9005601a803300621a9c00a401b843e003c00884eb00821b7404e86d5042208940f9801b0102104c00f906500860d0c05380ae803f0414094874b068600e200dc035006600842ad8030802307ec007c00f00221b7400380ba801f007c10780110dba003c003802d00361b1c7dd401b80221b7400d801f044200b40148435001e1afc00c800703da1e14099814101a200ba016c01f041e004436e800f0032006c01680110dba00a2016c435005a405c238402d82f612b40768247073100a60038562803f004436e800701761b74003800f0c81006e16880118dba001c00780110052007c0168221041e215c02781dd03b607b483284030196077442b8bf703b6088436e81bf076e119c18c81c5039a09e407c801a805b00a400f86dd000e0044007885720ca013c01680cb037e0edc3208e61017e0752016c1e703f9007e36e8007002200a4007802d044200dc20e801f017100de003803706a212ec0258395013100be2f68000805b1b74003800f01261b74003800f005e004401480370132119c016816f09d900b636e80070052003c117845d03fe02c4755803f011100a636e8011001e001c0228221041e00a442b844503ba07b410e802d000a097c042402d80fe0d42014c04504421b740088007001e07b403980dd04d60502000c035000200a4657802d1bf9011636e8011001e001c022821d01260d441858422808b06b4004c0090911010e0048452807f0024142403b80121e2a01cc009212900ce0048d7c80630024647402f801235ea015c009185d00860048d62802b00246a94011801e001c0088015086e008400281ed005603f42fa825f098500ae010801103da077400a80070442083c21b886300fe03f2010c007001e024c00ac351000e004400a81ed025208a414682b504620ff40e680fc802b003c003826f025100460078007002a00140108010805300d43848df7117a1d2a010c007083a02e40388093003f07b41358072802b0d440038f010d5e04a400780d7020a0054107822103da01cc0d782be802b002406c8007006a003c6bd81fd069e122409388b1074600541098203145a0b1a00ac0091b0e323c29080648023057c0d186b0801f087c00780070022001400a85030b5a151c0238022802b001c007822504220044012800b005200143158025005e002c7dc80570d99004600780070422089400585630056001c0078211044a0d440fe81290ac6002c02480d9069e0b0c0938fab061208c400882fe801f087c0048007044a08440078015083a001421d8435085e007c02681fd0f922ce41a5813f0a9e079c0108227012a0e8417c816b075215fa010c4250145007e21a843b000e0cfc01281df0b9a0ebc1c781ba802b001c2b1800f84220894003801f0042003c0028015005f059436a809d0066104a007c005000e00947dc8103001e18ac05e86cd071e11d2010c351003e08441128007004200ae0128029809e032c8324025801200d46c38d63191e22b40674021803e001c094828d049621a200fc211044a001c00f8005086e10a40b2801d001f001404e833f001e14b4027401f844a001c16186291e7a0024085809d113a00e448b401d801202940114015801200d46c28d87006635f2009c009006a35fc1738d7c801f00246c285211101001e00780071436000a007c00f01ba0024003809103ee003c3678012801f07dc003800f002a014c00e82d308ed0076004809101aa365200ac00b0d09003e1508007001e045c112800503ee00541de801d001a07c44d988b5003e427c010811d11ae160c1fd81e10722025c0d34021882a3e44010859d0b5a117c1f4401f8012366c0158306802b001c0078049046204b4002800b05ba0844012400f802a003c00381f703e2089403380d300a500560fb800f00760b04112821100120294022400f8012003c003809103ee014c069801399e214b4677400f800e002c26989b2801b002459c40078012003c003800d03ee01c40028013002a10bc0528a6f182e06140198d0c802b00240388005080e209a009c009001e001c0f881f700e2001440b8271044a084c01f85fb152a223a006c00700d6003a003c1f70012) (ReplayFast.packedGroup 2 0x2e00480070006003c0ed81dd03da083c110822300161a742018393116a0d8c7e6400b801e0a7c0e840038012001c007800b000605540804003801e000a005c0910a0a1ce401381f90885002600780090016000a004c009000e003c006873904cd00360078013044a00340048007002201040f9803d0029)) (q (ReplayFast.packedGroup 1 0x7e4001810501ae002c000885307b23f0c78080051e45002e004821f000e000c06b81db001e002c006869d14da0014314400d838210e409482b513f9) (ReplayFast.packedGroup 0 0x2410782210446087c003800f03da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25937 : (runProg 6 (evenMask 217) (s25937,get4 s25937 0) p25937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h40 h42 h58 h68 h84 h86 h88 h90 h104 h106 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u57 := (R u58 (R u42 (R u26 Z2975 26) 42) 58)
  have u60 := (R u58 (R u42 (R u26 Z2981 26) 42) 58)
  have u62 := (R u58 (R u42 (R u26 Z2984 26) 42) 58)
  have u50 := (R u58 (R u42 (R u26 Z2985 26) 42) 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4867 u36 36) u62 62) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,(R (R Z5860 u60 60) u120 120),Z1037,Z1037⟩,⟨Z2212,(R Z6713 u68 68),Z2212,Z2212⟩,⟨Z3465,Z7646,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z238 65),(R Z5027 u60 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,Z6059,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6895,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3763⟩,⟨⟨(R u79 Z557 79),(R (R Z5479 u60 60) u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6196,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z7070,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z4154⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5752 u60 60) u62 62) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,Z6482,Z1930,Z1930⟩,⟨(R u110 Z3211 110),Z7230,(R u110 Z3211 110),(R u110 Z3211 110)⟩,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4891 u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5947,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u42 Z2246 42),(R Z6742 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3572,Z7702,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5092 u36 36) u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 Z1440 84),Z6090,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2530 113),Z6930,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3830⟩,⟨⟨Z607,(R Z5613 u36 36),Z607,Z607⟩,⟨(R Z1787 u36 36),Z6228,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2800 u120 120),Z7115,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z4454⟩,⟨⟨(R u79 Z753 79),(R (R Z5778 u36 36) u62 62),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1973 u104 104),Z6527,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3251 127),Z7259,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4730 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4917,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1277,(R Z5992 u68 68),Z1277,Z1277⟩,⟨(R Z2291 u106 106),(R Z6781 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3632,Z7784,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5147 u62 62) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z6128,Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6990,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z657 79),(R (R Z5670 u36 36) u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1847,Z6339,Z1847,Z1847⟩,⟨(R u127 Z3045 127),Z7146,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4530 u96 96)⟩,⟨⟨(R u79 Z791 79),Z5803,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z2040 40),Z6570,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3293 127),Z7344,(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R (R Z4758 u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5003 u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 Z1302 26),(R Z6023 u68 68),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u110 Z2383 110),(R Z6831 u68 68),(R u110 Z2383 110),(R u110 Z2383 110)⟩,Z3690⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5189 u62 62),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6159,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60),Z7041,(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60)⟩,(R (R Z4046 u62 62) u72 72)⟩,⟨⟨(R u110 Z706 110),(R Z5717 u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1899,Z6430,Z1899,Z1899⟩,⟨(R Z3120 u122 122),Z7189,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4576 u36 36)⟩,⟨⟨Z934,Z5828,Z934,Z934⟩,⟨(R Z2131 u106 106),Z6620,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩,(R (R Z4846 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4872 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),(R Z5864 u60 60),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2223,(R Z6720 u68 68),Z2223,Z2223⟩,⟨Z3495,Z7662,Z3495,Z3495⟩⟩,⟨⟨Z262,(R Z5033 u120 120),Z262,Z262⟩,⟨Z1389,Z6064,Z1389,Z1389⟩,⟨Z2454,Z6901,Z2454,Z2454⟩,Z3793⟩,⟨⟨Z580,(R (R Z5502 u62 62) u87 87),Z580,Z580⟩,⟨Z1750,Z6203,Z1750,Z1750⟩,⟨Z2750,Z7095,Z2750,Z2750⟩,(R Z4186 u62 62)⟩,⟨⟨(R u15 Z741 15),(R Z5757 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1937 40),Z6494,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u110 Z3223 110),Z7238,(R u110 Z3223 110),(R u110 Z3223 110)⟩,Z4694⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4895 u72 72) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5958 u68 68),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2273,(R Z6748 u68 68),Z2273,Z2273⟩,⟨Z3593,Z7721,Z3593,Z3593⟩⟩,⟨⟨(R Z374 u24 24),Z5118,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1465,Z6095,Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z6966,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3866⟩,⟨⟨(R Z615 u68 68),Z5619,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1797,Z6256,Z1797,Z1797⟩,⟨(R u127 Z2849 127),Z7120,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4470 u96 96)⟩,⟨⟨(R u15 Z759 15),(R (R Z5783 u36 36) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,Z6539,Z2016,Z2016⟩,⟨(R u127 Z3255 127),Z7270,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4740 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4962 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1285 u90 90),(R Z5998 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R Z6808 u68 68),Z2295,Z2295⟩,⟨Z3641,Z7834,Z3641,Z3641⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z5155 u36 36) u60 60),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1499,Z6135,Z1499,Z1499⟩,⟨(R u113 Z2622 113),Z6999,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z669,(R Z5679 u62 62),Z669,Z669⟩,⟨(R (R Z1866 u68 68) u104 104),Z6344,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z3056 127),Z7160,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5807,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2050 40),Z6579,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3318,Z7390,Z3318,Z3318⟩,(R (R Z4767 u62 62) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5010 u60 60) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z6032,(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R u110 Z2390 110),(R Z6843 u68 68),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3696⟩,⟨⟨(R u15 Z519 15),(R Z5439 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6164,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2689 84),Z7045,(R u84 Z2689 84),(R u84 Z2689 84)⟩,(R Z4084 u36 36)⟩,⟨⟨(R u110 Z712 110),(R (R Z5723 u60 60) u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1911,Z6440,Z1911,Z1911⟩,⟨Z3124,Z7196,Z3124,Z3124⟩,(R (R Z4588 u36 36) u62 62)⟩,⟨⟨(R u84 Z952 84),(R Z5832 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2138 42),Z6655,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3380,Z7578,Z3380,Z3380⟩,(R (R Z4850 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4877 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5871 u60 60) u62 62),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2235,(R Z6731 u68 68),Z2235,Z2235⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩,⟨⟨(R Z273 u22 22),(R Z5045 u60 60),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1394,Z6070,Z1394,Z1394⟩,⟨(R Z2505 u104 104),Z6906,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3799⟩,⟨⟨Z588,(R (R (R Z5506 u60 60) u87 87) u120 120),Z588,Z588⟩,⟨(R Z1759 u106 106),Z6212,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2776 u22 22) u50 50),Z7104,(R (R Z2776 u22 22) u50 50),(R (R Z2776 u22 22) u50 50)⟩,(R (R Z4366 u62 62) u87 87)⟩,⟨⟨(R u79 Z745 79),(R Z5764 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1956,Z6511,Z1956,Z1956⟩,⟨(R u63 Z3235 63),Z7243,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4706 u62 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4901 u60 60) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R Z5963 u68 68),Z1141,Z1141⟩,⟨Z2277,(R Z6753 u68 68),Z2277,Z2277⟩,⟨Z3613,Z7745,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z426 1),(R Z5135 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1473,Z6104,Z1473,Z1473⟩,⟨(R u113 Z2568 113),Z6972,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3881⟩,⟨⟨(R u15 Z621 15),(R (R Z5652 u60 60) u62 62),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z6288,Z1808,Z1808⟩,⟨(R u113 Z2952 113),Z7128,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4494⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5787 u36 36) u62 62) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),Z6548,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3259 127),Z7284,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4982,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z6007 u68 68),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u110 Z2328 110),(R Z6819 u68 68),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3647⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z5161,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u26 Z1506 26),Z6140,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2633 113),Z7022,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R Z4014 u72 72)⟩,⟨⟨(R Z693 u46 46),(R (R Z5705 u60 60) u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6408,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 Z3063 127),Z7170,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4552 u62 62) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5813 u62 62),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,Z6595,Z2083,Z2083⟩,⟨Z3322,Z7424,Z3322,Z3322⟩,(R (R (R Z4811 u60 60) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5017 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z6042,Z1341,Z1341⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z6872 u68 68),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,Z3716⟩,⟨⟨(R u79 Z539 79),(R (R Z5453 u62 62) u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1630 u24 24),Z6182,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z7051,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4110 u120 120)⟩,⟨⟨(R u110 Z716 110),(R (R Z5729 u96 96) u120 120),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1919,Z6450,Z1919,Z1919⟩,⟨(R u127 Z3153 127),Z7216,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4614 u60 60)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5836 u62 62) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u42 Z2145 42),Z6667,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3434,Z7592,Z3434,Z3434⟩,(R (R (R Z4857 u60 60) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4881 u60 60) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1109 86),Z5915,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2240,(R Z6736 u68 68),Z2240,Z2240⟩,⟨Z3536,Z7692,Z3536,Z3536⟩⟩,⟨⟨(R u86 Z293 86),(R Z5052 u60 60),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u26 Z1406 26),Z6079,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),Z6911,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3813⟩,⟨⟨Z595,(R Z5599 u96 96),Z595,Z595⟩,⟨(R Z1763 u106 106),Z6222,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u86 Z2789 86),Z7109,(R u86 Z2789 86),(R u86 Z2789 86)⟩,(R Z4432 u36 36)⟩,⟨⟨(R u79 Z749 79),(R Z5774 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1960,Z6522,Z1960,Z1960⟩,⟨(R u63 Z3247 63),Z7251,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4718 u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4911 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R Z5982 u68 68),Z1235,Z1235⟩,⟨Z2287,(R Z6761 u68 68),Z2287,Z2287⟩,⟨Z3617,Z7757,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z441 65),(R Z5139 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,Z6118,Z1482,Z1482⟩,⟨(R u113 Z2574 113),Z6980,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3939⟩,⟨⟨(R u79 Z646 79),(R (R Z5660 u96 96) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,Z6312,Z1814,Z1814⟩,⟨(R u113 Z2958 113),Z7134,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4510 u62 62)⟩,⟨⟨(R u15 Z767 15),Z5792,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2033 40),Z6559,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3272 63),Z7322,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4749 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4993,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z6018 u68 68),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u110 Z2376 110),(R Z6824 u68 68),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3663⟩,⟨⟨(R Z506 u90 90),Z5167,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1536,Z6150,Z1536,Z1536⟩,⟨Z2645,Z7029,Z2645,Z2645⟩,(R Z4034 u72 72)⟩,⟨⟨(R Z697 u46 46),(R (R Z5713 u36 36) u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1893,Z6414,Z1893,Z1893⟩,⟨Z3116,Z7179,Z3116,Z3116⟩,(R Z4560 u36 36)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5823,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z2121,Z6608,Z2121,Z2121⟩,⟨Z3328,Z7441,Z3328,Z3328⟩,(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5023,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1361,Z6052,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6889,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3756⟩,⟨⟨(R u79 Z550 79),(R (R Z5464 u36 36) u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z7058,(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R Z4118 u62 62)⟩,⟨⟨(R u15 Z727 15),(R (R Z5748 u60 60) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1924,Z6458,Z1924,Z1924⟩,⟨(R u127 Z3164 127),Z7225,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4637 u120 120)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z5856 u62 62),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u58 (R u42 Z2156 42) 58),Z6683,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨Z3454,Z7638,Z3454,Z3454⟩,(R (R Z4863 u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4868 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R (R Z5861 u62 62) u120 120),Z1038,Z1038⟩,⟨Z2217,(R Z6714 u68 68),Z2217,Z2217⟩,⟨Z3488,Z7647,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z239 65),(R Z5028 u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z6060,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6896,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3765⟩,⟨⟨Z562,(R (R Z5480 u62 62) u87 87),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6198,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z7071,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z4170⟩,⟨⟨(R u15 Z734 15),(R Z5753 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1931,Z6486,Z1931,Z1931⟩,⟨(R u110 Z3213 110),Z7233,(R u110 Z3213 110),(R u110 Z3213 110)⟩,(R Z4686 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4892 u60 60) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5954 u68 68),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2249,(R Z6743 u68 68),Z2249,Z2249⟩,⟨Z3575,Z7709,Z3575,Z3575⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5098 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6091,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6959,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3832⟩,⟨⟨Z610,(R (R Z5614 u36 36) u120 120),Z610,Z610⟩,⟨(R Z1788 u36 36),Z6236,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z7116,Z2806,Z2806⟩,(R Z4458 u120 120)⟩,⟨⟨(R u79 Z754 79),(R Z5779 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z6534,Z1977,Z1977⟩,⟨(R u127 Z3252 127),Z7262,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4732 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4918 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1280,(R Z5994 u68 68),Z1280,Z1280⟩,⟨(R Z2292 u106 106),(R Z6782 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3633,Z7805,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z452 65),(R Z5148 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,Z6130,Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z6993,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z658 79),(R (R Z5671 u36 36) u62 62),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1852,Z6340,Z1852,Z1852⟩,⟨(R u127 Z3049 127),Z7149,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4534 u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5804 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u40 Z2044 40),Z6571,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z3296 127),Z7350,(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5004 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z6024 u68 68),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R u110 Z2384 110),(R Z6836 u68 68),(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3691⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5190 u60 60) u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6160,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),Z7042,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z4070⟩,⟨⟨(R u110 Z707 110),(R Z5719 u96 96),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1900,Z6432,Z1900,Z1900⟩,⟨(R Z3121 u122 122),Z7190,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R Z4580 u36 36) u120 120)⟩,⟨⟨Z935,(R Z5829 u120 120),Z935,Z935⟩,⟨(R Z2133 u106 106),Z6622,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3359,Z7568,Z3359,Z3359⟩,(R (R Z4847 u60 60) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4873 u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1059 86),(R (R Z5866 u60 60) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2224,(R Z6721 u68 68),Z2224,Z2224⟩,⟨Z3496,Z7665,Z3496,Z3496⟩⟩,⟨⟨(R Z270 u22 22),(R Z5035 u62 62),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1390,Z6066,Z1390,Z1390⟩,⟨(R Z2477 u46 46),Z6902,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3794⟩,⟨⟨Z581,(R (R Z5503 u87 87) u120 120),Z581,Z581⟩,⟨Z1751,Z6204,Z1751,Z1751⟩,⟨Z2753,Z7096,Z2753,Z2753⟩,(R Z4334 u87 87)⟩,⟨⟨(R u79 Z742 79),(R (R Z5758 u36 36) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1940 40),Z6495,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z3225 u122 122),Z7239,(R Z3225 u122 122),(R Z3225 u122 122)⟩,Z4696⟩⟩,⟨⟨⟨Z35,(R (R Z4898 u72 72) u120 120),Z35,Z35⟩,⟨(R u86 Z1121 86),(R Z5959 u68 68),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2274,(R Z6749 u68 68),Z2274,Z2274⟩,⟨Z3594,Z7724,Z3594,Z3594⟩⟩,⟨⟨Z406,(R Z5128 u36 36),Z406,Z406⟩,⟨Z1467,Z6096,Z1467,Z1467⟩,⟨(R u113 Z2537 113),Z6968,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3868⟩,⟨⟨(R Z616 u68 68),(R Z5623 u60 60),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1798,Z6264,Z1798,Z1798⟩,⟨(R (R Z2855 u87 87) u120 120),Z7123,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4474 u36 36)⟩,⟨⟨(R u15 Z760 15),(R (R Z5784 u36 36) u60 60),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2019,Z6540,Z2019,Z2019⟩,⟨(R u127 Z3256 127),Z7278,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4741 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4963 u87 87) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1286 u90 90),(R Z5999 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2317 u46 46),(R Z6813 u68 68),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3642,Z7835,Z3642,Z3642⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5156 u36 36) u62 62),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1500,Z6136,Z1500,Z1500⟩,⟨(R u113 Z2623 113),Z7010,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z671,(R Z5684 u120 120),Z671,Z671⟩,⟨(R (R Z1867 u68 68) u104 104),Z6402,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 Z3057 127),Z7161,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5810 u62 62),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6590,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z3319,Z7411,Z3319,Z3319⟩,(R (R Z4801 u72 72) u87 87)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5011 u62 62) u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z6034,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u110 Z2394 110),(R Z6850 u68 68),(R u110 Z2394 110),(R u110 Z2394 110)⟩,Z3697⟩,⟨⟨(R u15 Z524 15),(R (R Z5442 u62 62) u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u24 24),Z6170,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2693 84),Z7047,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z4086⟩,⟨⟨(R u110 Z713 110),(R (R Z5724 u62 62) u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1912,Z6442,Z1912,Z1912⟩,⟨(R u63 Z3140 63),Z7199,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4602⟩,⟨⟨(R Z969 u87 87),(R Z5833 u60 60),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u58 (R u42 Z2139 42) 58),Z6663,(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨Z3395,Z7583,Z3395,Z3395⟩,(R (R Z4851 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4878 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5872 u60 60) u62 62) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2236,(R Z6732 u68 68),Z2236,Z2236⟩,⟨Z3506,Z7680,Z3506,Z3506⟩⟩,⟨⟨(R u86 Z281 86),Z5047,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1395 26),Z6071,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2514 49),Z6907,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3800⟩,⟨⟨Z589,(R (R (R Z5507 u62 62) u87 87) u120 120),Z589,Z589⟩,⟨(R Z1760 u106 106),Z6214,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2778 u22 22) u50 50) u62 62),Z7105,(R (R (R Z2778 u22 22) u50 50) u62 62),(R (R (R Z2778 u22 22) u50 50) u62 62)⟩,Z4422⟩,⟨⟨(R u79 Z746 79),(R (R Z5765 u36 36) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1957,Z6512,Z1957,Z1957⟩,⟨(R u63 Z3237 63),Z7245,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4902 u62 62) u72 72) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R Z5964 u68 68),Z1142,Z1142⟩,⟨Z2278,(R Z6754 u68 68),Z2278,Z2278⟩,⟨Z3614,Z7746,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z434 65),(R Z5136 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z6106,Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6974,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3885⟩,⟨⟨(R u15 Z622 15),(R (R Z5653 u36 36) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z6298,Z1809,Z1809⟩,⟨(R u113 Z2953 113),Z7129,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4498⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5788 u36 36) u60 60) u62 62),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2027 u104 104),Z6551,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3260 127),Z7285,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4746 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4987,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1293 26),(R Z6008 u68 68),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u110 Z2329 110),(R Z6820 u68 68),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3649⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z5162 u120 120),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1512 26),Z6146,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2634 113),Z7024,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R Z4026 u72 72)⟩,⟨⟨(R Z694 u46 46),(R (R Z5706 u62 62) u120 120),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨Z3105,Z7176,Z3105,Z3105⟩,(R Z4553 u36 36)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5814 u60 60) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2084 42),Z6596,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3324,Z7429,Z3324,Z3324⟩,(R (R (R Z4812 u62 62) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5018 u36 36) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z6043,Z1343,Z1343⟩,⟨(R u110 (R Z2399 u106 106) 110),(R Z6876 u68 68),(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,Z3729⟩,⟨⟨(R u79 Z543 79),(R (R Z5460 u87 87) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1631 u24 24),Z6184,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),Z7055,(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u110 Z717 110),(R (R Z5741 u60 60) u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1920,Z6452,Z1920,Z1920⟩,⟨(R u127 Z3154 127),Z7217,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4616 u60 60)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z5853,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6668,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨Z3437,Z7595,Z3437,Z3437⟩,(R (R (R Z4858 u62 62) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4882 u62 62) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1110 86),Z5923,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2241,(R Z6737 u68 68),Z2241,Z2241⟩,⟨Z3538,Z7694,Z3538,Z3538⟩⟩,⟨⟨(R Z295 u72 72),(R Z5053 u62 62),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1428 84),Z6080,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2527 113),Z6912,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3816⟩,⟨⟨Z601,(R Z5604 u96 96),Z601,Z601⟩,⟨Z1765,Z6223,Z1765,Z1765⟩,⟨(R u86 Z2797 86),Z7110,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z4434⟩,⟨⟨(R u79 Z750 79),(R Z5775 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 Z1967 110),Z6523,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u127 Z3248 127),Z7252,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4722 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4912,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1236 26),(R Z5986 u68 68),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2288,(R Z6762 u68 68),Z2288,Z2288⟩,⟨Z3618,Z7760,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z446 65),(R Z5144 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z6120,Z1490,Z1490⟩,⟨(R u113 Z2577 113),Z6982,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3959⟩,⟨⟨(R u79 Z647 79),(R (R Z5661 u60 60) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,Z6318,Z1815,Z1815⟩,⟨(R Z2961 u122 122),Z7135,(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R (R Z4514 u36 36) u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z5793 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z2034 40),Z6560,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3273 63),Z7332,(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4750 u62 62) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4999 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z6019 u68 68),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u110 Z2377 110),(R Z6826 u68 68),(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3665⟩,⟨⟨(R Z507 u106 106),Z5168,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u86 Z1546 86),Z6151,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2647,Z7037,Z2647,Z2647⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z702,(R (R (R Z5714 u36 36) u96 96) u120 120),Z702,Z702⟩,⟨Z1894,Z6416,Z1894,Z1894⟩,⟨Z3117,Z7183,Z3117,Z3117⟩,(R Z4568 u36 36)⟩,⟨⟨(R u86 (R u84 Z902 84) 86),Z5824,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2125,Z6611,Z2125,Z2125⟩,⟨Z3351,Z7455,Z3351,Z3351⟩,(R (R Z4836 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5024,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,Z6054,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6890,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3759⟩,⟨⟨(R u79 Z551 79),(R (R Z5469 u36 36) u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z7062,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4138⟩,⟨⟨(R u15 Z728 15),(R (R Z5749 u62 62) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z1925 40),Z6472,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z3165 127),Z7227,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4646 u62 62)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5857 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6702,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3455,Z7640,Z3455,Z3455⟩,(R (R Z4864 u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4870 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),(R (R Z5862 u60 60) u62 62),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2218,(R Z6718 u68 68),Z2218,Z2218⟩,⟨Z3489,Z7650,Z3489,Z3489⟩⟩,⟨⟨Z244,Z5031,Z244,Z244⟩,⟨Z1382,Z6062,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6898,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3773⟩,⟨⟨Z565,(R Z5495 u87 87),Z565,Z565⟩,⟨Z1712,Z6199,Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z7072,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4174⟩,⟨⟨(R u15 Z737 15),(R Z5755 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1934,Z6487,Z1934,Z1934⟩,⟨(R u110 Z3217 110),Z7235,(R u110 Z3217 110),(R u110 Z3217 110)⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4893 u62 62) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5955 u68 68),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2255 42),(R Z6745 u68 68),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3589,Z7710,Z3589,Z3589⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z5099 u87 87) u120 120),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1447,Z6092,Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3854⟩,⟨⟨(R Z612 u68 68),(R (R Z5615 u36 36) u60 60),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1789 u36 36),Z6242,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z7118,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4462 u60 60)⟩,⟨⟨(R u79 Z755 79),(R (R Z5780 u36 36) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1978 40),Z6535,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3253 127),Z7263,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4919 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1282 u90 90),(R Z5995 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2293,(R Z6806 u68 68),Z2293,Z2293⟩,⟨Z3635,Z7806,Z3635,Z3635⟩⟩,⟨⟨Z455,(R Z5153 u36 36),Z455,Z455⟩,⟨Z1496,Z6131,Z1496,Z1496⟩,⟨(R u49 Z2610 49),Z6995,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z659 79),Z5674,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1858,Z6342,Z1858,Z1858⟩,⟨(R u127 Z3050 127),Z7150,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4538 u96 96)⟩,⟨⟨Z811,(R Z5805 u60 60),Z811,Z811⟩,⟨(R u40 Z2045 40),Z6572,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7356,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5008 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z6030,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R u110 Z2388 110),(R Z6837 u68 68),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3692⟩,⟨⟨Z512,(R (R Z5191 u62 62) u120 120),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6162,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),Z7043,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z4074⟩,⟨⟨Z708,(R Z5721 u96 96),Z708,Z708⟩,⟨Z1901,Z6438,Z1901,Z1901⟩,⟨Z3122,Z7192,Z3122,Z3122⟩,(R (R Z4584 u36 36) u60 60)⟩,⟨⟨(R Z941 u20 20),(R Z5830 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),Z6623,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3375,Z7575,Z3375,Z3375⟩,(R (R Z4848 u62 62) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4874 u60 60) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1075 u87 87),(R (R Z5869 u60 60) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2229,(R Z6725 u68 68),Z2229,Z2229⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩,⟨⟨(R Z271 u22 22),Z5042,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1392,Z6067,Z1392,Z1392⟩,⟨(R u110 Z2492 110),Z6904,(R u110 Z2492 110),(R u110 Z2492 110)⟩,Z3795⟩,⟨⟨Z585,(R (R Z5504 u60 60) u87 87),Z585,Z585⟩,⟨Z1754,Z6210,Z1754,Z1754⟩,⟨(R (R Z2774 u50 50) u62 62),Z7097,(R (R Z2774 u50 50) u62 62),(R (R Z2774 u50 50) u62 62)⟩,(R Z4354 u87 87)⟩,⟨⟨(R u79 Z743 79),(R (R Z5759 u36 36) u60 60),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,Z6499,Z1943,Z1943⟩,⟨(R u63 Z3232 63),Z7240,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4899 u60 60) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1122 86),(R Z5960 u68 68),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2275,(R Z6751 u68 68),Z2275,Z2275⟩,⟨Z3595,Z7730,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z414 1),Z5129,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,Z6102,Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z6969,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3875⟩,⟨⟨(R Z617 u68 68),(R Z5648 u60 60),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1799,Z6270,Z1799,Z1799⟩,⟨(R u40 Z2871 40),Z7125,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4478⟩,⟨⟨(R u15 Z761 15),(R (R Z5785 u36 36) u62 62),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2022,Z6546,Z2022,Z2022⟩,⟨(R u127 Z3257 127),Z7280,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4742 u72 72)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4965 u62 62) u87 87),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1287,(R Z6000 u68 68),Z1287,Z1287⟩,⟨(R Z2318 u46 46),(R Z6816 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3644,Z7846,Z3644,Z3644⟩⟩,⟨⟨(R u42 Z472 42),Z5157,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u26 Z1501 26),Z6138,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2624 113),Z7013,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R (R Z4010 u36 36) u72 72)⟩,⟨⟨Z688,(R Z5700 u60 60),Z688,Z688⟩,⟨(R Z1868 u68 68),Z6404,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u127 Z3061 127),Z7164,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4546 u60 60) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5811 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6592,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3320,Z7420,Z3320,Z3320⟩,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5012 u36 36),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z6035,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z6869 u68 68),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,Z3703⟩,⟨⟨(R u15 Z529 15),(R Z5450 u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1628 u24 24),Z6174,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2694 u120 120),Z7048,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z4088⟩,⟨⟨Z714,(R Z5727 u96 96),Z714,Z714⟩,⟨Z1913,Z6443,Z1913,Z1913⟩,⟨(R u127 Z3151 127),Z7200,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4606⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5834 u62 62),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u42 Z2140 42),Z6664,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3397,Z7585,Z3397,Z3397⟩,(R (R Z4855 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4879 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5879,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2237,(R Z6733 u68 68),Z2237,Z2237⟩,⟨Z3517,Z7689,Z3517,Z3517⟩⟩,⟨⟨(R u86 Z283 86),(R Z5050 u62 62),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1397 26),Z6072,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R (R u49 Z2524 49) u50 50) u57 57),Z6908,(R (R (R u49 Z2524 49) u50 50) u57 57),(R (R (R u49 Z2524 49) u50 50) u57 57)⟩,Z3810⟩,⟨⟨Z591,(R (R (R Z5508 u60 60) u62 62) u87 87),Z591,Z591⟩,⟨Z1761,Z6215,Z1761,Z1761⟩,⟨(R (R (R Z2779 u22 22) u50 50) u62 62),Z7107,(R (R (R Z2779 u22 22) u50 50) u62 62),(R (R (R Z2779 u22 22) u50 50) u62 62)⟩,(R Z4426 u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z5766 u36 36) u60 60),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 Z1958 110),Z6514,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z3238 63),Z7246,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4714 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4903 u60 60) u62 62) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z5970 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2285,(R Z6756 u68 68),Z2285,Z2285⟩,⟨Z3615,Z7754,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z437 65),(R Z5137 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z6108,Z1479,Z1479⟩,⟨(R u113 Z2571 113),Z6976,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3886⟩,⟨⟨(R u15 Z634 15),(R Z5654 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,Z6308,Z1812,Z1812⟩,⟨(R u113 Z2955 113),Z7131,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4502 u120 120)⟩,⟨⟨(R u15 Z765 15),Z5790,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),Z6552,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3261 127),Z7290,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4988 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z6010 u68 68),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R u110 Z2330 110),(R Z6821 u68 68),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3651⟩,⟨⟨Z486,(R Z5163 u60 60),Z486,Z486⟩,⟨(R u86 Z1534 86),Z6147,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2635 113),Z7025,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R Z4028 u72 72)⟩,⟨⟨(R Z695 u46 46),(R (R Z5707 u60 60) u62 62),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1873,Z6411,Z1873,Z1873⟩,⟨Z3107,Z7177,Z3107,Z3107⟩,(R Z4554 u36 36)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5815 u62 62) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2090 42),Z6606,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3325,Z7432,Z3325,Z3325⟩,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5019 u36 36) u60 60),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z6050,Z1355,Z1355⟩,⟨(R u110 (R Z2400 u106 106) 110),Z6884,(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,Z3733⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6186,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z7056,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4114 u60 60)⟩,⟨⟨Z718,(R (R Z5742 u62 62) u96 96),Z718,Z718⟩,⟨Z1922,Z6454,Z1922,Z1922⟩,⟨(R u127 Z3162 127),Z7222,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4618 u62 62)⟩,⟨⟨(R u84 Z1005 84),(R Z5854 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u58 (R u42 Z2150 42) 58),Z6679,(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨Z3451,Z7630,Z3451,Z3451⟩,(R (R Z4859 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4889 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1112 86),Z5931,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2242,(R Z6738 u68 68),Z2242,Z2242⟩,⟨Z3540,Z7695,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5054 u60 60) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1429 84),Z6083,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2528 113),Z6914,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3817⟩,⟨⟨Z603,(R (R Z5605 u96 96) u120 120),Z603,Z603⟩,⟨Z1785,Z6226,Z1785,Z1785⟩,⟨(R u86 Z2798 86),Z7112,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z4438⟩,⟨⟨(R u79 Z751 79),(R (R Z5776 u36 36) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z1968 110),Z6524,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3249 127),Z7254,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4724 u60 60) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4913,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R Z5990 u68 68),Z1273,Z1273⟩,⟨(R Z2289 u106 106),(R Z6767 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3619,Z7761,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5145 u96 96) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z6124,Z1491,Z1491⟩,⟨(R Z2593 u122 122),Z6984,(R Z2593 u122 122),(R Z2593 u122 122)⟩,(R Z3974 u72 72)⟩,⟨⟨(R u79 Z648 79),(R (R Z5662 u62 62) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z6328,Z1817,Z1817⟩,⟨Z3018,Z7137,Z3018,Z3018⟩,(R Z4518 u96 96)⟩,⟨⟨(R u79 Z785 79),(R Z5795 u62 62),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z2038 40),Z6563,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3274 63),Z7335,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4753 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5001 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1299 26),(R Z6020 u68 68),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u110 Z2378 110),(R Z6827 u68 68),(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3668⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5169 u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6152,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),Z7038,(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,(R (R Z4042 u60 60) u72 72)⟩,⟨⟨Z703,(R (R (R Z5715 u36 36) u60 60) u96 96),Z703,Z703⟩,⟨Z1896,Z6418,Z1896,Z1896⟩,⟨(R Z3118 u122 122),Z7185,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4572 u36 36)⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R Z5825 u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z2128,Z6618,Z2128,Z2128⟩,⟨Z3352,Z7462,Z3352,Z3352⟩,(R (R Z4837 u62 62) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5025,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z6056,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6891,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3760⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5470 u36 36) u87 87) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6194,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z7066,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4142⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5750 u60 60) u96 96) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1927 40),Z6474,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z3166 127),Z7228,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4678⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),(R Z5858 u60 60),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2189,Z6703,Z2189,Z2189⟩,⟨Z3456,Z7641,Z3456,Z3456⟩,(R (R (R Z4865 u36 36) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4871 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1057 86),(R Z5863 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2219,(R Z6719 u68 68),Z2219,Z2219⟩,⟨Z3491,Z7655,Z3491,Z3491⟩⟩,⟨⟨Z247,Z5032,Z247,Z247⟩,⟨Z1388,Z6063,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6899,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3774⟩,⟨⟨Z579,(R (R Z5498 u62 62) u87 87),Z579,Z579⟩,⟨(R (R Z1735 u36 36) u50 50),Z6202,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u113 Z2745 113),Z7079,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4178 u120 120)⟩,⟨⟨(R u15 Z739 15),(R Z5756 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u40 Z1936 40),Z6488,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u110 Z3219 110),Z7236,(R u110 Z3219 110),(R u110 Z3219 110)⟩,(R Z4690 u62 62)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4894 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5956 u68 68),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6746 u68 68),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3591,Z7718,Z3591,Z3591⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z5101 u62 62) u87 87),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1464,Z6094,Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6961,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3861⟩,⟨⟨(R Z613 u68 68),(R (R Z5616 u36 36) u62 62),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1796,Z6250,Z1796,Z1796⟩,⟨(R u127 Z2846 127),Z7119,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4466 u62 62)⟩,⟨⟨(R u79 Z757 79),(R (R Z5782 u36 36) u62 62),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,Z6536,Z2015,Z2015⟩,⟨(R u127 Z3254 127),Z7266,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4956 u36 36) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1283 u90 90),(R Z5996 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2294 u106 106),(R Z6807 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3639,Z7809,Z3639,Z3639⟩⟩,⟨⟨Z459,(R (R Z5154 u36 36) u120 120),Z459,Z459⟩,⟨Z1497,Z6132,Z1497,Z1497⟩,⟨(R u113 Z2621 113),Z6996,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z5678 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1865 u104 104),Z6343,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z3051 127),Z7158,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4540 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5806 u62 62),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2046 40),Z6578,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3317,Z7365,Z3317,Z3317⟩,(R (R Z4766 u60 60) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5009 u96 96) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1305 26),Z6031,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2389 110),(R Z6842 u68 68),(R u110 Z2389 110),(R u110 Z2389 110)⟩,Z3694⟩,⟨⟨(R u15 Z518 15),(R (R Z5192 u60 60) u62 62),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6163,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2688 84),Z7044,(R u84 Z2688 84),(R u84 Z2688 84)⟩,(R Z4078 u96 96)⟩,⟨⟨(R u110 Z710 110),(R (R Z5722 u96 96) u120 120),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1905,Z6439,Z1905,Z1905⟩,⟨(R Z3123 u122 122),Z7194,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R (R Z4586 u36 36) u62 62)⟩,⟨⟨(R u84 Z951 84),(R Z5831 u62 62),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2135,Z6624,Z2135,Z2135⟩,⟨Z3378,Z7576,Z3378,Z3378⟩,(R (R (R Z4849 u36 36) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4875 u62 62) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5870 u62 62) u120 120),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2230,(R Z6726 u68 68),Z2230,Z2230⟩,⟨Z3500,Z7676,Z3500,Z3500⟩⟩,⟨⟨(R Z272 u22 22),(R Z5044 u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1393,Z6068,Z1393,Z1393⟩,⟨(R u110 Z2493 110),Z6905,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3797⟩,⟨⟨Z586,(R (R Z5505 u62 62) u87 87),Z586,Z586⟩,⟨Z1757,Z6211,Z1757,Z1757⟩,⟨(R (R (R Z2775 u22 22) u50 50) u62 62),Z7102,(R (R (R Z2775 u22 22) u50 50) u62 62),(R (R (R Z2775 u22 22) u50 50) u62 62)⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u79 Z744 79),(R (R Z5760 u36 36) u62 62),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 Z1955 110),Z6503,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z3233 63),Z7242,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4702 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4900 u62 62) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1127 86),(R Z5962 u68 68),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2276,(R Z6752 u68 68),Z2276,Z2276⟩,⟨Z3596,Z7736,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z415 1),Z5134,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,Z6103,Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6971,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3880⟩,⟨⟨Z618,(R (R Z5650 u60 60) u120 120),Z618,Z618⟩,⟨Z1800,Z6287,Z1800,Z1800⟩,⟨(R Z2881 u24 24),Z7126,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4490⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5786 u36 36) u60 60) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z6547,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3258 127),Z7281,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4743 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4981 u36 36),Z88,Z88⟩,⟨(R u26 Z1289 26),(R Z6006 u68 68),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u110 Z2326 110),(R Z6818 u68 68),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3645⟩,⟨⟨(R u42 Z474 42),Z5159,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1503,Z6139,Z1503,Z1503⟩,⟨(R u113 Z2632 113),Z7014,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨Z692,(R Z5704 u62 62),Z692,Z692⟩,⟨(R (R Z1869 u68 68) u104 104),Z6406,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u127 Z3062 127),Z7165,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4550 u62 62) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5812 u60 60),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6594,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3321,Z7423,Z3321,Z3321⟩,(R (R (R Z4803 u36 36) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5015 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1309 26),Z6040,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u110 (R Z2396 u106 106) 110),(R Z6871 u68 68),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,Z3710⟩,⟨⟨(R u15 Z531 15),(R (R Z5451 u87 87) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,Z6176,Z1629,Z1629⟩,⟨Z2700,Z7050,Z2700,Z2700⟩,Z4108⟩,⟨⟨(R u110 Z715 110),(R Z5728 u96 96),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1918,Z6444,Z1918,Z1918⟩,⟨(R u127 Z3152 127),Z7215,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4610 u120 120)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5835 u60 60) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z6666,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨Z3432,Z7586,Z3432,Z3432⟩,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4880 u72 72) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1107 86),Z5883,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2238,(R Z6735 u68 68),Z2238,Z2238⟩,⟨Z3525,Z7691,Z3525,Z3525⟩⟩,⟨⟨(R u86 Z290 86),(R Z5051 u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1400,Z6078,Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6909,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3811⟩,⟨⟨Z594,(R (R Z5598 u36 36) u96 96),Z594,Z594⟩,⟨(R Z1762 u106 106),Z6216,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2788 86),Z7108,(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R Z4430 u36 36)⟩,⟨⟨(R u79 Z748 79),(R (R Z5767 u36 36) u62 62),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z1959 110),Z6515,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3242 63),Z7249,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4716 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4910 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5978 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2286,(R Z6759 u68 68),Z2286,Z2286⟩,⟨Z3616,Z7756,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5138 u36 36) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,Z6112,Z1480,Z1480⟩,⟨(R u113 Z2573 113),Z6977,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3903⟩,⟨⟨(R u79 Z645 79),(R Z5659 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z6311,Z1813,Z1813⟩,⟨(R u113 Z2956 113),Z7132,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4506 u60 60)⟩,⟨⟨(R u15 Z766 15),Z5791,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2032 40),Z6558,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z3263 127),Z7321,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4989 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1296 26),(R Z6011 u68 68),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2347,(R Z6823 u68 68),Z2347,Z2347⟩,Z3661⟩,⟨⟨Z496,(R Z5164 u62 62),Z496,Z496⟩,⟨(R u86 Z1535 86),Z6148,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2636 113),Z7028,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R Z4030 u72 72)⟩,⟨⟨(R Z696 u46 46),(R (R Z5708 u36 36) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1892,Z6412,Z1892,Z1892⟩,⟨Z3114,Z7178,Z3114,Z3114⟩,(R Z4556 u36 36)⟩,⟨⟨Z864,(R (R Z5816 u60 60) u62 62),Z864,Z864⟩,⟨(R Z2109 u57 57),Z6607,(R Z2109 u57 57),(R Z2109 u57 57)⟩,⟨Z3326,Z7436,Z3326,Z3326⟩,(R (R Z4828 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5020 u36 36) u62 62),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1356,Z6051,Z1356,Z1356⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,Z3739⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5463 u62 62) u87 87) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6188,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z7057,(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u15 Z726 15),(R (R Z5747 u96 96) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z6456,Z1923,Z1923⟩,⟨(R u127 Z3163 127),Z7224,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4630⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5855 u60 60),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u58 (R u42 Z2152 42) 58),Z6680,(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨Z3452,Z7633,Z3452,Z3452⟩,(R (R Z4860 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4890 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z5943,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u42 Z2243 42),(R Z6740 u68 68),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3563,Z7697,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5055 u62 62) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1430,Z6084,Z1430,Z1430⟩,⟨(R u113 Z2529 113),Z6915,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3823⟩,⟨⟨Z604,(R (R Z5606 u60 60) u96 96),Z604,Z604⟩,⟨(R Z1786 u36 36),Z6227,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2799 86),Z7113,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z4446⟩,⟨⟨(R u79 Z752 79),(R (R Z5777 u36 36) u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1969,Z6526,Z1969,Z1969⟩,⟨(R u127 Z3250 127),Z7255,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4726 u62 62) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4916,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1274,(R Z5991 u68 68),Z1274,Z1274⟩,⟨(R Z2290 u106 106),(R Z6768 u68 68),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3620,Z7770,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5146 u60 60) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,Z6126,Z1492,Z1492⟩,⟨Z2594,Z6989,Z2594,Z2594⟩,(R Z3976 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z5668 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1846,Z6338,Z1846,Z1846⟩,⟨(R u63 Z3037 63),Z7143,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4520 u96 96)⟩,⟨⟨(R u79 Z788 79),Z5802,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z2039 40),Z6564,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3291 127),Z7338,(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5002 u36 36) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z6022 u68 68),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u110 Z2382 110),(R Z6829 u68 68),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3689⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5178,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6158,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60),Z7040,(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60),(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60)⟩,(R (R Z4044 u60 60) u72 72)⟩,⟨⟨(R u110 Z704 110),(R (R (R Z5716 u36 36) u62 62) u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1897,Z6428,Z1897,Z1897⟩,⟨(R Z3119 u122 122),Z7186,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4574 u36 36)⟩,⟨⟨Z917,(R Z5826 u60 60),Z917,Z917⟩,⟨(R Z2130 u106 106),Z6619,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3353,Z7476,Z3353,Z3353⟩,(R (R Z4839 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5026 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1370,Z6058,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6893,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3762⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5472 u36 36) u62 62) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6195,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z7069,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5751 u62 62) u96 96) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1928 40),Z6476,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3175,Z7229,Z3175,Z3175⟩,Z4680⟩,⟨⟨Z1023,(R Z5859 u62 62),Z1023,Z1023⟩,⟨Z2191,Z6704,Z2191,Z2191⟩,⟨Z3460,Z7644,Z3460,Z3460⟩,(R (R (R Z4866 u36 36) u60 60) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25937 ok25937)

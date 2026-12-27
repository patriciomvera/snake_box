import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s34957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 1098955282677694476) (lf 57349)) (node (lf 127005875314855) (lf 113260637044808) (lf 846774592655032370) (lf 127005875314855)) (node (lf 57729259987013) (lf 1008900880974020652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 778328) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 3178821) (lf 1062930883168370708) (lf 10403029131)) (node (lf 103365704237196) (lf 1116987273641295888) (lf 936856480807256132) (lf 103365704237196)) (node (lf 113813078204559) (lf 1008922871206674484) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 1044946171204460618) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981059645083369476) (lf 3244397) (lf 1062958370958917668) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 8264979100320919928860) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 9150593984532266614870) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316468) (lf 129749620129800) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 720662262378037388) (lf 864783498371137576) (lf 108863999754296) (lf 720662262378037388)) (node (lf 33538661785629) (lf 8855301938875533361192) (lf 33538661785629) (lf 33538661785629)) (node (lf 138003407855771) (lf 936830092729516052) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846332141) (lf 1099005860212703240) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1204363) (lf 3490077) (lf 8707610881700160389140) (lf 1204363)) (node (lf 31338833158153) (lf 963886881576763476) (lf 1098976173398622258) (lf 31338833158153)) (node (lf 57729796874249) (lf 9150593961442522431532) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 105015306584114) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 3457357) (lf 909820588183601188) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 119852807815184) (lf 1044943972181147718) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 8265105215404137693238) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 6376095832) (lf 16175194319) (lf 16175194319))) (node (node (lf 1499287) (lf 3408249) (lf 1099005860212703268) (lf 1499287)) (node (lf 31339772813353) (lf 774711498374479912) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400518164) (lf 108864469516296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 13959299080) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319055) (lf 954857689941966892) (lf 127555966140476) (lf 1319055)) (node (lf 1581247) (lf 8043744278822639026216) (lf 1581247) (lf 1581247)) (node (lf 12839366271999406669852) (lf 108864469516324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 909804095509135372) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 6936777493816350752788) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 1117015865977405536) (lf 8560226100085774745656) (lf 90068884532266470469812234)) (node (lf 5436432453) (lf 8855392014166615818286) (lf 5436432453) (lf 5436432453)) (node (lf 108807456308923179341512744) (lf 103360469106748) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222791) (lf 3473751) (lf 16375513124) (lf 11745222791)) (node (lf 1089971177395601554) (lf 756690504137375772) (lf 1098993765584699474) (lf 1089971177395601554)) (node (lf 16107839694) (lf 1116998268757803072) (lf 16107839694) (lf 16107839694)) (node (lf 132507192107241) (lf 882782497342062600) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 10939170832) (lf 8560226090190170095654) (lf 3959660571)) (node (lf 136902151184553) (lf 8043564134837543878696) (lf 136902151184553) (lf 136902151184553)) (node (lf 103367511432038939215151126) (lf 666609717040283660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 1098979471933243400) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6510092321) (lf 1116988376039227438) (lf 134153707094086) (lf 6510092321)) (node (lf 614467) (lf 8264925065921484406828) (lf 614467) (lf 614467)) (node (lf 106390194929471084095471648) (lf 12819152934) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 111060070252556) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 882786896999645204) (lf 13356032135)) (node (lf 1417261) (lf 954855485616750608) (lf 103360267747388) (lf 1417261)) (node (lf 7315628101) (lf 963875879145439284) (lf 7315628101) (lf 7315628101)) (node (lf 7449976939) (lf 1062972120760156228) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3473761) (lf 1044936275599491108) (lf 10403094675)) (node (lf 64325255864357) (lf 8043555121041219354652) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410819158163) (lf 1008923970718318664) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 1044916484389896200) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 6789203553321033809962) (lf 33537050976269)) (node (lf 138001260109979) (lf 819747495990444072) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332287332425) (lf 1004417075508805644) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521933496) (lf 1044943972181000200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88253503491431971867082756) (lf 1116992774085738550) (lf 129756465823826) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 8264961094718503436332) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 12617244732) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 7674728317161321299980) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548869) (lf 3457297) (lf 9003074034455920082956) (lf 548869)) (node (lf 6715398561535624495238) (lf 117658683621448) (lf 882803389405626418) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 7896134299634698403884) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 15570821224) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3342661) (lf 9003074038853966594068) (lf 13624270987)) (node (lf 1062952877763674252) (lf 105557411659792) (lf 945863680062013508) (lf 1062952877763674252)) (node (lf 8191291231262545068174) (lf 1117010363385823284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 114362027802704) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 3441009) (lf 1098989367538040868) (lf 14295408787)) (node (lf 135802102669479) (lf 8265006121918684200988) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076869) (lf 12818087944) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724918087123332661300) (lf 846767993437601800) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 846764701413179532) (lf 1008898681950502947) (lf 12348751928) (lf 846764701413179532)) (node (lf 103916399599773) (lf 963862685005971496) (lf 103916399599773) (lf 103916399599773)) (node (lf 1126021967331803290) (lf 81370236551188) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17248985277) (lf 7674512144379207122956) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1597587) (lf 3522847) (lf 101165002326036) (lf 1597587)) (node (lf 10920940896786378440712) (lf 1080980469741125716) (lf 9003074055346641010738) (lf 10920940896786378440712)) (node (lf 1663051) (lf 1008901980485484590) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 105015709204536) (lf 16040911015) (lf 16040911015))) (node (node (lf 94567463469188) (lf 3457359) (lf 11945787428) (lf 94567463469188)) (node (lf 1466419) (lf 963883575726948368) (lf 9003056051943247773766) (lf 1466419)) (node (lf 7583965257) (lf 7822284280641524072506) (lf 7583965257) (lf 7583965257)) (node (lf 16040911055) (lf 134153237332056) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 3506553) (lf 101166210285606) (lf 12282159239)) (node (lf 66524279136297) (lf 774711499716657192) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470204565) (lf 114362027737096) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 15838576648) (lf 16712130743) (lf 16712130743))) (node (node (lf 1564827) (lf 1080958479508570156) (lf 111063828348996) (lf 1564827)) (node (lf 1581121) (lf 8265123222106065813544) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 114362027737124) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 1044912086343516172) (lf 2105595) (lf 2105595)))) (node (node (node (lf 107762072780933) (lf 3457325) (lf 801722103438393364) (lf 107762072780933)) (node (lf 102815948431499) (lf 837755296490422288) (lf 1062950674377670712) (lf 102815948431499)) (node (lf 6241738821) (lf 100060390408244) (lf 6241738821) (lf 6241738821)) (node (lf 136904835915945) (lf 1062952873400983612) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361898505) (lf 3293529) (lf 891810587452260388) (lf 44531361898505)) (node (lf 31339638579237) (lf 8264898035527627112476) (lf 1099005860212703320) (lf 31339638579237)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 76971988058120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107389979) (lf 10939334672) (lf 97867943788586) (lf 6107389979)) (node (lf 1531963) (lf 819747494782468136) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 12818939916) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950812216) (lf 103359999082504) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1581217) (lf 119857706909748) (lf 127556905664586) (lf 1581217)) (node (lf 1663171) (lf 94562832252972) (lf 1663171) (lf 1663171)) (node (lf 140752589668512) (lf 860285396771553322) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034753) (lf 127552744914956) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133315338245) (lf 3391803) (lf 8707754996888236507156) (lf 40133315338245)) (node (lf 33538124898317) (lf 1080956277062172688) (lf 9003056046445689634876) (lf 33538124898317)) (node (lf 12249124504285802479684) (lf 113254932742196) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3162467) (lf 103359999082532) (lf 14161207443)) (node (lf 64325524299797) (lf 783712101901647900) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929206034056162730178) (lf 1080983764853276744) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 93461307228168) (lf 16846332147) (lf 16846332147))) (node (node (lf 85835946946058649289785356) (lf 954852741669879836) (lf 101167015591986) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 9150404808059149271080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297584173128) (lf 1062954524816015372) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8255332411) (lf 1044946171204288520) (lf 8255332411) (lf 8255332411))) (node (node (lf 88255274414894044026257412) (lf 954865386523361338) (lf 15838576728) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 7822257251347178405932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 13289119814) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 891789697939456012) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 891794094777729044) (lf 1106053)) (node (lf 8486322024707295297670) (lf 123158389325896) (lf 9002902918560800620594) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 7896161321232462676012) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 16376127604) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3342663) (lf 846767993437601828) (lf 1155085)) (node (lf 61026049810471) (lf 123151745187856) (lf 1062957271447437380) (lf 61026049810471)) (node (lf 1712209) (lf 1117015860944044084) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 1044949469739343952) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 3539313) (lf 1062963868517138468) (lf 14295408773)) (node (lf 135801968320663) (lf 981870486714122268) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 1564680) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 1098969576328445960) (lf 16712114405) (lf 16712114405))) (node (node (lf 221207) (lf 1116985077504344104) (lf 134152767569976) (lf 221207)) (node (lf 12953559213) (lf 1116985074618269736) (lf 12953559213) (lf 12953559213)) (node (lf 53332555816989) (lf 1062930883168428052) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058959936815292) (lf 747674506507878412) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 111060607123476) (lf 1409359877)) (node (lf 127555698237606) (lf 1080981569252753494) (lf 8560136028093227171896) (lf 127555698237606)) (node (lf 99740291233317385788735498) (lf 864786790799114286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 1044936275599810616) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3195219) (lf 13288128548) (lf 1171471)) (node (lf 63225878470707) (lf 1080983764853276688) (lf 1098989367538155594) (lf 63225878470707)) (node (lf 7583965201) (lf 1008908577555415098) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 1062977068226936936) (lf 1974385) (lf 1974385))) (node (node (lf 12416458901) (lf 3416479) (lf 127554489745446) (lf 12416458901)) (node (lf 66524816023593) (lf 8043555127638289121320) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098995421161226388) (lf 6376062984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 97862440861704) (lf 16577781943) (lf 16577781943))) (node (node (lf 1564815) (lf 837765199141748782) (lf 127556503011396) (lf 1564815)) (node (lf 11806492703664705601568) (lf 9150593959243499175976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827031) (lf 12818513956) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 9002758782482003574796) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 9002812830075578630164) (lf 2617319431)) (node (lf 129205167055019) (lf 774711497837576208) (lf 7674728343549600366652) (lf 129205167055019)) (node (lf 6241738765) (lf 102259413696564) (lf 6241738765) (lf 6241738765)) (node (lf 136905372803241) (lf 1004413780731969604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389081661512728588) (lf 3473755) (lf 97862709297188) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 774704901304713244) (lf 64325524299827) (lf 64325524299827)) (node (lf 102158438020456222141603906) (lf 954876376337989704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 81366276538376) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14698127515) (lf 119857706909712) (lf 108863060230186) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 927833887449972776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553853078) (lf 1004410478438940684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 909834881834975240) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 319523) (lf 136352529055796) (lf 13959364688) (lf 319523)) (node (lf 4899512325) (lf 981879282806980652) (lf 4899512325) (lf 4899512325)) (node (lf 942183) (lf 105014769680426) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 6936777489418304241676) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 9002920916466635718676) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 837764092583575568) (lf 8560181070686570725444) (lf 59927477723173)) (node (lf 100949364644900102929465358) (lf 131948912115764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1044943978019749958) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 891820483057057828) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 85766739230748) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206034056095482002) (lf 8043735292514105196622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 103358119837704) (lf 16577880243) (lf 16577880243))) (node (node (lf 86322065875085) (lf 1080953531236483100) (lf 115460666966066) (lf 86322065875085)) (node (lf 35738222026797) (lf 8264979106917989695528) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 2056427) (lf 1044949469739221000) (lf 2056427) (lf 2056427))) (node (node (lf 56628540153895) (lf 1116994973108994106) (lf 16375513180) (lf 56628540153895)) (node (lf 118211393151111) (lf 7822284272944942678060) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 14966931530) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 909804096448970764) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1044916484390027284) (lf 1597573)) (node (lf 57727112241189) (lf 981897979403911246) (lf 936846585202606130) (lf 57727112241189)) (node (lf 48933166948361) (lf 8265105209906579554348) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 882803389875388466) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3260747) (lf 1044926379994693668) (lf 24740957921293)) (node (lf 131403384971431) (lf 1116992771199516688) (lf 9003074065242245660740) (lf 131403384971431)) (node (lf 5436465169) (lf 8265006136212335362102) (lf 5436465169) (lf 5436465169)) (node (lf 7584210991) (lf 1044950575089516626) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838659591) (lf 3309941) (lf 129749620555812) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 8265105201110486532124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045589) (lf 105015708942344) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498644) (lf 12348489736) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 778255) (lf 837764099630121004) (lf 114361826410556) (lf 778255)) (node (lf 532543) (lf 7896161319033439420456) (lf 532543) (lf 532543)) (node (lf 6510321749) (lf 105015708942372) (lf 6510321749) (lf 6510321749)) (node (lf 140753864851644) (lf 828739301008506892) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 127553281785876) (lf 2483134469)) (node (lf 15570763945) (lf 1008926176385433690) (lf 882806688208945208) (lf 15570763945)) (node (lf 981897982089117834) (lf 1008901980485648430) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642313) (lf 891817742196850748) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301739535) (lf 3391829) (lf 720932) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 756690502795198492) (lf 1062963868517204048) (lf 92487031319405306755432466)) (node (lf 62128917192721) (lf 954868679756546112) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 666609712007053320) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12349259924) (lf 89620666875920) (lf 8560136018197622521894) (lf 12349259924)) (node (lf 12416639145) (lf 783718697629237288) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 127550328922120) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 891813885987192840) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 4362346525) (lf 963865988708352046) (lf 13288276038) (lf 4362346525)) (node (lf 1153027620231151776) (lf 6862972516317008347180) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70925010313305) (lf 127550328922148) (lf 70925010313305) (lf 70925010313305)) (node (lf 2023663) (lf 101164465455116) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8707709960891962720276) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 837761893560287248) (lf 8560181066288524214332) (lf 8633913991695816810658)) (node (lf 5436383245) (lf 1080966172666970164) (lf 5436383245) (lf 5436383245)) (node (lf 1117020816129425576) (lf 1044942878508122180) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3422724115) (lf 3318163) (lf 846777889042399268) (lf 3422724115)) (node (lf 33538930286629) (lf 774704902646890524) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438020456222074355730) (lf 963886874261880904) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011597586640) (lf 828743699054886920) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14698111115) (lf 756694358065217564) (lf 11409260586) (lf 14698111115)) (node (lf 138001394393267) (lf 1008898681950601256) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426882133) (lf 909804096918732812) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185273) (lf 1062957271447273480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400995) (lf 107214598111286) (lf 134154378182736) (lf 1400995)) (node (lf 116561454579844) (lf 7084369473998944649260) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892581) (lf 1098983323848310826) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 7674692288364302270476) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033271307) (lf 3473729) (lf 945837291514511380) (lf 5033271307)) (node (lf 103915460059277) (lf 954857684640038928) (lf 909834882774548548) (lf 103915460059277)) (node (lf 114912858300559) (lf 1080977167783411764) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 936859779543466058) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3260777) (lf 1098986069003108388) (lf 46732801187861)) (node (lf 65424633258023) (lf 1080949679992504348) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 8265105231896812109908) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 114354578292744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914654638229) (lf 92369915904040) (lf 129754318340146) (lf 103914654638229)) (node (lf 33539064438813) (lf 7822284270745919422504) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961242) (lf 882810540257738772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 129749620555784) (lf 16846315707) (lf 16846315707))) (node (node (lf 100617059377319) (lf 981890282822516800) (lf 6936804531906789441586) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 927836086473392172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 14966980688) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8707800028486463782924) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 1044912086343974924) (lf 90117)) (node (lf 100617059360903) (lf 116553870278691) (lf 8560136024794692288562) (lf 100617059360903)) (node (lf 40136939708425) (lf 1080958476085690412) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1564764) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3195205) (lf 1098959680724205588) (lf 11476770955)) (node (lf 129754989961386) (lf 95662343831568) (lf 8560226106682844512324) (lf 129754989961386)) (node (lf 131405532717199) (lf 1080980466318344244) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144620) (lf 1062960575552520266) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 1098987168514752548) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 8855274910680699322396) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 105013293342740) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272185396) (lf 134148203511816) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 846764701413228692) (lf 92369916067880) (lf 111063023042616) (lf 846764701413228692)) (node (lf 11658617006051033448476) (lf 9150449844055423057960) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1126021967331868874) (lf 945837291984273428) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846332093) (lf 1099008059235991560) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 1335435) (lf 3522845) (lf 93468420816916) (lf 1335435)) (node (lf 57728185999397) (lf 981901277938794580) (lf 1044932977064902706) (lf 57728185999397)) (node (lf 57730333745161) (lf 9150666019036560490540) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1044940128856637490) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3359055) (lf 936842186350477348) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 123151745351696) (lf 1062958370959065158) (lf 1071961176664260750)) (node (lf 53331750412305) (lf 9150548930943806783542) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 127556167467096) (lf 16175194287) (lf 16175194287))) (node (node (lf 1761431) (lf 3424633) (lf 1099008059235991588) (lf 1761431)) (node (lf 66524279136309) (lf 6715389554328785485864) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470319301) (lf 108858027065352) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 720904) (lf 16712130803) (lf 16712130803))) (node (node (lf 1564833) (lf 981879287706239020) (lf 129754989428796) (lf 1564833)) (node (lf 1564859) (lf 8265105207707556298792) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 108858027065380) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 936825693676011532) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 7305712375291212873748) (lf 10000375941)) (node (lf 102816082665643) (lf 756690501989793808) (lf 8707800052675719594040) (lf 102816082665643)) (node (lf 6241787979) (lf 9150539919346505515054) (lf 6241787979) (lf 6241787979)) (node (lf 108807751456828358694338600) (lf 1044940129527726140) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892706439) (lf 3178841) (lf 828760191729549348) (lf 13892706439)) (node (lf 1089973376418857106) (lf 7822176177757792567324) (lf 127550328897624) (lf 1089973376418857106)) (node (lf 131956429430990) (lf 7896161332227578953792) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192107217) (lf 891789696731021320) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107144219) (lf 100066497314832) (lf 8707800042780114944038) (lf 6107144219)) (node (lf 16711688377) (lf 8264925063722461151272) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215052822) (lf 76972189581324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 882808885621522440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319069) (lf 102265520603188) (lf 114362765934666) (lf 1319069)) (node (lf 680003) (lf 819749693805723692) (lf 680003) (lf 680003)) (node (lf 106390194929471083827036192) (lf 91265841201190) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 114358605185036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 891803995751956615) (lf 3506487) (lf 7453376399873705295892) (lf 891803995751956615)) (node (lf 33538124898341) (lf 963862685005709328) (lf 1044938474623008828) (lf 33538124898341)) (node (lf 6241689613) (lf 1008911876090232884) (lf 6241689613) (lf 6241689613)) (node (lf 7315742795) (lf 1098986074036666436) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3490145) (lf 1062950674377408548) (lf 12013707411)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 64325255864341) (lf 64325255864341)) (node (lf 133604958691475) (lf 1080981565829988424) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896979) (lf 1062930883167813640) (lf 7986896979) (lf 7986896979))) (node (node (lf 51129237020685) (lf 864780749122306076) (lf 801734198334734378) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 7822239234749645635624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66526963769429) (lf 76972190007308) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 1062958370958917640) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274414894044227608610) (lf 864793393975787578) (lf 134154512400466) (lf 88255274414894044227608610)) (node (lf 47833655336967) (lf 9150404810258172526636) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925351) (lf 13154902084) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 882782498684698636) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 90119) (lf 3490065) (lf 9932406804) (lf 90119)) (node (lf 8486322024707362447522) (lf 117660831105096) (lf 8707746006181656166450) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 8043708252224643252268) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 15570108511) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3162439) (lf 765703198936973348) (lf 11476885643)) (node (lf 129754989961356) (lf 4832264208) (lf 9002956971651933814852) (lf 129754989961356)) (node (lf 8781650092566125297806) (lf 1008926169741606964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 114355585351760) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 3457393) (lf 114355115524132) (lf 117108525670547)) (node (lf 135802102669463) (lf 8855301932278463594524) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672078421) (lf 6375637000) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114419) (lf 936839987327189000) (lf 16712114419) (lf 16712114419))) (node (node (lf 270363) (lf 1008898686447255592) (lf 12348784696) (lf 270363)) (node (lf 12685107373) (lf 981877083783888936) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1044940126843371540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248919741) (lf 666609716570521612) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 103364025614356) (lf 7158066364012550996100)) (node (lf 10920940896786378424328) (lf 1117009268907638868) (lf 7231970454783723536440) (lf 10920940896786378424328)) (node (lf 6107553867) (lf 1116988373152989230) (lf 6107553867) (lf 6107553867)) (node (lf 16577781959) (lf 101161445818424) (lf 16577781959) (lf 16577781959))) (node (node (lf 94568470126730) (lf 3490127) (lf 12348489764) (lf 94568470126730)) (node (lf 32439284441139) (lf 1008919572671741968) (lf 936859779073704010) (lf 32439284441139)) (node (lf 5436416017) (lf 8043645209526441345082) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 127550328922204) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642887) (lf 3539321) (lf 103365233573926) (lf 14429642887)) (node (lf 35737953542185) (lf 7600833269868454576168) (lf 35737953542185) (lf 35737953542185)) (node (lf 134154714497220) (lf 114355585286152) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880279) (lf 16375513096) (lf 16577880279) (lf 16577880279))) (node (node (lf 1826971) (lf 1116987276527599660) (lf 114362363281476) (lf 1826971)) (node (lf 11806208975238779568160) (lf 8855419032465845207080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778319) (lf 114355585286180) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 1062926485121433612) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3359023) (lf 801722103706828820) (lf 1105927)) (node (lf 129205167038635) (lf 85766739034128) (lf 1062950674377703480) (lf 129205167038635)) (node (lf 7315480645) (lf 954863182198259764) (lf 7315480645) (lf 7315480645)) (node (lf 136905372803301) (lf 891820491177246788) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361882121) (lf 3342681) (lf 909824986230177828) (lf 44531361882121)) (node (lf 64325255864371) (lf 8855193845887406506012) (lf 1099008059235991640) (lf 64325255864371)) (node (lf 50033618231379) (lf 8265123235300205346880) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347153) (lf 1044912086343319560) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537361555) (lf 113260637044752) (lf 101166478721066) (lf 10537361555)) (node (lf 33539064487979) (lf 837761893560385576) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553951430) (lf 9396019212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 1044938474622779400) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1843361) (lf 123156241842228) (lf 129755928952906) (lf 1843361)) (node (lf 1728707) (lf 927836086473228332) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 860290894329774122) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657969249) (lf 129751768203276) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40134926016521) (lf 3506491) (lf 9002902902068126203924) (lf 40134926016521)) (node (lf 59927477723179) (lf 1116985074618007568) (lf 9003074060844199149628) (lf 59927477723179)) (node (lf 12249052440094292082700) (lf 116553870278708) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16846266603) (lf 108864469663814) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 3195235) (lf 103360267517988) (lf 12013756563)) (node (lf 64324987297813) (lf 7822203199355556839452) (lf 64324987297813) (lf 64324987297813)) (node (lf 8043744303020015894674) (lf 1080987063388209224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 294920) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127537679366701088780) (lf 981874339434151964) (lf 103366038880306) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 7084387486198430908456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210438565960) (lf 1062926485121916940) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8255266907) (lf 1062960569982205960) (lf 8255266907) (lf 8255266907))) (node (node (lf 1368103) (lf 981886984287633466) (lf 16375513176) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8043618180232095678508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 13288333382) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 891789698207891468) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 909808493555646484) (lf 1138821)) (node (lf 1384489) (lf 136347495497763) (lf 909824987438334002) (lf 1384489)) (node (lf 57729796874309) (lf 8043735273822407524396) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 16375513183) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559947) (lf 3424585) (lf 909818389160312868) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 131948911951888) (lf 1098986069003272260) (lf 11142328850567594852366)) (node (lf 5436465225) (lf 1117024657037197364) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218402152620) (lf 1062963868517261392) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 954848892909928580) (lf 3178869) (lf 1098992666072973348) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1008892084880998428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 778248) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712114389) (lf 11408850952) (lf 16712114389) (lf 16712114389))) (node (node (lf 221199) (lf 783720904101576748) (lf 107764756545596) (lf 221199)) (node (lf 12953559197) (lf 7822347321140702724136) (lf 12953559197) (lf 12953559197)) (node (lf 6241869909) (lf 1564708) (lf 6241869909) (lf 6241869909)) (node (lf 140754267570364) (lf 765688905285795852) (lf 140754267570364) (lf 140754267570364)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 114359142055956) (lf 2483101701)) (node (lf 15570641062) (lf 1117010366271782998) (lf 9002857885863061717048) (lf 15570641062)) (node (lf 129207314800843) (lf 7822284274044454305838) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 1098983324787834936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973579) (lf 3277139) (lf 13556596772) (lf 1140973579)) (node (lf 63225878437907) (lf 1080987063388209168) (lf 1062960569982353482) (lf 63225878437907)) (node (lf 62128917192777) (lf 1116994970222919738) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1062977062656868447) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101165808402580) (lf 3359103) (lf 134151559610406) (lf 101165808402580)) (node (lf 11511056563710617616424) (lf 8264916056523206393896) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1098995421161226388) (lf 12818546696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 97862709297160) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140627507527822) (lf 864786796906020910) (lf 129755526299716) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 9150666016837537234984) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 12818546724) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 93467883945996) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 8707691946493453205524) (lf 4764803079)) (node (lf 129204361715851) (lf 783718697226534928) (lf 882808886963765308) (lf 129204361715851)) (node (lf 7315480589) (lf 954865381221548084) (lf 7315480589) (lf 7315480589)) (node (lf 1117024664621465828) (lf 1004417079266902084) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10035389081661512728584) (lf 3178845) (lf 1044932977064558628) (lf 10035389081661512728584)) (node (lf 29140480991253) (lf 6715389547731715719196) (lf 29140480991253) (lf 29140480991253)) (node (lf 102157552558725185994768402) (lf 981897974504865864) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1085498367919587536) (lf 747678904554258440) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12550627475) (lf 123156241842192) (lf 114360618450986) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 954855485616848936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 891817738975625228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 936856480001851400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 352291) (lf 837769597188259894) (lf 13959397456) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1008900880973856812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1044940128319766570) (lf 942187) (lf 942187)) (node (lf 2105585) (lf 9002812825677532119052) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205152083120300038) (lf 3375425) (lf 936830092259754004) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 864785690750451728) (lf 8707755023276515573828) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 136347495497780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1044943972181205062) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3342691) (lf 936856480001851428) (lf 1220629)) (node (lf 1499191) (lf 963856087936040988) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8265096221399022469198) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 107756703219720) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386186389) (lf 774711505823563816) (lf 11946098738) (lf 103914386186389)) (node (lf 35738222026781) (lf 8855274917277769089064) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278219) (lf 765693306889125908) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056411) (lf 1062963868517138440) (lf 2056411) (lf 2056411))) (node (node (lf 56628540203047) (lf 105564055601216) (lf 129757942218856) (lf 56628540203047)) (node (lf 1035945575865442498) (lf 8043645201829859950636) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 13959299135) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 909804096717406220) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1062930883167944724) (lf 1138823)) (node (lf 31338833174537) (lf 1008919577168183374) (lf 9002947954557074407474) (lf 31338833174537)) (node (lf 57729259970569) (lf 9150548925446248644652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3293515) (lf 1062940778772611108) (lf 1946296333)) (node (lf 131403384971407) (lf 105557948629008) (lf 936857580050448454) (lf 131403384971407)) (node (lf 53331750412361) (lf 9150449851752004452406) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 1044950569250971730) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 3342709) (lf 134148203937828) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8265123215508996046876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 105015977410568) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 12616957960) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614215221262) (lf 864785697394393132) (lf 115461338054716) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8265096200508301541416) (lf 516155) (lf 516155)) (node (lf 53332555767837) (lf 105015977410596) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 846753699786424332) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 129752305074196) (lf 4630618117)) (node (lf 1400875) (lf 1080983768276009050) (lf 8707746009480191049784) (lf 1400875)) (node (lf 1053955576127045770) (lf 7822347324439237607470) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 909830485197799484) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 3424597) (lf 753700) (lf 5301985295)) (node (lf 133603213631667) (lf 6715371533333206204444) (lf 1098992666073038928) (lf 133603213631667)) (node (lf 132506252353743) (lf 963875879145504832) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577380161132323242064) (lf 76968229961736) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12349341846) (lf 92369915805712) (lf 7674728331454972461094) (lf 12349341846)) (node (lf 136901614297257) (lf 7084333443002902364200) (lf 136901614297257) (lf 136901614297257)) (node (lf 48934106488855) (lf 129755190755336) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621122665) (lf 936849882931986440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6509830173) (lf 981880387217866798) (lf 13288308806) (lf 6509830173)) (node (lf 1153027620231119008) (lf 7084333445201925619756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106390194929471084095537232) (lf 129755190755364) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 103363488743436) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 9002857866071852417044) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 864783491727163408) (lf 936852082760745020) (lf 8633859947400709554314)) (node (lf 7315628113) (lf 1116994970222805044) (lf 7315628113) (lf 7315628113)) (node (lf 1117024664621465768) (lf 1044942872669577284) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570207763) (lf 3375457) (lf 909828284765110308) (lf 5570207763)) (node (lf 33538930286613) (lf 7600833263271384809500) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410953392339) (lf 1008922871206674504) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 846758097832804360) (lf 1990771) (lf 1990771))) (node (node (lf 14698373275) (lf 774708756574732316) (lf 127554758180906) (lf 14698373275)) (node (lf 103916399583387) (lf 1080956277062271016) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348809) (lf 1004413776973873164) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284712) (lf 1098986069003108360) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1466531) (lf 927841589735833654) (lf 14093582418) (lf 1466531)) (node (lf 125357547602052) (lf 819749695013699628) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 12819251250) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 846753701665669132) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 5033287691) (lf 3506497) (lf 945837291782946836) (lf 5033287691)) (node (lf 130304812884139) (lf 981879282806915088) (lf 909834883042984004) (lf 130304812884139)) (node (lf 131405666967751) (lf 1117005965339246644) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 945866978798223434) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182836931262867980292) (lf 3309929) (lf 909835981346619428) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 1116978477548339228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 9150548947436481200212) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 5905874952) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638221) (lf 92363473453096) (lf 134152364916786) (lf 103914654638221)) (node (lf 35738221977645) (lf 7896071247040891846696) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357895706) (lf 882786897200971796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 134148203937800) (lf 16846250203) (lf 16846250203))) (node (node (lf 96218610196615) (lf 1008911880586788928) (lf 8707691962986127622194) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 954857684640268332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 14094426194) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 76971988680716) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 1062926485121892364) (lf 155653)) (node (lf 127005875364007) (lf 116559171977288) (lf 9002857882564526833714) (lf 127005875364007)) (node (lf 48933703852103) (lf 1116987273641525292) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 778332) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3260741) (lf 8707908119275567382548) (lf 13624254603)) (node (lf 129753983303820) (lf 954858784151683088) (lf 8707800059272789360708) (lf 129753983303820)) (node (lf 131405532684431) (lf 1117009263874179124) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 1062960569982378058) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981059645553156100) (lf 3285391) (lf 111056580591652) (lf 10182981059645553156100)) (node (lf 135802102669491) (lf 864776895194464284) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 76972189384712) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 11140382728) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 846764701413228684) (lf 107213658587176) (lf 114361557975096) (lf 846764701413228684)) (node (lf 106115557187757) (lf 927833887450136616) (lf 106115557187757) (lf 106115557187757)) (node (lf 999919527894007962) (lf 81370236518420) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846266557) (lf 666609713080860684) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 1597579) (lf 3359007) (lf 8707628896098669903892) (lf 1597579)) (node (lf 57727112224777) (lf 1008922875703066708) (lf 1098976173398655026) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 95662343880750) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1098983324385181746) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 3408207) (lf 93464394285092) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 131948912115728) (lf 1098987168514900038) (lf 1071961176664227982)) (node (lf 62127843434513) (lf 9150593966940080570422) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 127550328922200) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 3449251) (lf 93469628776486) (lf 12282159251)) (node (lf 35737953558569) (lf 6862963506918730334248) (lf 35737953558569) (lf 35737953558569)) (node (lf 117112149942421) (lf 111063492804616) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 753672) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269911) (lf 1008900885470511148) (lf 134153036005436) (lf 1269911)) (node (lf 1564855) (lf 8855401018067335692328) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 111063492804644) (lf 794719) (lf 794719)) (node (lf 974959) (lf 76971719819276) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 7453286327881157722132) (lf 13221601413)) (node (lf 96218878664843) (lf 774704900767711248) (lf 9002947957855609290808) (lf 96218878664843)) (node (lf 7315529803) (lf 837769590141796404) (lf 7315529803) (lf 7315529803)) (node (lf 136905372803303) (lf 1044938474623066172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892968591) (lf 3211609) (lf 846774590507466788) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 7895963154052764991516) (lf 134148203970648) (lf 8929061901273685835922)) (node (lf 131956429430990) (lf 9150539929242110165056) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074449) (lf 909804095508938760) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959644179) (lf 102265520603152) (lf 1044926379995136038) (lf 3959644179)) (node (lf 16711622825) (lf 8855220874082240544808) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 860280996711710732) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 891816085010481160) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12953329821) (lf 105564055535668) (lf 13556711498) (lf 12953329821)) (node (lf 1614019) (lf 837764092583641132) (lf 1614019) (lf 1614019)) (node (lf 140752589668560) (lf 12819185706) (lf 140752589668560) (lf 140752589668560)) (node (lf 8658034801) (lf 9395961868) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40133315338247) (lf 3211577) (lf 891794095985967124) (lf 40133315338247)) (node (lf 24741897609229) (lf 981877083783626768) (lf 1062952873400926268) (lf 24741897609229)) (node (lf 7315431437) (lf 1080969471201902644) (lf 7315431437) (lf 7315431437)) (node (lf 7315742763) (lf 909835989198389318) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3514795) (lf 1098979471933243428) (lf 14161191059)) (node (lf 33538661720085) (lf 8855211860285916020764) (lf 33538661720085) (lf 33538661720085)) (node (lf 133605361377491) (lf 1117010363385823304) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1098959680723648520) (lf 7718199347) (lf 7718199347))) (node (node (lf 51131384569877) (lf 89620667236380) (lf 7674692304856976687146) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 7896026211044618059816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865737) (lf 76972190040076) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410180968632) (lf 1098987168514752520) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88255274378863047984037892) (lf 107214866546746) (lf 753752) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 7084387488397454164012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 13154115652) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 882782498953134092) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3522833) (lf 801722100888141844) (lf 155655)) (node (lf 8486285992611741450374) (lf 119859854393416) (lf 891810588660383794) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 8265069181109560524844) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 15839256684) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624369291) (lf 3211591) (lf 11140382756) (lf 13624369291)) (node (lf 1433647) (lf 113254932578320) (lf 107758314258500) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1117012562409111604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 114362027835472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537312389) (lf 3482023) (lf 114355383959588) (lf 10537312389)) (node (lf 100617327796375) (lf 927827290380369948) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076821) (lf 105014769303560) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320661) (lf 91265639432200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 270359) (lf 1008898681950724136) (lf 127555697705016) (lf 270359)) (node (lf 12685107357) (lf 1008898681950765096) (lf 12685107357) (lf 12685107357)) (node (lf 53332555817045) (lf 1044916484390510612) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443613373) (lf 8559955859918876213260) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1089541) (lf 3195173) (lf 107762072190996) (lf 1089541)) (node (lf 128105521160359) (lf 1008923975214694486) (lf 7674692312553558081592) (lf 128105521160359)) (node (lf 7181295691) (lf 7822239238048180518958) (lf 7181295691) (lf 7181295691)) (node (lf 16577781927) (lf 101161445851192) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 3539279) (lf 12616957988) (lf 774704907278172292)) (node (lf 30240126951443) (lf 1008923970718318608) (lf 8707800062571324244042) (lf 30240126951443)) (node (lf 7584096337) (lf 8265006138411358617658) (lf 7584096337) (lf 7584096337)) (node (lf 16040714415) (lf 129749620613212) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429905047) (lf 3187075) (lf 114360350015526) (lf 14429905047)) (node (lf 66524816023605) (lf 7822194198753371848744) (lf 66524816023605) (lf 66524816023605)) (node (lf 117112082825364) (lf 115455096930312) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577880247) (lf 882803388063301640) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237135) (lf 95668450787374) (lf 13154058308) (lf 1237135)) (node (lf 11806492703664705601592) (lf 9150566937645734903848) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 115461539381284) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 1098955282677268492) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 8560090972305744085012) (lf 1006706695)) (node (lf 129204227498123) (lf 954848888546885648) (lf 8707908139066776682552) (lf 129204227498123)) (node (lf 5033730061) (lf 1008906378532012084) (lf 5033730061) (lf 5033730061)) (node (lf 132506789388457) (lf 891820484734795844) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82209907356971112272592904) (lf 3359067) (lf 936846584397053988) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 9150341751067296202780) (lf 9003074085033454960744) (lf 33538661834789)) (node (lf 63228026200147) (lf 8855446067257749012544) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419314385) (lf 1062926485121237000) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537361547) (lf 116559171977232) (lf 103365502009386) (lf 10537361547)) (node (lf 32439015923739) (lf 864783491727261736) (lf 32439015923739) (lf 32439015923739)) (node (lf 999917328870719638) (lf 882810539720867852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 1098981670956531720) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15101075617) (lf 131952334995508) (lf 134153975529546) (lf 15101075617)) (node (lf 1613893) (lf 954857684640104492) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 882798991828877354) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 134149814779916) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740205138888510980100) (lf 3178813) (lf 909808494495481876) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 94561490010128) (lf 7674737355146901635140) (lf 59926403964941)) (node (lf 12249124504285802430476) (lf 117653516124212) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15906726091) (lf 108858027212870) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161240211) (lf 3228003) (lf 1044938474622779428) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 837755296490618908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 1117015860944044104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 97859890610184) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736280084) (lf 1008895937198424092) (lf 107764085456946) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 837761894499958824) (lf 1548349) (lf 1548349)) (node (lf 12691900403601495457864) (lf 1062972117002059788) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8255135803) (lf 1098989367538040840) (lf 8255135803) (lf 8255135803))) (node (node (lf 30239724216359) (lf 1008908582051905594) (lf 15570108508) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 8264979109117012951084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 13557555274) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 8560181039900245147660) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 936830091722522644) (lf 1204357)) (node (lf 31338833174565) (lf 136350381572168) (lf 9002920932959310135346) (lf 31338833174565)) (node (lf 44535120437257) (lf 8265096202707324796972) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 860290894866645042) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957195) (lf 3457353) (lf 936839987327189028) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 136347495333904) (lf 1062957271447470148) (lf 11142328850567594819598)) (node (lf 6510223439) (lf 864791188845625398) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 115455096979538) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3195253) (lf 6174736420) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1116978477548503068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 105015306240008) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 1098971775351734280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 188431) (lf 94568939159596) (lf 108864268189756) (lf 188431)) (node (lf 12684992669) (lf 8265069178910537269288) (lf 12684992669) (lf 12684992669)) (node (lf 51133398294557) (lf 778276) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754267504828) (lf 9395535884) (lf 140754267504828) (lf 140754267504828)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 9932832788) (lf 4630585349)) (node (lf 127555698237606) (lf 1117010368419266646) (lf 7305793459875714990136) (lf 127555698237606)) (node (lf 129206509461643) (lf 927837185985019950) (lf 129206509461643) (lf 129206509461643)) (node (lf 66527500755017) (lf 882810542942093372) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140973575) (lf 3293523) (lf 13959299108) (lf 1140973575)) (node (lf 92484965266054652776169490) (lf 6346436651858344083484) (lf 114355384025168) (lf 92484965266054652776169490)) (node (lf 53331750363153) (lf 8265105217603160948794) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 1099005865245966440) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10738647188) (lf 3383707) (lf 8560118003799113007142) (lf 10738647188)) (node (lf 12953526455) (lf 8855211866882985787432) (lf 12953526455) (lf 12953526455)) (node (lf 134154714382484) (lf 6376095752) (lf 134154714382484) (lf 134154714382484)) (node (lf 9150697582724241866934) (lf 1098976173398310920) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1318945) (lf 954858789453594670) (lf 134153572876356) (lf 1318945)) (node (lf 869299194305118368) (lf 783720896652492844) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 6376095780) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 9002776796880513089548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764852231) (lf 3227955) (lf 7674692292762348781588) (lf 4764852231)) (node (lf 129205167022219) (lf 92362466721808) (lf 8560172059089269456956) (lf 129205167022219)) (node (lf 6241787973) (lf 963872580610506804) (lf 6241787973) (lf 6241787973)) (node (lf 9150666052579048063144) (lf 107758515585092) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389081661512712200) (lf 3293533) (lf 1062947375842476068) (lf 10035389081661512712200)) (node (lf 64324987412517) (lf 6862963500321660567580) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438002440724053245970) (lf 1008919572671742024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837136) (lf 765693303332175880) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14698111123) (lf 131952334995472) (lf 115460130095146) (lf 14698111123)) (node (lf 103916399648939) (lf 963862685005807656) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287348821) (lf 891789698409218060) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956283577) (lf 107758045659144) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 417827) (lf 864791194952532022) (lf 127557308317776) (lf 417827)) (node (lf 125908377182341) (lf 1080958476085526572) (lf 125908377182341) (lf 125908377182341)) (node (lf 942115) (lf 1044928579018416170) (lf 942115) (lf 942115)) (node (lf 2105569) (lf 828739303156154380) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9740205152083120300036) (lf 3408193) (lf 8707800032884510294036) (lf 9740205152083120300036)) (node (lf 59927477723149) (lf 94562832187408) (lf 9002902928456405270596) (lf 59927477723149)) (node (lf 114912858300615) (lf 954876376337989684) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 1062958370959122502) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004465171) (lf 3178857) (lf 107758045659172) (lf 29139004465171)) (node (lf 31339772796967) (lf 981870486713958428) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076883) (lf 8043744299713359953998) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 108856349065224) (lf 16846315699) (lf 16846315699))) (node (node (lf 103914386186381) (lf 783718705078321192) (lf 11946131506) (lf 103914386186381)) (node (lf 33539064504365) (lf 9150422822457658785832) (lf 33539064504365) (lf 33539064504365)) (node (lf 67626206978123) (lf 9932890132) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056379) (lf 6174736392) (lf 2056379) (lf 2056379))) (node (node (lf 88859811084653856798556166) (lf 927847087293972544) (lf 134155988795496) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 8265006130714777223212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 13960208464) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8707773006888699510796) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1098959680723779604) (lf 1204359)) (node (lf 57728185999399) (lf 1080977171206242382) (lf 945853784457363506) (lf 57728185999399)) (node (lf 57730333810761) (lf 8265123224305089069100) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 945860937054306354) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020038157) (lf 3342667) (lf 11408850980) (lf 3020038157)) (node (lf 131403384938639) (lf 1116998268757737488) (lf 8560226107782356140102) (lf 131403384938639)) (node (lf 62127843434569) (lf 1008906378532159542) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 1062964973599031378) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237139) (lf 3252619) (lf 127550328897572) (lf 1237139)) (node (lf 1515577) (lf 9150666010240467468316) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 107764957872136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 13153894408) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319067) (lf 94568939323436) (lf 12617187388) (lf 1319067)) (node (lf 516151) (lf 8855392010868080934952) (lf 516151) (lf 516151)) (node (lf 6510321693) (lf 107764957872164) (lf 6510321693) (lf 6510321693)) (node (lf 1056879) (lf 882782497342259212) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 134150351650836) (lf 2483200005)) (node (lf 32438747504683) (lf 1080987066810892384) (lf 9002902921859335503928) (lf 32438747504683)) (node (lf 1053962173196812426) (lf 7896161322331974303790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129453998121) (lf 105015977639996) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 3359063) (lf 15570108452) (lf 11745222795)) (node (lf 837769598262853778) (lf 6862945485923151052828) (lf 115454895652946) (lf 837769598262853778)) (node (lf 131956429430990) (lf 981890277923422272) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577380161132323209296) (lf 747674506507681800) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12349341844) (lf 94568939094032) (lf 9002902911963730853926) (lf 12349341844)) (node (lf 16711622839) (lf 783718698971414568) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 129749620613128) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 101160975794184) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 4362346513) (lf 1008901984982138926) (lf 127556637229126) (lf 4362346513)) (node (lf 565315) (lf 783720897994670124) (lf 565315) (lf 565315)) (node (lf 106389051217826615441096736) (lf 129749620613156) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 107761535320076) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 7748515297854340235284) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 92363808899088) (lf 8560226102284798001212) (lf 8633913990596238000266)) (node (lf 6241787917) (lf 105557948629044) (lf 6241787917) (lf 6241787917)) (node (lf 1117024664621449384) (lf 1062957277017636932) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5570453523) (lf 3408225) (lf 936849882931986468) (lf 5570453523)) (node (lf 64325524332597) (lf 7822194192156302082076) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605092925651) (lf 1117009263874179144) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255348851) (lf 936830091722391560) (lf 8255348851) (lf 8255348851))) (node (node (lf 8043618171440365453450) (lf 783715955829489692) (lf 129753781469226) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 1116985074618105896) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526963769431) (lf 936853735249412108) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 936857579513495560) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29140078370853) (lf 1008906383028650038) (lf 14093615186) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 7600878308063751618604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 12819300408) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 9002857861673805905932) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033517067) (lf 3522881) (lf 81370035191828) (lf 5033517067)) (node (lf 130303739125901) (lf 1008900880973791248) (lf 8707773037675025088580) (lf 130303739125901)) (node (lf 114912858267791) (lf 963886874261880884) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 111057050468426) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046450943836164) (lf 3342697) (lf 108857557303332) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 7084387479601361141788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 9150593983432754987092) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 6174310408) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 103914386137229) (lf 819747502097350696) (lf 103366441533496) (lf 103914386137229)) (node (lf 35738221977629) (lf 8043645199630836695080) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003407855819) (lf 891794096455729172) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 127550328897544) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005338443943) (lf 1080969474624847936) (lf 9002839868166017318962) (lf 127005338443943)) (node (lf 44535120453701) (lf 963864884029227052) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 14093639762) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1044912086343942156) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3408145) (lf 9003056020057410568204) (lf 286725)) (node (lf 127005338427527) (lf 116561319460936) (lf 7305793456577180106802) (lf 127005338427527)) (node (lf 57729796874311) (lf 7822347323339725979692) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 1826908) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3293509) (lf 9003056024455457079316) (lf 11476787339)) (node (lf 1062952877763674252) (lf 100059182432272) (lf 945863679793578052) (lf 1062952877763674252)) (node (lf 8781650092566125297862) (lf 1008923970718318644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 1062972121162809418) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312403) (lf 3375473) (lf 1062960569982205988) (lf 10537312403)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 81370235961352) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724904574675183108148) (lf 828753594659684360) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 954855490918711336) (lf 115461069619256) (lf 846763051944411276)) (node (lf 12953559227) (lf 954855485617012776) (lf 12953559227) (lf 12953559227)) (node (lf 1126021967331868826) (lf 105013293318164) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17248985325) (lf 81373255860236) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1335443) (lf 3490079) (lf 97866467393556) (lf 1335443)) (node (lf 57728185999369) (lf 1008922877850550356) (lf 9003056040948131495986) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 954858784151732270) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 882806688410271800) (lf 16040911047) (lf 16040911047))) (node (node (lf 85771370446980) (lf 3440975) (lf 93464662720548) (lf 85771370446980)) (node (lf 8781505959233624260750) (lf 136347495497744) (lf 8707908146763358076998) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 864793387868880954) (lf 6510223433) (lf 6510223433)) (node (lf 16040943791) (lf 129749620613208) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642899) (lf 3473785) (lf 97867675353126) (lf 14429642899)) (node (lf 66524816023607) (lf 7084324435803647606824) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470319253) (lf 111057050353672) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 15570108424) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269903) (lf 1008913530458210348) (lf 108864805060676) (lf 1269903)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 111057050353700) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 76971988254732) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 7674647256766074994708) (lf 13221666949)) (node (lf 129204361732267) (lf 85765396856848) (lf 1044936275599753272) (lf 129204361732267)) (node (lf 5436432397) (lf 864791188308672564) (lf 5436432397) (lf 5436432397)) (node (lf 132506789404841) (lf 1062954528037240892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927837190347636870) (lf 3277145) (lf 882803388063301668) (lf 927837190347636870)) (node (lf 33538930286643) (lf 8043537106642709839900) (lf 1062977062656868440) (lf 33538930286643)) (node (lf 16107962577) (lf 8265105220901695832128) (lf 16107962577) (lf 16107962577)) (node (lf 141303419347177) (lf 76971719622664) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6107127819) (lf 105564055535632) (lf 9003074048749571244070) (lf 6107127819)) (node (lf 1116998273120780456) (lf 9150368779262130241576) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 118211661586583) (lf 765688908842614796) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 936852081955274760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15100813469) (lf 13086818356) (lf 13556744266) (lf 15100813469)) (node (lf 1630403) (lf 864785690750517292) (lf 1630403) (lf 1630403)) (node (lf 123709957996704) (lf 11409285162) (lf 123709957996704) (lf 123709957996704)) (node (lf 8658034785) (lf 9395994636) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541129293829) (lf 3359035) (lf 8560181044298291658772) (lf 22541129293829)) (node (lf 59926403964965) (lf 1008898681950502928) (lf 1098981670956761148) (lf 59926403964965)) (node (lf 7315628045) (lf 1116998268757737524) (lf 7315628045) (lf 7315628045)) (node (lf 7181262891) (lf 936857586962661446) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013723795) (lf 3539297) (lf 936852081955274788) (lf 12013723795)) (node (lf 64325524299813) (lf 9150359765465805717532) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953375891) (lf 1008926169741606984) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 91262015537160) (lf 16577896691) (lf 16577896691))) (node (node (lf 51131384569869) (lf 927831143905607708) (lf 9003074050948594499626) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8264961092519480180776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769417) (lf 1044912086343999500) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 111056580591624) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414891845003001860) (lf 927843788759089210) (lf 15570108504) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 837764093523214380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 14966882372) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 846758097832935444) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 123156241842248) (lf 891810588928819250) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 8855364991469339918380) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 15838576735) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3260743) (lf 828753594659684388) (lf 13624500363)) (node (lf 25841409253391) (lf 116553870114832) (lf 1044942872669519940) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1080987063388209204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177901) (lf 114355585384528) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295474325) (lf 3506545) (lf 1044949469739221028) (lf 14295474325)) (node (lf 135801968418983) (lf 963856087936204828) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610181) (lf 93464864047112) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 1044926379994693640) (lf 16443662549) (lf 16443662549))) (node (node (lf 270351) (lf 1080956280485314600) (lf 129754720993336) (lf 270351)) (node (lf 106115557073053) (lf 1080956277062434856) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321755) (lf 1062954525352886292) (lf 6510321755) (lf 6510321755)) (node (lf 140754267570412) (lf 9002677717688710758412) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 872488965) (lf 3227941) (lf 108861583835156) (lf 872488965)) (node (lf 12349415590) (lf 1008923977362178134) (lf 846777890921480248) (lf 12349415590)) (node (lf 7181393995) (lf 7822257252446690033710) (lf 7181393995) (lf 7181393995)) (node (lf 15503777959) (lf 1044940129259290680) (lf 15503777959) (lf 15503777959))) (node (node (lf 94568470126724) (lf 3162451) (lf 13153894436) (lf 94568470126724)) (node (lf 63225610018867) (lf 1008926169741606928) (lf 1062960569982320714) (lf 63225610018867)) (node (lf 6510223377) (lf 8855301948771138011194) (lf 6510223377) (lf 6510223377)) (node (lf 8855513644349823500462) (lf 134153237332060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416376981) (lf 3219847) (lf 11140792358) (lf 12416376981)) (node (lf 66524279119913) (lf 7895981175048344272936) (lf 66524279119913) (lf 66524279119913)) (node (lf 134154714497172) (lf 12818513928) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577781975) (lf 891810587452260360) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564823) (lf 819750800632234030) (lf 13154091076) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 8855446054063609479208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 115455096930340) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 8560036924712169029644) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 8707664924895688933396) (lf 1543577607)) (node (lf 102816082649227) (lf 1116978477548142608) (lf 9003074058645175894072) (lf 102816082649227)) (node (lf 7315628107) (lf 864793387331960884) (lf 7315628107) (lf 7315628107)) (node (lf 136904835899561) (lf 909834883244310596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10035389073414974177288) (lf 3391835) (lf 97862440861732) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 6420241642551826022428) (lf 33538661834773) (lf 33538661834773)) (node (lf 63228026216531) (lf 9150593972437638709312) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445818464107210014928) (lf 1098955282677071880) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550643867) (lf 117658683621392) (lf 107763548586026) (lf 12550643867)) (node (lf 67623924949035) (lf 92363808997416) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568553951382) (lf 882782499154460684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 891820483057057800) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 303139) (lf 136350381572148) (lf 115462680232016) (lf 303139)) (node (lf 5704851525) (lf 963864884029063212) (lf 5704851525) (lf 5704851525)) (node (lf 942181) (lf 891817740988891178) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 6789203536828359393292) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79791760605864921497911300) (lf 3277117) (lf 8707773011286746021908) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 819749693805658128) (lf 891820484265033796) (lf 33538124849165)) (node (lf 1695823) (lf 123151745351732) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 108858027245638) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 3260771) (lf 1098981670956531748) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 864776894657495068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929206032956583854226) (lf 1117024657037197384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 101158828146696) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280076) (lf 1008913529384468508) (lf 114361155321906) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 7822257249148155150376) (lf 35738222026805) (lf 35738222026805)) (node (lf 12691900407449987498056) (lf 81370236092436) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056435) (lf 114355115524104) (lf 2056435) (lf 2056435))) (node (node (lf 30239321546759) (lf 1080966176089964602) (lf 15838576732) (lf 30239321546759)) (node (lf 127008023109831) (lf 864785691287486508) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 13556768842) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 7674755338759085572108) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 81369766330388) (lf 1335429)) (node (lf 22542605918217) (lf 136352529055816) (lf 936846584934170674) (lf 22542605918217)) (node (lf 57730333745221) (lf 9150539918246993887276) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611204) (lf 882810542271004722) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1946263563) (lf 3162443) (lf 91265639432228) (lf 1946263563)) (node (lf 96218744414351) (lf 864791188308672528) (lf 1098986069003305028) (lf 96218744414351)) (node (lf 7583965263) (lf 7822284278442500816950) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 115455097012306) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175955) (lf 3277173) (lf 127550328864804) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 7896134290838605381660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 97862910623752) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 11945787400) (lf 16443547861) (lf 16443547861))) (node (node (lf 516111) (lf 819749701120606252) (lf 111063291478076) (lf 516111)) (node (lf 864795044787617948) (lf 8855364989270316662824) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241869853) (lf 105015306240036) (lf 6241869853) (lf 6241869853)) (node (lf 137455329968316) (lf 801717702841630732) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 9932865556) (lf 1409392645)) (node (lf 127555698237606) (lf 1008926174237950042) (lf 7674728341350577111096) (lf 127555698237606)) (node (lf 1053962173398212802) (lf 954858784151896110) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500738633) (lf 882808887433527356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3154255887) (lf 3342675) (lf 14093533220) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 6420223628153316507676) (lf 1044949469739286608) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 927847081589669952) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279995991999184976) (lf 1099008064269221996) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 101165808402580) (lf 3506559) (lf 7674692302657953431590) (lf 101165808402580)) (node (lf 136902151184567) (lf 9150359772062875484200) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761367) (lf 127556167467016) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 882806686598234120) (lf 2039929) (lf 2039929))) (node (node (lf 2214830097) (lf 954858784151855150) (lf 114362497499206) (lf 2214830097)) (node (lf 1153027620231151800) (lf 6715398563727063498796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332555800657) (lf 127556167467044) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056383) (lf 97865930522636) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 846758099712180244) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 819747494782369808) (lf 7674737350748855124028) (lf 6862972516324592599178)) (node (lf 7315529797) (lf 1008908577555300404) (lf 7315529797) (lf 7315529797)) (node (lf 1080992019110461608) (lf 107758515617860) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 3342685) (lf 1098976173398310948) (lf 1204243)) (node (lf 64324987412501) (lf 7084324429206577840156) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438020455122562727954) (lf 1117005965339246664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731804368) (lf 801722100888010760) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 136350381572112) (lf 11409227818) (lf 12550627467)) (node (lf 103916399648923) (lf 981877083783725096) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603593) (lf 909832137485139980) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641238713) (lf 1044942872669356040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368227) (lf 100066497462326) (lf 129756331606096) (lf 1368227)) (node (lf 125358554259650) (lf 1116987273641361452) (lf 125358554259650) (lf 125358554259650)) (node (lf 106994141370981130044981282) (lf 1062954526829281322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105537) (lf 9002839847275296391180) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2885787659) (lf 3440961) (lf 9002947938064399990804) (lf 2885787659)) (node (lf 11068532865973856010252) (lf 927836086473162768) (lf 7674755369545411149892) (lf 11068532865973856010252)) (node (lf 131405666967755) (lf 1008919572671742004) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 1098987173548294214) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465157) (lf 3211625) (lf 1062957271447273508) (lf 29139004465157)) (node (lf 30239992635415) (lf 1008892084880834588) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 8265105228598277226574) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 111055640756232) (lf 16309182643) (lf 16309182643))) (node (node (lf 88521223348365) (lf 92362466721827) (lf 127555295051826) (lf 88521223348365)) (node (lf 33539064504349) (lf 864783492264230952) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398212635) (lf 801722103908155412) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 127550328864776) (lf 16846315739) (lf 16846315739))) (node (node (lf 88859811120682653817520134) (lf 963875884313002048) (lf 134156257230956) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 9150449846254446313516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 13959422032) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 936825694213242892) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 91269397528596) (lf 1597575)) (node (lf 57727112241161) (lf 963886879429279828) (lf 97862709608498) (lf 57727112241161)) (node (lf 48933703852041) (lf 8855446056262632734764) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 105015306551346) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 3391821) (lf 828755793682972708) (lf 3020136461)) (node (lf 855780147877691534) (lf 113254932742160) (lf 108857825886278) (lf 855780147877691534)) (node (lf 44535523123217) (lf 1116992771199664182) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194343) (lf 1062964968028889170) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237127) (lf 3375481) (lf 134148203970596) (lf 1237127)) (node (lf 35737953558581) (lf 6420241649148895789096) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 107758515421192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 13288128520) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 927836092177694764) (lf 12617220156) (lf 1319063)) (node (lf 516143) (lf 9150539916047970631720) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 107758515421220) (lf 6241820701) (lf 6241820701)) (node (lf 1056863) (lf 891789696731217932) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 6789203541226405904404) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1117015863829921888) (lf 936849883737489464) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8265096203806836424750) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 105015977672764) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706443) (lf 3424599) (lf 15838576676) (lf 13892706443)) (node (lf 1089973376620322978) (lf 7084306414808068325404) (lf 1098993765584666706) (lf 1089973376620322978)) (node (lf 15034097870) (lf 1008911876090298432) (lf 15034097870) (lf 15034097870)) (node (lf 13577380161132188991568) (lf 9395339272) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1269787) (lf 95668450738192) (lf 9002920926362240368678) (lf 1269787)) (node (lf 12953526441) (lf 7822203205952626606120) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038939215151174) (lf 134153237331976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077753) (lf 1044936275599491080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6509830161) (lf 1080959579020197934) (lf 129755660517446) (lf 6509830161)) (node (lf 581699) (lf 7822203208151649861676) (lf 581699) (lf 581699)) (node (lf 106390194929471084095537184) (lf 134153237332004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 108861046964236) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 882786896731209748) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 927833887449874448) (lf 9002947960054632546364) (lf 8633913991695749628042)) (node (lf 7315529741) (lf 954868679756480564) (lf 7315529741) (lf 7315529741)) (node (lf 1925227) (lf 1062957271447494724) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3440993) (lf 101161244229668) (lf 10134659219)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605361361107) (lf 981902372551442504) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 81369766199304) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286173) (lf 89620667072540) (lf 134151828045866) (lf 1286173)) (node (lf 138001260109995) (lf 7084369471799921393704) (lf 138001260109995) (lf 138001260109995)) (node (lf 66526426882121) (lf 936825694683004940) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 108857557303304) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139809902597) (lf 1080963977066709046) (lf 127557442535506) (lf 29139809902597)) (node (lf 1630279) (lf 7822239236948668891180) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 12819333180) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 7453367388276404027404) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597722763) (lf 3547567) (lf 1044916484390453268) (lf 9597722763)) (node (lf 130304812884109) (lf 1080958476085461008) (lf 936856480538820676) (lf 130304812884109)) (node (lf 131405532717255) (lf 981901273039798324) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194667) (lf 111057050501194) (lf 7584194667) (lf 7584194667))) (node (node (lf 10182981059645553156114) (lf 3178861) (lf 1044943972181000228) (lf 10182981059645553156114)) (node (lf 93696104730989123407757334) (lf 837755297430192156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 8265123247394833252438) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 127550328438792) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6936696433977169445004) (lf 837761900606865448) (lf 107764488110136) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 8265006128515753967656) (lf 35738221912093) (lf 35738221912093)) (node (lf 120410684874907) (lf 909808494965243924) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 1062977062656868360) (lf 16846119099) (lf 16846119099))) (node (node (lf 100616656707719) (lf 1116998271643877440) (lf 7674692309255023198258) (lf 100616656707719)) (node (lf 48933166964805) (lf 981879282807144492) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1564760) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1062926485121859596) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p34957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba106c1d7041949de042843a9937075c64d4ff9a3ae3fbe22591c29fc33fbc9428fe124ed3fbe7f7844d08963fe27f7d2ad08ca3fba888c21722210eee1d083baa69318343ab8654a68f064c06853458ee61e527f0c45308963f829a1c6990d794d0634c81ed0529122e2d980c509154cfe042843ca67b1ddc26f8586a677182c3368692a67316940e093330b824cde43d88e391ca238a99ac39d064a4cce0e083b2a663010c033802aa65f1db40a48350a65b0e8c3be932b8d3a1f02994c5ad0b910f6e02383daa64f1c4c3c953258dee03bc16041898dce17cc3928718830f061c0ce8188a63f0b5c28d80d902054c762fe81e68c3b187402b83eaa62743940379311905a1ffe49787fea61f1a8c36a530b839e0b9c13881e88ecb1dd43e047618eca1eac3b053098fa61e3a97bc22521c94b760cb8880a14f146438350a5839e00e413981e8a143073c173826303d13e9e0e181369f4702940b88177036524761ad81b29203247448047f18fe2245c3834fa18e6604b418b4f9d81b60402012c02500260f6a0f2c03b03a6099430481e49f0b1b1c36087c095d31bd43bf82c291ff141c06d810291db181c17581e891431ccc096854e9137040c44bc83110272414409488d90621fc4409810091171d343a987c0908301141ed483f8d421b523fdc6a305491fd63b985868fdb020c05247eb8b5a172a06fc3c901bd1b76312822d060e017410746d982621b4e09781b281c31b4c3d686d881bf19e4047843a819317e43ff88010fd61fd448a88fb0e0a17443214007800e00143f6406781c2037c0d94009805a002498883c507b600cc30990be805f214c49689128013002405b80c900d2019c05c80b1006600c4017900b261e4c4401986dc89171ab424546dd907e1b7401683c50ff51f9e1e2847507b6176c21d46dd805a029c04180850dba42d413085f7112e42c430c931d111622343f387eb11ea210432193250e7a429244bcb0d15d211ec421c3a7054520fe01686b30cfa02bc41dc17d0f2d20de2d986ad091d1fee08783d88f3305c40bb80a10366037c3fd47978f2e1ea43cc47fb83ae029c015817102ee4b723fcc1db25ed1fb637082b68e7716cc245416b8ff220ea017c0b7019201a403380b9006a00cc0178031005a3e147ce83c502d63e4439d930b1f591cee019802f26123e8c99385d90bee00cc01780351f3a00b47d087e71f4a1cf498f416ba612186c0b588370fce23d49894739926a241a0fac92d112d065e3f3888a82d7001c000861b03e9002605b80c90172064c0c78035006600bc018802d0012001c001815f1f4e065c05780a704c2020c042909d2166199c11f88450fea226c218859702d611b440f890d1141065e98883c51f4e057c0198031005a029c04281970dba407430a83da8dbb00b43599109089e447a359c3c52615065e0198fa702be00b40538083010a1acc018819720151ace33286632141065e7d3815f005a029c0428083015e098405b8033000e000c0cb87e7107e08fc850844f214d065e7d3815f005a029c010930f0bee01a403388f512264ca47d3815f005a029c04180af04c24c3c05b8033000e000c39e8197047e42920cbd30f005a3e9c0af80af04c21cf405380850326063c019802f0062210c3f688ed032e24cc3fd881902d6113c8824633925a20fa0cbc8ff0bee1a0c39c873b0bee06640cb8009000e1acc31987a70dba175a994d31909e6044a993c033005e00d47ce83c5005a0f6a7d3c02f00663e527d0c033005e00d47ce83c511164c747cf806107ee11d47d0844f1f4d4c7e1e2931f09e60f62992c0070006199411f53238f5a1ed43c85321824606ca98fc8f512264c62459c7f111654c760048001263718641f448f78fd623da98cc6430ba21bfa98bc60f26194c563f5888ca62700d4019802f005a3e741e283db0bea18543218fad0e7a3e92987c02d261e4c34988c035006642ba987c03500664c3c30790aea61f00cc85e5309806a00cc017802d26124c347ce4839925e20e2986c3c507b54c2e30a852907b90a7e1d3829ea6133e743078fa890ab215448e8842a60f186c321530581aa4c0e4708809921a2022980c127025600aa092c129024a00aa97fc11f023a00aa1dcc3a107714bf63b981510b0d4bee05b80d299571b5430586d69937018410743b187320ec25b4c0e305812d7e5af832d063e0cac5b44b5f96be326c1908b8296bf0c8c1978b5e97eb3ecc139915c97e73e5485f826d21392fb61398fcc97d72fcc1bd836f17d62fb42c68be897e74bec655837517e616345fa4cab995a163465552fb97e24be61ba8ca8a5ef038c37682c0a5eb067c0d28184a5e7070c978c12102754bbe0a6815108794bb60d081a703094b9e200841b082e3d7a872c1cf03c90b1e16392e725da43bc1649204858f439416e82c705b2435a974d2e905ba0b6486052ed85960b8486252eba15a0b548b552e7a5ce439687282d105ce430a872d0e5059a47f2974d0ab05ce4642973d0d923f20b5491952e3a5c62aac972cceb095e2a92555c4a70956124c55552e3895212b424b8cd4a5c31ec43d792df80b24b7602e81b2a5b70ce40908138a5b301141ee52d78086044a96ac4f70a1241ea969d2d325aa00bc0198f84a5ab4b4c76880391d714b4e0188037007a3aea968c26b04e24272967c1c1075d) (ReplayFast.packedGroup 6 0x20d64388834900721c440147ef91b21fba46ac8d911a9232646c88c8916b236445a48f1921a242a454c90d115122564868894909f24344274849921a212245dc9251175216e492885a917f249445f4893924a224a467c931119d22e649888b8913f24c444f4869926221a242cc93110b123ae49a88ea8fe724d43f948cd926a233245ec9351179228e49a88a290cf24d4433485d926a2172477c905122d231e48288c690df241443748c5925e2312432c92f10c920a64968828873724b41cd48af925a22ba3d3c9370f4d23ae49987a68baf23bc2eb48e991d6175a414c8e90bad209e47985d6904b23c42eb419b904e066a3fbc82903351fce412819a801f1fdc00747ef8fe6003a3f4c7ef001d1f963f4800e87371f94007435187360d421a9c39b06a515e62d385788a7f16a429f45418b5215022a1c5a90a8511ce2d5847289af0f0c26b45bf8b4a16fa2ddc5a50b7516f62d285bca5ab144496a53df878a4f7a9ecc5af27b14f460e093d0a78b0e8c9e247f58b5e1fd29d4c5ad27514b661e292d8a70316c49c053ab83b24eaa9cdc3a327354e8e1e593a2a6cf06fc9b353338f9e4cca9bec66726f94d461e49350a67f0f2499f50a58c064292a01c1c726512ba60ed8ae8a65f0e6c9975277879249da30ec3bf0c390f6e1e283da90830f14420533d8b5e4cf23fdc3a70ff50a861d382a0854f0e9c153448f8b66123a12bc1d904ad096e0ec825a84b3076412c540187924b622c1c5af0b050f661e283d887bb0f141ee43d7878a0f5a21fc3c9087d10e61e48438886f0f2421b4b6983b62da2244c5b30911121e2d98486891b16cc2464315874a0c5218cc3a506310c6e1d2831a89d30f2c274436b87460daa1b2c3a306c90d8e1d18362841f075c107420b83ae082a108c1d7042109760ec825c857b076c15e42c183b60b02278c3cb09e113ae1e584ea8413075c10443f9878e0fe22a9c5b10aa515462d885508a9f16c42a74313874a0c4a18bc3a5062d0b160ed82c4857f076c15f42c383b60b0a12fc1d904bd0fee1e383fa87ef0f1c1fb43f3878e0fca1fac3c707e910ee1e4843a887b0f2421e44ef879613ba2a5c5b10a9515362d8854c876f0e841db43b587420ed22c5c5af0b15161e2d785868b0b16bc2c245898b5e1622977c3c925dd171e2d685c68b8b16b42e253d3867a4f4a9c4c1d927114da60e29368914316c4450532583b64c927d0c3a51f414ffe02293168dbb075c36e46b3808e1aca9fec6a30dad4d7e06c82b726be040a151c209041e18a415153fb81ca044a9fcc03f07a5205646c8815020120f6492883ca7ef048c09a485f924a217a9fac059036500be01782b6a7e71a8c36853f182420d1c09c53ef838604d20bfc14f02fd4fb638283d327d7221c48c53e981b24ed29f3c1c907714f969bb8918a7c701649ea820ca7c318b4312875ca7bf184c1ee53dd839604ea9edc6850d1617ca9ecc1590fe94f5e3e0829d03654f5606080bd00550f4e1de83d2a7a70e943948121062d4f462d287cf0b7d4f3e81b919f02c23f1a82fd05f09f2144c287905ca7970dcc9e5505fa79e141c281905ea79f41e428d9286a79b1dcc3c944ed879613b29e5c59b27594f263058658904706ec473816d10fe208a9d6c1c127594f1e0a4876d099615e29e2c77506c9170e2d285c2a787158c2ac8ba2a783189432c53bf8d3e1a742f953bd874a048418953bb91be248e4928922a773189432a53b78f561ecc3c753b5877a00fc080937507a513b637b84eca7670534050817ea7631f4c3478790a3c746d481e850523c513b607784eca75f1f4c99593a10be54eb62d287cf0b7e4cdc1d853ab879219e42f945c98b5a072c3ea85c886cf0e8c1b353a983961722423c871108d4e9e7d393a5838606940c153a381ca13ba9d0c62d0c521f0215bc1d5056d4e7e13a8f94a73b0f2c07284eca7371dd41b3532b8fa64caa9ccc3cb09d94e5e30c80530c864e5603888fb91f6200646c8800a727048418c534183ae1894105484b816e0e7434c87cb09724d0435e87398e72212a9c8c0b705294e3e2eb81f702d623ca1b4c3a306d14e361d1877506d14e2e0a78184a71319e4047825c854b0e9c15253858bf6190a950c2a1251f1aac35385f28adb14e42b6500583a601dc1204ff39fe64a3c207926e9fe7106c20192a09fcb3fcc9c28fe5089640129c2cff3270a11247f35387883617ec1e95385889e3fce7fa8ff308c23f7a9c1c7b30f521d8a9c0c1230a9d4a56228844d25294dfe0ce81a502694df60e9807d0481221e46c8886a6f706740d2813aa6f3036c01e82eb0a0e2234476537791b220529bac889102f21c440b4c9b8c5e326a9b9c0f902d94dc6305862525094dbe3eb8794a6db1f8c0e683b8a6d71a641cf80b705254da61c987d707714d9e2d287cb097217029b2c0a10f320164015530b8bfe00cc98553638c6620aa9b0c6e10a26036408082b726bf214c407535da50a1f443e045cb8fc6172a9adc7510eb21f029acc5130201214e49688528b9716b40e685caa6af4d5c303860325314d5e87b85ff21f104f638585f2827304e40cf813c85fb0e7417e53558ffe220a999c39926654d4e93f84651fed4d460428438a69f21cc9a6c93510954d2e46e881b9262206a956c12302754a163b8876f0be502be85a912d042e3c82055c0ab0026)) (q (ReplayFast.packedGroup 6 0x5041b9816ea93b1afc9b68c670f9a06dc05b869928ae527c9c9837f100a19f45eb934d26d608ec141542d95f632442ce8a95013606dca4e942d293a1afca50c7e127cd50b663387cf0b822384404949f18561a8c0db87cf0b822384404949f185650b4068837f06e602c45eb945118b5527e05b80d0a93b2bec648859d152a026c0db8c9309864d9c47088092936319ca2f80d106fe0dcc05880b717ae316c61586ad28a1526e35f94998fae4f9aa4bc2430f521eb41b481a728a152563fa93252735524ea2894918f6a0da2a1fc66f04b14c862d89320a8631f8436b46bfa8621afca1f948f838e52363ef9328a91706f404e9452a86350c46485489821a041c0155487847a0d4aa18c36d290e319ca1886bea90f0e4c35f5485917e150aa1fc6bf287e520e0e394818faa4ca23f1c7e3289950fe64986bf06da32443e584ad07260e341ca8c6717ae0704a1a942d10f223c4340858f0d76323434a86970d321dcc0a8943f0b1151fe0e0942ca8fb136c9c048198eea2062a3dc09928e951a602283d8a89707ac119542381e60c7409c5361853e0a94353825c903311c4214842b2896323235fc6bf0b9232420e6c7d5039a4ca235fca95095e2a5457d859d28f6324ca348bd7013206dc1b694230d7e50b43cd80b1032602e405b8c6702de31ec615838710321a849b08c5a8d7f51ec64987d315f651a45eb8099036e1afc1b680d1101221e4a17944d18cd51ee57d84b90f96508aa3cc835111151de98185c2a8eb02dc11e80d126d651ce9a68804a8d351a454a546b8eda10ac2bd5469a8d21f4ca3593a9192151ae257838b18b60e446338afb0b3a1f3c57d814103720db42e088dd103651aa092c125063151c618e8132a8df02ec23954698b9251a2a36c4910b8951ae04d816ea8d3324c57d839118ce2a543e68c910972508aa33c7e1289951963bf858aa89b0724a26534b837612e404c9367269623840c9880901a1518e34685f2a8c3156c1f087210236150aa2fc4b9285951760908316a84f1a5ca13545b817211cc20786bca8b317741605457816e514aa2ac043014d514e1d8943301a1513e34c944ea8a3090c421544fa86e506435d544d867e0eeaa25c15b0b1131ce2558c72903f05243b683528d7f1afc3e9881ea89306840d68134a68f4d1c0b754478c4a0832a22c61307ad510e0e387eaa88305442c4543d80d6034a3e1c62f07f11afe35f87ad0f521f0c649836d287a324425687d72846319c57d81c1285a0e341ca83b10b1e2f5c43c8c8d0d0223c40a886bb0b121a5c34c943fa71231ec61580c510854d86421886726c150f63ea86bea8771e3429a534b83764d2a9a1c1c3021e0602644c15b0efe16225aec7b90aa11afe1b68c730d7e2bec1c98c671912500c64846bf96ba324c639863d09520db435f8c670f9a50dc439887910ce23c435c93430d7a1a0461587a30d2a1a5c5eb8c7b0716031462d814106a608ec42146bf96ba324c639863d09520e445eb8681013e1ae4487880b152a06dc03580d48d731afc3ce86b8a87306ec2e05437837250d2a11c36d037616742e0942d11ba319c40d9422a86b1f341d85433901621ea40fc36d103e0e4c6339403192250c66398c8983821f3c1d8887b11c6129c2e1942d0ac2156c2c78c8519123234424c5b109b64bf213bc3b104ee212443c542f8f9e0ec240fcafb275232442ce8afb275232445ae881f15294d2e9b3934b02dd207e0dd836d095e026ca168c67070e316c0a0816f103e202406a806b18e550b63e783b128574cdc2e05429824204daa13c0b908e1509647886bca8470e441c38bd718b6027c0a0816ea84346bc22c8fc6a83f0214056541d88ae3ef2a0dc16f26961702a0cc87d1221505e8c4850f22fd50562e0941391c6243aa08c8a31009503e3518842a81b1ab442151e38d360a5282fd05f23c5502e30783d6a813034ca03d3910d795016404881ea7db22cc44253e3821e04d29ebc21f21794f1e4238826a75f05446465305837e12bc04e93050b8120963f78824a73f182c32a539783920eea3d3c19b0f4d4e4e06886bb2723203448853878c0a4fb29bcc6a10d9d4dc6857860521814d9635182a0a6c308ec1a9535981de1bdc161533980220074089533583ae4eba995c04326c94c9e1d393d69f47010c7d1413d8c2204f298cc5f926310a8e0eb82a2a63f0e949c952a1874e4a8298ec40f272d4c6e0ea9360a59f075c9f1529580624d62853c5ff214d42861cc9338926f169c9e3493588a64a52499c035270d24c63b8932a925f09c49cf492d873e4e42492c1d726e1245e0e79378921b0efc98d48ed807a23b2485c607214124160e7931c91e71f3c99a48e5807e4c7a46cc7d1264d0ad60ea82b483c3073c0f043b387320eca149c39f052509060e98240847f074c11f4431878210c2455c1bd25f517062d285c087cb0efc1f243eb877e0faa17fc39d05fd07de0e881f6852b0e7c14a42fb873a0bea0f3c1cf03cd078e0e781e283d3073c0f442b983aa0ae243fc399259d0ebe1cc83ae875b0e641d643ab87320eaa26ac3c309a90f9e1df83e687d30efc1f443ed877e0fb2268c3c309a113661e184d889a70f0c269457b8b4e15ea238c5ab08e11fde43f87f690fb21fc43e480d90fe20320cdc8e503352086472882090e32394455480b91ca202a007c871001d) (q (ReplayFast.packedGroup 6 0x525aab1c7cd28a706f4a295479a8f24392ab0c1d903ae0a82a60c7d90ca21b4237ac6f529810bee38f82ab06460beaa4dc02b27aa526aaafc03d03c1557630a8840aab71c3c38b928eaab3210c152824703fa17caaabc71d0abe1d12aaac699096e1af2aa9c7eb03421ceaaa8c1a50b15530e05d94c291831eac3dc86d0917b02e446088bd1152236c239879d2a6d553e0e483b4aa9b00cc110860705c2552e038931103cd55260ad877f0b0d551e3e887130ebd55163ed875eaa871f6ca015541a8660ecaa9fc731063554f626087eaaa771f3ca9b52e18f5a4b841525539837e128c2705537837e12d42e1552f8e42046c17f4341868254baa9ac71d0a8154ce11090bcaa6318241e9552f8fba0eeaa96cf19231a089485546b791be238449188f10e961e9435b533181060764998552b9f9209cc85e55299f7209cc855552782ca059c7c55525a17247a41398fc4aa4704b42a94beda1822fb48fb52b38e3a1d2293dcfe5126a49ec23292b281db03b407481b2aa434abc7ff844d2521547e26d854aaa3b06149c5814d04b9546e008801b015954661d1814f0365545e3d487790efa32ac2f94f0b84b61a9478555158d5a031424653eba7d61bfaa89c2651b2554468568fbb04ca4532a6dc11b29b5543e1b8881f847a207a163d4e5058d54361a9950b076150be11e83710eda0524a1783532a1721a443a55098106541e337825aaa0b4d3c14954b9871a52e2a81c1c1285d540624a84af094e2a7aa7fc14f27352a6618f8a98a9fb14a438c54fb8dda1c62a7cc1bd26d61f349a688730765532e0a1859526e519763b694ca8cb7196c2ec865ca68f06dc4058821268d53de98180d0a9a3053ca684c858f9606fc642486382361c840cd886305f953d60608203054953ce0848111005553c626d854ea9df01440fb54dd8d5a5372a76c29f035a0c6aa75c10f030553a616a8f2aa9cf0aac99754e581c60af2a71c12d0aa153869ea82a4a9bf0aac8b554dd818a0a92a65c23d26d6532c1a954db8e420bf2a6cc13b0272044497f5485a90a229aa6bc58929ab069c39d54cb90d22132a58c0430149526e1228842a81b069c2c448e991ee23a29d7c4db11410ee60f68321225105160a28350870b0e141dc4c73818a503254ac7b70f29081e54a8c73040d3fe602293de9e1719e439d4c938fa61712648c68f0da9319e97f813a98b73fe48d54c2b8bb617ac38c4bd78ee2097257dcf711df2086478549d1a606527a4e7c1c30309233e46788dc8f330ec40b786bf904221ea270c0b901a1081e54a87990d7e27444e7949b18ce081c5eb8df91bea46641bf837115f6316c0a78775271a4e6c27080831856096c64886a30fa64c3c36b87c10de218849ed4c918f32081c5eb949b18ce2a5435f919906fe2bec1b88c5b029e4e342708c2b0106324c0548681005a011402191d7216a3c848d590330d261824305861123aa476420d8225120a146c646d47907a5321634b80b9272530ae3378819a3ae09c485a44e18f322f5c04e8fc2840f526c54a88190f3232449d780a10146024463394b10f321afc4e889cf0f9e474ca6585990b1e324c6428c8d02a21fd499e84e1005653548eb94a30d221a2413e8c2b0be6081c95054d5a3a619f423087970a4646aa9d7c799275e3246648949d8faa510aa4bc7df0fd54ebe3cc8fc30d7e525c2cc858f275e118c0c38c85191a06748d585250fe9525e3cc91d2a9271ed43ca4c7b8fa61a3c987481995f6526c63387990d7e46641b98c5b103230ac121938d034e056c0ab8843191a1a9c356843f18f610ac8e14819952a2beca4d8c670f32535404894b1293e2024470949319221f54a4e8c930d1e1b543508818a9271f3c2ce85c08773525c12183b9033a0684a4954d58f322bec04d8fc2a9a7056c9c654d184864e32a67c14b029a00aa9d7c6bf0b1e4ebaa64c1230aa1229646788a4a973053c9c654af8f561ecc3ca54ab9f8e3ef42248fc0a85b228c2384799a95e2a54a58942d0d7e27444e78c91098e52fc63387cf29721e645eb94ab0fa653241d394cf0b32163c6428c8d0b5e4bf40a88773268a162426f868524ee4f6c06293a10ff5533e1d387d30d7e52fc63387cf296227444e78e07233e17041b888e118b620240a78775273603443ca879301621bb43fd93a127b553263e98bd70d7e30aca2b837118b6053c3ba938d0f2a020c342825a8f3352e464886bf285a131ca5f8c670f9e2a54a5889d12992028ca658e031c0e170485088e1063a2024068949f016230ac3fd8799274d532e35f858f191a1f4c3479344a9732a54a6594b8a99b08f48a654cb8122532635f84c70d1e0a2aa63c72b0f81531621594c38d3611c2a60c6f10f8152fe0e294bd8fc20ee2a5dc69b052552ae35f94ab1f8d52e604e8bd6a96f190ca5ac8f7105952ce43d88e30b8552c635f81bd037e319c9b68c90a95f520ca1654ada95a118c22891a8a95b46bc22691c6a957061c2cc810f190952a626d85870f66153a9d7d3af0309529e1cd882b03d1528e05b8699272550b62e4942c903331ec54a80b90d7e4db46338afb013606dc0688805100e2024451881b10f2206462d837329460ec47dd879d015611c4347844f234520660db86bf26da319c05c809b01a2201445188190f3a1a5434d945318560dfc5eb824328a252960d3938ca947) (ReplayFast.packedGroup 6 0x34fe30c86409a6f4c44aaf4d338dd64e62692cd251cd6107c7334d258812103474441d39b8257040e94d1d85160a04337825e9a1b1b2432941e587460e941d382592b52095a0e9c1d303ca34342fe85fb1b39343672c86091b6d07960e981e51b812226336927683cb07944448d0d1a3a36740d781a31b4204d268ecdb71b7e559c103873d1b6134360f288892b5a1ec43dd8d0d1a3a39c473b875b2b5a081c39e8e6a9a3b0e941d383a11a3a349475a95671a66084c1048347009634dc71784032a9934ce02081e71066221c69983d30a1e3a8a697c51b27d134963d887bb1a4a1d6c2008041074a0e8410383470426079c41988011b2e34fc39e8d2e9a4b1ec43dd875d1c52081a68ac73f040d3436ab981e5111256b46c38d0d1a2a100c6928d8b035e1eec2a88ea318da14e45098e989a4b100c0298041044a552a68ac6fb1a2a2224ad68e71083634946e795ad1a9a1e3471c4d4d87463532692d59504fa355c6a9844d1cc93436ad68d371a421bec6c38d1507460e941d384011a4a084c6b882090416006c2f1825f1a1a35361a58c509a4b10046a68041077a18440e787b703520e941d381e7105620cc4168197110e23dc1e9938509e61cdc38c85e50db617ac37582111052161c025801b07d210f42168d249b0f56b47258d1d9cb234741128033081e014caa548899b0e22246ce8e171b960b34731878d1c6922264448d929b4356b46d08d0900a600d46db84010c3206bc3dd85511b6236cc28483d31102065c1f585391b5a284e37580e50a4e4e62444cdd11a2a0b346b88889008256b43c68e431c7238fc2008e3d0a120f4c5098d1a911335c402095ad1cee3ad42008d3f00a622241e98ea90a123aba6b8cd711d6a089469f4d719ae21e347214d71844a344268acd872b5a38946b88e231b92089468a4dc99b9201046eb90e49b930984aca8dc904c61e3470a4dd788021844419882d110e23dc1e9938509e61cdc38c86eb1c3a13f47104dd3874a0e84aba4dd19b0e0b546ed4dcb9b3a0b5470b4dbb83ce36963f888309b1f32340f341e583ca363a6cbc05300e1363e6ed8d8787460e941d38d79857e0af42f2801d042135c61d183a51c36564473b41e583ca382269dc08304bd34ce1ff8ea283cb079468e8d3b08c234ca6a6d5ad0c3234820f2c1e5044a35320f2c1e52b5a37a20f2c1e51a9b36746dd84611b65351601a8d8683cb103c029803303ca3974add83a30742241487282d3059a09846bc8e35072e09cc0be8d4c942700cc207805311110796019840f00a60efc0f2888912650796019840f00a60e8c1d084f3142607942328d87120a439416982cd04c2099c6b88dcb2b2635126c3c40f1ad3014cadd41e58066103c0298dd72b760e8c1d0890521ca079416982cd04c235a46c795931c8d284e30c83bf03aa0e8c1d283a71426355c741844d1ad2565c041826104be439432f85e30bd620ac1088197105200741f586e50a6e4e6474e4d5787460e9c659c679011e097a509c4650896284c041808f1aad284e1d183a704be19e46f64889911223e6401807091d356c426a42b180660b5448241d39b8256b4adf85f50c1e185430983a7074a1764105821304220e8c2ed801b04be177400e82c511d2012c00883d905623a8c73583a3074e097c6e88db1081e00cc75481d30c320efc47c8e1f05aa2414415819710522434333866508de10ec74148f98dc2387a474cd3f1a76348469b8d091a1a345433283bf0c32073c13386e105aa20a441581e285630e8c1d3825f042656b41588d3f1a76348469b8d091a1a345433283bf0c32102c39e81cf0dc223a432142b1ab5a1eec0d7855109e60e8c1d3825f0426571420682b111f21cf470848f99b6e3ac46e9803304ce23d6add90e4856310343d887bb0eb60e8c0d781a3074a33945098cb3193e14e41588e990a4a04d2158c40d077e0e8c1d3825f0c32190c47a8197121a11bc21d88f91c4a3adc6ec82b10cca20a247cc40d0c32190c47c88ef2b8e36b46d28dbb1b2e149422795b51b0d571e019931cab8b39c46d08e1b1cee00cc37082d50e7a1c14abb8904ab8306bc0d183a5074e57049a055c38bc610eaae0c22d027556fe0d781a307b604d2adac5f905ae56d2adec8b3111d52de2fe94b7120956ee9888070ab731f3c2c790a0ab6f16ac05d819aab0f03641699586ab6b1b84ace55b39056065c48655b1916a20caad7c39b0ffa01c2a80d5011556335424c8aa2ab5b0e941d38e338c5e01841084e299c5238cc754873f1d4538ce3a187411d6938a67148e2f0e7a38caad5c03d05be561aad4c5e300360842ad3c17d0f254cfe336933eab4b183c1ed55a38036029aad0c47501bd567e30c83e4ab3b1cf428987048e0320c44778700ab37183c96c490192021a0aaccc003000a090442a82b8ab2f0e8c1d39588ab2b0e8c1d3943ea7cb04049f28704ab2705f41cb55918dda0afaac7c34502755636375958b8c1a1c62ac4c08304ad561e080889712095616207861900a60faaac1c03d2af556063d887bb0ec54e162008619270955fe31183f8aafb1ec43dd875eaaf722340f3557983d21c14abbc8ef106155d6ab38346aae703ccab455718dc21c12ab7cb53064a317aab6c1af034604eaab5c6eb27454c0e9819536aad306bc0d18134aacf1ec43dd875aaacb1a6435d54978976)))) (q (q (ReplayFast.packedGroup 6 0x11bc26b84d1001a14dc1fc8917205d07de2ed85f503ee20ac1f482251aad0fa622f9015201a114c809843d087611d42b8846f2022372c30c840f00a622c498a83e883ef176c2ec83c3115e07dc80e900d0dbe075406e8dcb09aa15c429b843d07f2404c808807900a60e6a0fbc8af0bb607dc8288dcb08a615c421e907083ef09cc2fa822521ca20b447b81cf08be176c1e186df03ee0b5482387ef208619fe30c840f105219fc32047ef9bd2114c82241f78dbe09cc11290e5106223bc382873d03ee41222ebc57109a107de4578dcb08a615c421e906c82d717d41e18ee31da23b9475c86df02d6073c2ee85f505aa0b9c1708ed71db63b6416082c306020d241aa8ed31daa186c33293c71c45025e2ee85db0bea176401680150026004406d81f70dbe025c2eb8f011d7623f477887ef116e22bc42389130ffe0b5c77682c306920d547118ee88fff1b7cace8efa8fdf135c2b8843d0cc7114c77b45d78dbe036c1e181cf05d61fbc76687ff09aa135c29b857107f210f47618ec50c32198c3f885d68fff0bac45789130e0d1fbe17581cf0fde22dc40b883511fe027c47647ef8fde1b7c06d84d50a6e0fe47b185391ef11fbe17586df02d7369485240978dbe17742fa85d90ffe05ac04b82eb1b75025e36f80db0bb617d42ec83c3104e21140ea82d710724ddc45a929511fe387402980970fdd211622f85db219a2114458931508a6432c21d847508de4324486c619081e014c1f4484589ae15c421e8453219520e648c86df2b3a3e7440788af1c35209e36f80db21aa0b5c41389191b7d209e06d9377252a44620b5c5f50bb220e40b58213044e087c41390e31c42426a413c6df01b617742ed85f50bb223f4a2c82c3043e089c413884491fb0ba46d0816112324ddc47f484591fa211445a84d509ae14dc2b883f9087a354a47ece25060254b2413c40f00a6114c413843d087615c423784d72b7a2432413d0db0602424a0b5c5d90bea20e436f80db0bba176c1e18db705d20b8c16082c302d6224445b88fd09aa135c29b857107f210f46a98619081e014c1f48641140610ac413867f220d354e880845321f505ae1a482f3108e05ac6a98e250602438c86c8e2306aa427a712c3492136388c84883552115388e332826d2009387626a853707f243f26dbc0db1b6e17d441c86df01b6176c6dfd59d1b7e386e36f80db09ae15c421e911908a6441241cc0db05d60894abd47ff8dbe0f0c3ff88391c3636ee1128dba9c370f0c36f88391c363872710c301041d387636f80db116e135429b83f91f3e103c6354e1b87861b7c41c80db102e4a547d24d538c3653ba41cc2eb05d20b8c16082c31f563e6c7cc82f306020d547c88f9303a2186c10f80510cca4e3a3ffc7ff05ae0bac7cb47ff8ffe08947ca47ff8dbe036c080880f1022204c45787ff10621354482853707f2354c7cf41f78bba17d4016801510723eb4767822503ee561c7e94dd18c32103c32141f781b63eb411295ab1fae4024abd822505ca0b041618fdd05e60c041aa8fb11f6a186c028826703ee3744872483981b617742fa802d002a0f0c70d91231f06073c11295ab249e38749148e2105ca0b04161926b05e60c041aa914722ce186c028807703ee1f9641c87e49c4355ec8914e1d844a00b4ac34e1b8bba176c2fa802d002a004c70e8f031c36429441588af1c423cd46e58571087a114c7b64e2181b63c0c852883326ee040c0b08f4d04e62f341c582c29c3709cc16982e51e6a3d3471082c31e220d241aa82191c363c52710c2df05820c047a04e1d81b617d4016801308be388c139822521ca20cc9bb880108a6387495d842300ea026c07e4e1d805a08942fa90e51066200441585dd0bb23874211840f256237a49524e1d915e036c11295ab039e00b400a8011078613245fd8e1d00a2014c71083f707f211d423d847d0a6e228489f84d504221b94a2882c524293886112802d002a561c7104e1d9c3a0e6a711c45f01b6176c88d91130846114c884843d087637a42b8846f220614e4029890d2b7a134a710d23d242244f470fc3010581387604a806e922f103c486488d8bba176401680150022245c44692c90bea1b7c96391171ffa073c13982eb1b4a23b26dfcdbf116d245e842908720323b847c689170a6e0fe4833853920fd245e83f891707f2336420690669c37199487293632009245e36f84c91142386c852882b115e135406e89169c370b5448bc2c120992236264891707f214dc4508e1d111a386c9664e1d9c36401a446c0db1c36448470e888d2149387616982c1244d386e06d86df09aa22dc40b810105ae0bac16090d2922f386c7f690ff254e4aa413989169c37036c29c8e1b081a3dfc7c08eff1d961b7c0e7827309aa56c44764e1b8a72132466c8e178246153270ac4fb09f2421a6f6c7332a4537a62ed85d908ea0fdc6ecc01b0875375e02081e883e3037416682b903e207a26e8c8391059373e3e483af12561d22412c021015107c6429882a83df07440f781f110491e660dc87989b97037437284d69b930ecc495c87d125537063e483b29b7f205c0804db7902a24626d9c01b015136c600a8021014d34363058d0c9b5b074c10b8d109b43141c6cec6df0e0d362e1d183a529c9361e0e981eb045d35c62f582be9aaf09cc8724d53881e365a6a6c34b2b31) (ReplayFast.packedGroup 6 0x44869e8933710fd44263e794b310fd441e35684c2a20b1eb43dc875aa203159c721ce430b8543ee0fc88fca1c711dc06f50db8e3e1d2a607c4a3181d075603c81d49a5f0b5c69750d58036096a869c29904b1432e0a580f09f1b075c9954577896e3e320eac1d50aed19fe283867e83e31b940f850a5aac2526a850d28f2ab1218e2d48862a13f1ed4a8b4f57837a3d5a76dc58d1db5426e2ff86fe87d300e41f448bd893e22f2849c03d2b0d422ea9591f2990b129464250898f9a513a843c1bd28ad421616b931aa0a7143c82950078c3e401a7cec0eb1f393d360df8f4c9dbf164476f4e9d8bfa3a72767c5fb1d9d00be16b802e8ecb0e8c3b248b5839e22d2840c39f2b6d41fe06092e0a0eb02eca625073829251aa838c1bd293d41be0df945ea0db1f841dd4fdd82523f72835c37f286d39960198e6491fb048447e506987165342499c1cb25590ef61de893291db073c476487f8f9e21fa833c27d2a114196293956aa0c716bc97e5059883214441e950538c0a10641e9504fa6c2095a826c0670225411639994e2a087187c31087c0a05f1c7c17e50258486534a810c08300fe210a80dc1510b0d40660e193e29ebf3d7c20a840924dd3d7e7af83fd1ea9404e0d2819f03014026338843ea00f19a430585f2a00b189c1fb4ffd8f7e1ee42d8812b0aa23fb602d81b29567129c25584a915653f760ff83189f5b089ca994f61a3a23d7679180cb1f893d5e1d5934f12593d3e7a78f571f5a103c7b04f579e9e3d747a984071ead3d3e7a78fad1fba3d827a7cf5d1e9d3f767d6842124d93d867b092829f5b10547d64fd781b2226a7e9cfd305a60bac90d4fd3a0ee0b548234fb59f6a0b54169906a9f6b410c17592109f6349d416a92069f5b106c201929c9ec3108420492709ebb3d847b884011eb93d8620983fd1ec13eae5ac8b4f0ac22d4a7cfd3a125be083a7cec1ab03523e6637a82c29dab157476a4f978b4a16a46804f9386de0dcc57b4af386de0dcc5794f8f85560bba7c6c697017221ec43c880b10e223c4a2d80d29f171b5c119869f04213e0e35285f29edb1ed439d4f4d816e12e4a7b93669e831f3c8504f158172129434b84729e23020c12e4ef78f5a1ed43c74ee98fa21d6a6a9c7dd1aa53b8e2c793669dc31a5c7124edf82863b5a76dc555126e233c2de4ed9837605b276bc1bb02dd3b563e392b29da7239c43e93329da31b8415b4ecf88024fe2761c0d905a64ed275ccb990aba2e6a44dc03d1136079a625d56f18953ade00083d2805f0364370802f2b693ad624b8b949d630e343c94eaf81c6044a754c61525b13a8e0be94b09a2b0b8c68a4e9d844a079a080c03d02013a6613e80830151363e0208d8e9d13020c12d4e8382fa4b5a73bc803112139c6028954a9cd7184c4204e678042044a732c5fd25ed398e2fe90e49b9719bc12e47e9894602e40df947701a515de1e08dcb01ba1fa22bac5770aea1e9a72ec04727bd372e2b98dca9cb31bb4725c0e30585391e18087f89baf18246eb467f8dbe19fa3f4c8b30fd1390e9dd874a80ab01541cd4e3f8dda0b0a71ec8ef0dfd38e605d94ba9c6b15ac717c8c5110538a605d869b2a09386e70d83b29c4b1f2c25c93671c47504c35e4e1d8f9a0eb270dd42510f1385607284ea9b7f0f4c3f888849b770bac0f34db78b5e16cc6d2c66d086d368613f80aa9aaf52b4a554d5383920d0c1dd4a0383ae08c23e1c0610f85245e9dd874891ff1f643b147658fa61d9247ec339063123a62fc959c916b09cc476488d911a0b5416b8ed0911b3b5c1758eec908b188c1fb43e984de0fa226bc10309ae22bc407483986aa0c0415e4827ab7a13423ffc73d0ad11c163b985828cff10b447f45d78cde1a4a216d37712321c1a1f4c2e502c2226c0f443d58cda10ea158c261267507de33c843c812f52d4872406f808a011c30a861307aa183c037809682d70e54145406f8022004c00a802d00de141c27d91ea80df01bc70a907e80df01bc77284f91dbd01be2ee85db0bea17640b583e900de07dc80e9071044a09cc21d90e508de20ac0cb890d20d611d422f907683ef176c2fa81f7056213e483642b18876089413990e51056065c237890d09f2419422f847520e501be844901b20de1b7c11282b1087a10ec41588330ae211bc0cb88af1002243483483f908ea14dc83a84d90842032c006806e87d3114c84484f921010ac611283e90562413a0fbc4f9202d05ae7c784f91f15025e016801500260044446809702d63e1c2ee85db0bea17641e181f72112406c36f81cf044a175c834840f00a610b43fe882b00de0274872442d8c32065c414890d085a11bc21d906e8baf089436f83f90a6e1c1482783e90cfe20ac83788af0bae10f2382c2250dbe037447482b08cff08940e786df07860fa44158831115e23bc268842f1052186c810867f05c20b0418090528cff1c1439e908087d34394137826520b240941aa82c283ef17742ed85f50bb2117c0fb83e9203a405433f90111bd2114c809467f8dbe114c809843d087615c4237890d111e22cc2688539202d0fa622f822504e64394415819707d241dc2299071087611d4237890d20d50fa6112827321ca20b447b882b039e0f0c36f83e908a619fc264906307f2228416047ef871a0b0a1f4c6df044a09cc872882b115e065c21e843b0ae2)) (q (ReplayFast.packedGroup 6 0x388e3e58e22abbb05043cc40ad802e008c05655dba63618e471155d98c721af276cc1430b223b62aebc7cd076557567e291ad089a4712ae9cfc90e7e3f32ae8c7cd0d75573e8f291ad08924712ae6c37f0755572e8c491e70e7e47aaae4c1c10f9e170c99b9502ab7720840b454ada83250d29cdd3c5295a4e6a29fc71d0a7d515e0e587ad0f7256eaa0dc39526894d0e8179456a627100c7f1521b8f7e1ef4339825f2436021c0d952b181e604e293dc151268540060df93129fcb400422992b0926b3f9493d893508ce118c93e531381361674a0d4f49894632da524c2bd0042292254ec1d90501292615e801d153921861be836f1491213e42788609e873d0c7a452b3a7c64c4c9df492b92564aca83bc2e520ed4fd60e085c2a56f131c95b529b8d2217ca929c7bf0f7a494c9fa821085db1f3c1764e438f8e1c742ae8e42953b031c94d4a9982424f72544c0ef09dd2a1e5438a8915392a1e54c832d064e2a1a54cca99040d451e38f8327228d3dde38f83271eed571e1c8936eab8b06fcae251478f92451aae2c7c7096a4402ae0d5a307ed4a9620192a4ab77532423d87eaab6f06e41be8f76ab6b039429555b1802e008c05355a38022568aa4dcdb105854c4e3da87ad29354bde1bb8ca6a5371efc3de80e725ed486e0458f6e995f486c166911298cb439c8ff82d524bd2c2e37682c096072c0c6328caf06ee2c2a666c7c70f9233327bbc7c91eed495602980332625494e02e95589e87494c20b84231e85494e92a84191e953d26931925308363d227b7c67304bd3d7e7af929b1edd56b6306945aab57189c1f9485990b221d2298c6ed0a6156760ec8284942f285cace95ab0aba282a50bca17148156ae2b3959cab530cb464f555fa55649fc22492b49987330caaf855f0ab232e250bca350ab6285aaceca2f0abe284265dc5670aba32eaa69cccf0ab6332262cc62904651afe0dc837d29a61afc0b444e38f6a1ee42f786f909c600aa581cb0315f20dcc62c4b0386fa0dbc58155598f7e1ed43de87ad2ab15666338843aab0f020403f81b2aaf712bc24a8a5ea5fb1efc3de829905364bf248ec7bf0f7a54249b3891c8937299c24d8a5e86af03ac1ab82bcaaeb016c1fb4ff38e3a0f847f98542aae719cc12d556f8556536aab5cbb10ab62e9aa09c08b03654046a099010aabf33042ab8cc49987332465d8565198555669d082108b77158c2dd554d85860c6aaa5c67124ed54ce1e583c50a5514c6a158530aa5f069c1b5552b83b2076c4fc926d13c5548e3188232aa2f045418d55098ce609629b0c01b01824d82a82c31d045d53b60ec81d703b653b2a65c37d299548a631392289f6b187c32b4bf98176126c5fc488d9fa622342048fb4a9c7072c3d69328a9a706e41be83aea9a3075c1175121865a4482a62c5e50bd61abaa5dc451298552aea5d8ad106e62f1299ac7bf0f6a1ef43dc93bf266a07640ed94aaa9770df41b78ad482530c5c18a8129041952b60ab825aa95752ac18d44dd89ba153a9b9c14106ee4dcaa55c1a506d5526e387878ea90b075c0ed8314a8ef19cc744546ba6b22282a2fc61f0ca9516e30f8652a8b319a43494f838d523e0aa2bd4370be5513e2a7854b02560fdaa1bc3cb078e152aa15c1db07961bdc2f949a7934a269c2f95425864e436a9fcc32d1641433e16b90ce8af31db40a48578a7d34fa4610855b18354fa62b3855f18314cae31c863f16694a763758718a05f13749c04921821e4fda42ec123253916ee3e386fd0b3216ea42bc12320310bb60e0837d26550646155871f05da248442b819110b92486176885710b2219c49083510f361d1a42ec85d205d049e2a881270a954d9e043825a914b41cc452907497f3046c1f0872126cd245e48b84a70926303248bcc01092a2fe22ddc9170b7511b61e7846ca7c71c5c77b53df8f8e170a9e8c09b15b14f1e096831a9ef3114c7bc53bb8236150289fd13f26c1208e41185c0a71f12e42508a76a49f1f1c5d94fd39fa6444c80a82d721992236446924ea70b06742c35367a90a11ca093c12709dd4d8e2c4858302aa4e629a7c37b22114cae2ce932aa6771f3c995d42b10fd4c6e3e585c2a0231f2c2dd4fb59f6a40427f9c19508e53d567f98f54a5fb489c0d952f781d606ca7b4cf7f1ed2114c765512186fa448294dd29b080649fa970c12d06314b3641a90e498f3127c63c49018f5a5132417c901105d4b260e180aaa547217417f516781d6459a939cee51ef23d8c1ff8f589dcb3b94939840d25213b962018419254522364468ee505a63cd2963cd5315cd4aa624887eaa53b0f7c2a8529587ee030414f5103a4d601843569004952f31e454984a3191d2a2654b832315112e5e5cb8495175d432602e820ea023440c80882d721914a0e04280a8a4eb4d6418d52718f8e4402936c15b06d549ae030820ca27f02f489f524f911a3c0a7bbc3af12561d2a7aacf7725ce3d52913c1a7244e0a7a8b3c357058543d63d687b90ec52f8e8b38be3063e2fda878c04302693bce87a90f11de60ffc77a50f1881a1064878523d88a611c2884c1c1221148a623d806107ed484643b885f2a5d43d677d90f5080643f2493cb2b24222ca244ac74b112a249a913c35b01164d8290ac35b04b948461f08b2ea2cf0c8c1968bd8a28f0704880513f81060a7a89ec3870585) (q (ReplayFast.packedGroup 6 0x59d415056878bc6176c32c56858dea0afab41c3ff1e3d4db61c8936caaf3181cabc4f319e623cbc1ff8f2cad03006c05e820f0ff559fe13c80aaacfb47bc8e384531f8d59ee37986ef0f8159e639587c10de6154ab3bc613261959d605e825caaeb2114311957500c21feab39c625041d59c636e8134acdf1ba437387c0acdb08b49e0492b837a1f2449583b2acd71dd41b5543d837a127ca1e56698fb24c3a1d8c1bd06e20ec28f1c0bb23c5599e34d81ed125955563058652a7231c9439185f2915712dc3e688ab2722555294dc68925355996393954681a706f40695409837a02e43e68697094a502293ac73324e9598e19e931eaa831c9c3ad40d3aa82034a87dc72921f50ab615682fcacc312ec35087df0dad597e3898ee8acb31f2cb2c4dc98f8e0cb46e48ed4acbb1f443c747458f8a12e4b2c88df11c2248c47887452cb71e9435e5659837e12e42e15657804610f2b2ac7b72ad205f43ca45478e163ba203ac54700be0fe2039c7270aa1000603a800100e5594e30288e50dc210b2b28d5e51e46479c20d91acac9f47ac8f8850923695796af28423082e3c72b26c3f32b56592e31587c0ac93410c3295633ac66196a952d37f03013dee94992a51ef53fce2af8ff2ac8f1f0c15286ad2b5559160868107074e4f540d9814d2911590e31c8b5aac83075c153563f896e1294634563d837a4472b1dc1bd07610a5634c82950e7257663e295d89fe71a5c3e286390d7a242448788bf1fe558e6aa080d0ac6f00f40f38897912e03ea7f9c8711fe558d637584e8ac6708bc3128652a5f34be4b198bcd06de2fa2b19c37b06e2314a97ccbf125f2317ab18c6390e9558be2f29574a28b45148d791f10a3640dab16c4a52ac558ae1fc805b0e7514168d791dd0a0a40dab14c04707b1589e33a8436ac4b0e44a4c56238f6a1ea4368546ba8d63e82aedc7c50966576a93ac12d208a22849359274ac431ea43d9875aa9671f240e093330ace52cab0fc7b50f521b52b0ec64b0c8a4a12a86c1210635062e1b8823d0f9a1a640c58293031e064ca86418b909a4d34434887306a6062ca1a561b9c72530c4388850ac33191c3269284ac2f072c3ed87ea820b1f6436b40ff820a001407f561582c6059c8154fe1878e3f82b09c51b1919456e7e4826522b541660189058a85f0704a1756118d863b2aaf5c67d2bd5137639584dc999b1f14666556b8ee61622a37c69b28dd434e33990d2a0a700d48294e9d80663a72a7fc773288140be395902ea5c31ccc970526b8c5e49aa672c38d29fd15d62d38574902b036c40a4cdda31a45fc200918099b3336466e8ced0aaa3392711ce2326354f5e9eb8c9f993e0ca41988c94a20718a48815005a12a55aa64fcc9f064a330223dc47b200957ee36095fa9fcf463c8bf84651f713f8631385f29fbf3f847f3845708be11147ef560f8f8e16faafbd5cb0e821d0c8fa4bf588aa110c8d44bf397e644445fa82651f95337666c85632bed336666d8cdd0aba336293ecbdf03da2efa7fac671086d3f9e7f3844708b249f27f3cfe708823fd2b06cb8f095a2e3293fd27f2c17118c7fb5609a16a32348d556078c161a4a2bfc08d0afe057275ac45d08c646aa5cbcb97095a3ad28a2d145207a145481651458a32145c8da4f0fa15a08648954efd9dfa3c3c112821722895066314820aa82b1f2ca0a86baa7af2ddc5c8832716c13ebe7d795d6a76b532484a508fa11e3c628a1cb771e822e32888cbf304ce2fd27b9d14322223dca8fbc45f088a3fc289acb7f15920dfc599511d9f5e50d2870cb7f16ce0c9c5d85099838206ec55f5097a31a45fc20d8f18a0f72c9c8848b329f5f5064ae84fa989f614349604f7d8a26142c27c907a9e1b4f641ea4efd9e1a3bf410c8f7c9f233ea410b8fae9d97184ca2c4ebd9d7a08647654f3f9f52087c7c84f0fa23a087c84b4c8d9bae18240208c8c9e0b08847824f0781b614149da4eef806601b498881e89dcf181c8fb421da1323c1c77f8ee7043a3bba783cf07044608547874f079e0e3cfa84cd08f044e086c1109098a11f44d4847821f21c144d6112821722694dc6314820c9e0f086478351398c360864a5b5131a6e2181c30491b48e0f1b8438350eda2ae099c8f44f09a1da3c9c7848eeaa1db43b49eb908ca1db089410b9130a1233c9c1118eea9e13089410c8f049de342447a58ef104323c22848d13921da087c8485139842e089489c4f139dd6099c78956059e4644bcb01c217217158068dc91ad08063c8a7afd6011ebd57b6af69601ac02107c2088f1cac033c8420c91aaabdb57b48e855ffa3ae099c8a955fda3723c8c20791e6abf7187cafcc60b0cad57de2ac8ce0abeb456c8d08263217957ceaf98f2123aa106c8d555f3abe6104c2108f1cabe73c9c20a91b0abe33c8c85c822523cd57761b995dcabdf129c2548a3caad72e445c6855d17114256ab5855f0ace2e8a57dd09515f545065c88b870ac62e3284ad141043e089484a5141a21e085c8a055ed9e4610548d647e581b61f92544c6f7151157ae3009356abd345fc8c084031e31577e85a82731f854b4696895deabcf3d54973d2e72bcb3c9c20c91b0abc7578c85e52e788464b9c78e55e3a2b6099c8f955e1888a115c8d4514fa29e099c8575151a162099c8a852d1a5a2457413190beabbf45348d182672159) (ReplayFast.packedGroup 6 0x28b451784f30b461e542428611086633bc58c859f1c82340caa48cb506ee321a681c4f3253933be3b987950c22054483186eb142617cc7c181830342068cb25848c99c7169c2d285a919fe1dcc06484910f1a12145588615280233bcb5b8eac890b4d8c37594d4883b049c27980c90b4e168c2d485a528da33fc5178a2d1f2e107458c8c8701f21dccb4d870b0e22338c9b18a130866340c2424ce38ee65a6c38587110fea4d8c0d48433090b06243e043b786860eda20ed46d024e16a42d285a3019213cc2d38cff145e28b47cb81c302a21dccb4d871129fe418c2198a130312060c0c087c10f1a5952093c41d0b4e16940938ce7083a5b5c093c12703424aa220ec127034212443f581270362168c06484852cde1694248855319c6121c1e496d5083a5b7aa4bc3c901921244a4b96deaaa35ba45514ce38f661514b724553836206b42d184910f82154c1e383ef09021694b6a8ce30eed154e2a9857d090d121609381ad0f7212142a854979eda50de30a8ab19562395c22b8eac9563115422d8e5e8d5318541ee80170be50ff635483ef0919049e06483fd15621ee40938e5b8dd64e02093c7b9286e13cc093847f2aa2338c7c14ab187fa03242d184910e76123472d83ef1561104e20996b2956303242799541292e19f42d38491107e2ac2aa8c5a70b4a12442e28a36aa8318541eb549787920324a4b86110cda595aa4bc4f31cbe3a9c28884f71b224e8c74f4f6d87921844b5f43fd89e603242d1849107fa1cec24683c908660fbc20e83d71cb617cc6f285a509220f3c2e28a0e9cb759bc37586e7035e153a2c5c1cb292d107606485a509221854308860d0d9e162c7b68e551cb6107435a85c519d53db606486150c22115c2c5ce5f1d4e142475643fd8192169424886a10b161854308860d19c611fc2e283fd19d63db4b5e8e5e9edb115c35a8e5a8b170324248858b0dd61ee4a1b86a50d523db42f94ce38192184430a8ce31d0a110472f458b8f725b8c2a7847f0b153db624885c50d421694af74ce3888a115c72740c9adc20322272c15500551016b6096c2819316ac2d284e519aa03246718405083e348a671ce6d081234c2064c5a50b56139466a8ce30192188caa04ce38b4a16ac2728cd519c63db41fb44e5adb6338c2d284912aa20f2cb6684e52da6283c7c196df0a8a0fbc2f984330e7606c455196e72dd312c467556e78b4624c2b6fcf83090e123421981ad2d1a17ca1fed6df1caa0ff473656df880a104472646678cce3952b69d6cd2aa25b6c26d8ce307ae5ac2aa8d5512d993db6008930d2d61162e0d281ad1eda162aaa8d6db09225b8cb6987b90f6a11fcaa8854eada7048c24896e307de0f1cb6d8ce30b4a153c3d9872b2dca1cec21985f3002e4c3450796df09225b8c671854f2db610cc1e385a52da65b12b72c1a70902162ab71c54d0a9606b43dc848cacaf595c2f956e189225b72b6fc0c92dbd5b6e24896db2dbb1f542e24ce98d4258743e04ab195625b746744ab1895612a455856df9d4a104472d56dd89622a82b6dc5a52db3169c67396d78b4a169c2558aaea81b121c24487b5281953562c185850f6a5352a32c15b28c95b5650796d38956254a3bbc7770ef617caa0fc27f283d5b4630384ff05ce3672b67c04707b956f6ade83e6a7db18149f656cd8b52169467084ab15595b2e046843cad931ee423f8552abdf57bc50756c58c421cac2f94d638fa61b52677c45b08be0f740228d648fff011404280a68193032422d8e048ccf142c72b40c99c2617e46718cef0cce383cb6287ff07ba3fe472e802d1a86358c6a08d0505d6089439e8513019201c400695828fff338c3ff96c787b614ba3ffce1309e65b1c3ff88cb106a338c29288411a823414b5d8d42ad8f338c4208d62ad8b33bc3338e0f1c265b1472e84f30a4a11747508e970ffe5aaeb5596b4ad8b33bc709845d2d8a13cc69a96c70ffe3a82b63c8cb106a3624b5d8db4ad8b199ca228e0ead8736242898ea0ad83142c28c8d84ad7f19b42f956b788ba35aa333cde508aa381203ec5ab0b4e01f433384309c5f178c3494ce39c5e338c3078cef2a833a9420f8d3899df10742108d3099c738bc30786130922380407096b71c261cf471796bf0d6a183c2d28ceb0b52338c67787db2a815afe3098e0e8fff16a42d287fead6f38bc3078e0a9c6f4c2c71b541f8086507a717cde51c2638bcb5b56bd88aa3ab2717d6b10bea11546da80411d4216a42d2850f0e7a38bc1e956bb85d63a72717ce2f0ad15ade22b96b6ad73143c28a8ea0ad6f1154b5b53ed8a060f4c9f696b4ad6f3ab43058eaaad6b169c2d486df09a1104e20984111d495ace72d841d1ca95ac6b588e55083e347ab58c415082234c2b57c56b00a6230c0cb83e6ad5b16a42d284fb0ad65a94b55c8af11855aa6463888ead4f01fc042873aab3f16ac2d4959ead4b169c2d480db09a55a8e3939380ad43014c1f3541f82fa507ab4fc7db27515a763e585c098ef12e42528c76a677070499d569b8e161c447c15699874a1ca43e056978e361ee417f81eb0549518e343946283ef023c0fb568f80c25a3ab4ac64b0c8a17ca412c01510495a4e00b802301514b7e96f8210ad235a44536809f148d5a4604d809d15a14f4604e93d0ad1f18bc1fb568d8e5e1542b45c35d17ad5a2635187fb2ceb))))) (q (q (q (ReplayFast.packedGroup 6 0x40741739050a03b435c80e82d12019435e16782e921ad5ba62b38c80adcf11d41ea56e5acf613bab71c4b52dc3159c196910882ff0e240bf5663866a4ef20c6c71f0319582e5f98972904706ec2c88822884f0f3c2135479930e16644c546698cd219ac3e0527fac1649fc22e8fe2a1071824a3c50498d46598a80bd083202e0b5482456df8f0214d2607ca7f181e307ab6cd4dd2b325b62b6dc0ef11415b6606f82a0adaf1f6ca2156d58fa21d8ab69c6eb09dd487e05f921ead9b1c2c38885f2a8f30104a3c56c9991e12bc5495479a8f20f4ab61c7ab0a9d5afe0e19645026d5af6a6e80dead6f0e9c05e808d03655ac62b18555174d488e3379222ad3b12645ca56638fa61b5ab05c4552c15570e5bf832716cd4f7e145808305054f463d587b90dad4f1e3478282902b13ec40a52239b96096404382a4a43f10d439d4d8f8c12363a90ed1d123aa1cf48ec5219a3b2474428791aa80df0f6403783d6a4271c9c2a7520f837616442e052058c4a3cca8b1c66f04fa3c42623c329188d33a63e88ce8a0b706fc9ef504b8fa64fca799c121219124be49790bf04de3f2a777c733278d38f68bd82d3207937a60e494289b2f092c3be836a8fcf01443f34827904e5612007c4fb001d205e19c8e328fcf086c03846ffa7a229d230cc53709e117fe23a968e8bab192c9c845719cee365a1f5c5e50bba194a07ec20f26820164421403788ca45b423380fd006e0f6c307922281fb119c79984670ae2103c01b85f70d6658a42929225243e03f490e4037806e119c82540fd8a72186439e84f90dbe03f400683eb1c7a223a2b8c45f08a6119c909920f243201b66f48475261a004400995c307ed00de233845308be00dc009806d261a5a7490c40fd8dbe17fc29c873d09aa22bc48986fe80db00dc009846700da4894049c615261901b62338f3308ce00dc2299213011e458c136905b09e6014c868921f081a024a01bd05b09e6117c22984670ae2178c90280370a46484c90c9225243e19e48b1826d00da483c029840d21a2024e2ff8eee80db5adc3f34037ad6245c401b8467243d00de90285710bb6178c82d84f308a6119c9868011001e483c1fb84752425003e06d83c3006e014c20685392cc617542e883eb1122205c401800f01fa024c036566381b600dc029853909aa598c45b56b780225ace23a83f6ad63117c8b7457188ce3ccc233845308be15c490c905b09e6484c90e843b0a46489423a85ff243e483c206805321a209cc777c2eb116a3bbc419809b26ee03fa2b8d05b09e6117c229846701b6484c90c843d087615c423784751e66483c90f95bd80a6103429c95bd09a55a769098de9241d598e40b880301fa026c036505ba40a119c868921f2cc60bac45a883111de416ca059222acc7550491254b788de2432902c4671e65416e112803d0e7a23a421185d1296d410616a82e705d64102828d05105a60b949025051a0b60b34828565b8e52598ab2ac59b1e8150cea1980ceac631c742af96308fbb06dc04d94a287e31a841f8848c876f1f741db5593aad20e8c1d0827f2b25531e3ab822ea97b17942ee8658a0e70aac8fc45b18b62531a468c39129790b1637a82c4919f129488e48a98c221a4a3ccc09f0f31063e215876d029241cc46788d1031e22a4238564186fa081a2a9c1c50aa54f9636f80db27c9135e30a83dc87d3452c8b4834b22f9035606d83e905ca173c26b40cf819e063c06a48b98f8a21dc43c892311e2596c3a545bf8a1a142c81e45218b7e148445c88dcac5b02e4b1648cf8b82233c2bd56158eea4dba800c4af200157be16b90c0a8271a54149425784ae021ca09555186624ccaa6ac215042e3c62782cf05225151ee0db947aa6a719b421e52af8c92193c2f952aba6a6117c22b8fe2a3ef4abc8fb92ab08a63fda957d2b91ffe111c95754978bc6176c32a54378bd2178432a540d8bc6176c32952a983b25902951d04524d64b82880c3a70fbe1a8c3e050db8ca21f6419d87629f2f183c31186589edb4efc368491f8c3619020c6c5670f8e18fc19481ed21b6440448f818d25453a8e94d87909ba358547c381651f75340e0418ea299df12b4b4e4ce38bfa089473294b51ba12ac63f086d0955749ac062968e8e2b596499b95d68dd31c5438685f28d530e9c35587c08b474efc36b44e58c460fca064d6e1019105660ac84e48193169406485ab155633522a9c38f2979120e09193ee882705440e1818087fb1ddc7b6858881930ff42d280c915665542064c7d301910ff63ea80c8824f1eac9c040c98b4a0324a3696d881931ba4a3681270192169424883fd29aa50341e586eb09b615141f78a2519b6104c2a9873a882703243528fe10d52183420943fd8dd251b409380c90b4616941fe81a70362120c240966f0aa61ecc397858709b62894a4b43fd8ee6168c06486e919c612441fe8433079233bc55894370be52ac6a3681270b4a005c2f08ab099df168c06486e919c612441fe946d024e16943088f6d002e2ac6512930d1561338e3758587034a06a4b64966e95631ba406485a309b6161c0d281a92d9259bc67186111561338e374849107fa10cc1e4946d0b4a17ccb588a0e8dd351b4b6644858eee17cc2198588824f12442e28126883b1ba4375901a824f049c20e873709e603242488ce30b4e16942d48cff0ee6) (ReplayFast.packedGroup 6 0x12c435c481d82da26cc0ed81d906da4f144d8836f135907761c8819183b24f1a0b6c1db03ae05b4b3189ae82db354c40e816d28c226c40ed81d9138206444d682ab064647f48fc916121861e341c891fb04ce264a0c8c1c928c226c40ed831d067e26b44ba82ab032226fc468899303ba42a20c8d461136227041558975103a05b40ed86b10c7650dc0c8920303ba0e444c9416d82da2076a3089b1135a0ddc40e416d82da20769b4895c82db1f5c0e483bb135a07240b694611362075c19a833f135e25d4155881d03ba264c1c888d1286e3bc240ec1db215105b60ed89ad02da0bac16b82e30686430a0b6c9ad02be51844d881db004e075c00b816d02260d0cb2d89af05564034170903e82db07344de859d039a26f40dd86fb135a51844d8814103b6075c0b6881d10be0d0cb2d9547135e1c9c4dc956f05c2437aa30c1db03b20e1c9e2506182b64182a0ac7c901a54f3e1c9936ea78729ac531855d14cd4bae0429454a5171b0c365966e9d734f0c75c4a1f871a060a321c61b0bfa086432146f98c1217ec85e447da06a16fc81b4105803206c42d987d90d4204142f285dd0be21c8cb3d966f0dea4a1437c4105820a43a406180bf035a4a2c975849108fa287c80c801906860c749e7948928914f3e50789f3145e281250fc1ad0342287c80c96290269287e0d681a1003204d480c94892c02287c51685571449287e2b0855b143d4bae35087d90dae006435080c3036216cc9ad86450c960fe424386750ee6595a945c1050d421f640d881ad034216cc39396a30f824fdc80c91c78ee64e8a5fad28b17ea471c22091aea517470c8e984492355269e3e780d2820b068405f810525121a840d6807308fa269c2408d56a51351549fb49a78fb21b5c32583db27ed04164d3810508f21a843ec80c3017e06b40d0813528aa1b4494480172cee355a944c01929e658a46ab49a7820a43a43508343063a06c42d98751134e4d6a878d0f1014d49e697591a499d300643bc877d2d29269e00c864b0c8a1b2424881b10b6633a4498876f03b256c45f9959d134e256c4cd82ed1329496e16a9578a25f143c27c92889fc7142c28484f5251537466e893ce820b3f8c35080c3017e06c42d9810526b619141fc848721db19d421e41058d420412874c4bb2c2d3f8e7f190e89fb33f6492d816320a943a60d3956aa0c3076c0ec877f06d53f8e35087d9036216cc23c877326b61b5a782d5b1153903560b080d49c371f3470d45778aee575a5fcc60507a529060df8a398972528a51ac7d927e51a6e34d8bf8945f16647a043cb8f9e0f2a515c2792d15289e2cd937294431f64328875c942f026411e8fb2942353547824a0b8f6a1e4a503c6fd065a24aa4e8c77507164ec24b7c71f064e1d22452c7b30f251e660a1859706fe1e6235dc4af037e416c04e89d0892b125445245df89721aea194c63f065257121e5ced327e90f1618e8ed480531a84368401fa29642ac133918e8033007cb7c8a2b28c20f14515969f144e177c4b7802900325c0451c859514210f162da8a1728c20f142aa8a06878b0f141e58a0b144214ac3898a2b8b92285a505ca0b145d284608983c50796279696a906109f64a222efca2b0bbe550c4f295431422550c2ef8fe29457177c51a8a2b1481233e34b88ce948343a42ac85c9148143a62e48a268bbf0f141e585de946b28d4517c5c9145d417627a905c846b0d14328823480f71b9403d4a2b8aaa15745154a359442158c51a50db868a04e27f8c7cd0d79282e2b08a0a942354ec2aa8a109fc7289c503c55b140d2796510953b14151f7625887dc93b31a642569414938f026c7a649858e521d7a43ac81b10ea0eaa42ac2211b1d179e2f390b88bdf43b485c45e7a2ae09947e241ab83561f0218ac27321d10ae6394831480f703741a582b910aa4df202ac07b00a913662d485a709b10cce1ce83990665073e0e7803900f2529a2efc10f0a590f26a9083c924f2114c7f143c9889611947f843c78e52436a00fd0b9078a0f1cb00801f23120f248e283cb23b617bc01489c7059245cc16183490bcd007e79183c5078e580400f83c9238a0f2c8ed89c70bbe45cc19c89d90556179e4f2857323c9177e2f7802906720b0200fc01f0bbe179c4c290b92c060894110912f23ce46249e08e210eae45cc8f582d5138d5c2630490e4ae0f46b422591c4ae0b4b741e954058f661ea43af5011a0221af2888c09120a319f488848a58b1e2292820d04120a13e460528bf2941b0c2410749e587920f2c4f2946514193cfe79f82251f214e5ea028ede876b1f5c9cb41c5838a0e4c1da50dfa23e434416590deae0745d48f882d521755c061e483cb0e0945268a48fb704ca42a2b7fc7d72899576e3ef93a8831f163c0c755338ace576aa30c7132a6522f61f094610ab622f2b7ec72911fd5bee95e928d0a064b12b7cc3c70796385aa9dc3cb0ac215942ab8a412d4628ba99bc23d2de90ec63e7953b266e0ec2b7bc6a1090d5bd6a9c94731c7120de0628836aa17542c99756f38bb217943228f6ca7c31ca418a93e102511bce37984e8ade30cf4a145471824651c29fccb2727f22cdab77c1c32a315bb60e487e1066a0eea8a0d1412dda2ec42b28b9aaddb159c2b08b9ea48b491488982d924bd33162b3856119895baeb51935927a5435e559960ca03b)) (q (ReplayFast.packedGroup 6 0x76c0ec93c5023625144f789c313da06f434c837b0972266414495d7065a0c7c4bf4363935a076c0ec93c5023623444a289ef138627b40de869906f60d8c25c89990512575a468c9ad02360e760ec837106de272c4a08995139a0e7446849ad815a076c0ec93c50236278c4a389c513fa0dd44cd8a9d0506024433e948313f61f2c520496ba90627ea468c1c1153a0a0c04888d0815b172405644718faa4d121cec7cb139902b678280ac82df0ce41ce40ad82de076c0ec93c50236075c056899912b626940a081bb08e225e4895834f05220a3c4b5899712b252644cd496b85562652238c1db03b24f1423849598b4a046c1cf81db03ae1f3ca81887b10e6066c4b588ea815b076c0ec93c508e202b4787416fa932274c0ed81d9278a26b408d81d9050619f4347816f12c627ec4fe81bb13b105be0ec82830d1e19f40b789db0236075c4f889bb03820dcc4b889590d3212b484e9125042a3eba4f8c9db03b227c20b7c9db03b205bc4fd89f192da0dcc8a6416f93b607644f88a9d050602443478a1912c627f40a081bb0b3a33bc46e881b02de0ddc4e24a198cfa046c0eb81c113760dcc4b88699095a54147d749f193a6076c0ec93c5135b26b44cd49db93a6076c0ec93c5133225844f681bb03b607649e2811b050619f434789ef13b316744ec49d384c2076c0ec93c508e226ee0ec914c8e731a643e5936b0e72177a4d6c9ad229925fe4e9897f13e10a2643c88f110f6202c08d81d92ba20a24838499386de0c7c839497f83b6075c19d82b892f3076c8b54863a256218c856496b8e36545a49fd4f70b8124060a881c329d507c63728d4d03e10cde0ed81d7066d234633e8a38851319f40488288866f0cdc15c48cf83b6075cb314863842e3c6a3d3c0911de115d61bd89c288e7008c2f6843b0b1e167451d94ff12e111c6238847313320e044b0447386ea0ddc4ad4471932a270c1bc895e873b076c0eb93bc86c70cac1b7897e85f3048c039426b83ae3c22133c7cb0d2e501ca9c418f84c2008c0ec80171f2105b6a4589728237046c0b6893f11a23af4261411b82da3cfc08d896b119e128c75e895482373cfc511816d023624fc0ed81d703b255849b2829f12761ee434a87ad0f6a255405881a7035a53b41b5944d128a1f2c0ec89470382063c49e837122a642d4133911c831f251c0e08945128616940c7826b03820e741ca894112720c7c15581412676218c2cd8591129e2534a78895084d70e740ed81d703b247fc8b282f9226d063e4a2894b03b20db44dd8a9d05062224a7f818f12a1046e511816d03b6075c0ec9561053e1ee43da81a729da0dac08d897f12fa0d8c4bc411b82da046cab087b929da1eb4135944d13a909ae0b6956103ae076408d826b03b61ed414f81a706d6278c4e28363855645ba135c9012ac1046e79f81bf0b4a288c0b6893f03ae0764135811b08e226d41b19561053e1ee434a80b129da1e9c4ed447184d6076c0ec8399a2de0d2c8a9411b86921f3c1d4893f03b2233c75e898f02360db41b9899312e22a74141956111121a54a7f818f1475046e05c81bf03ae0764ab0829f0f721a543da81a7035a53b44ef95050f9e0e6443f933b10f621c4239847107be10a42a88589146228ec390811b0ae909ae0b68f3f04d6076c0eb81d92ac24d9414f87b52a5e27ba467c93f03ae07649b28a1c84d706fc49f81db04d651fc1b189e720c228642c88ce512cd0d8eb168467119d09ae49f81d906da0d8c4f3826b13322a7414180910cfa3212135c1d921be321413582712145437e0ec826904de428a79fc8d102da24fc50d8a2313163af451e86970b56076c0eb81d92ac20a7c4a9896b0f721eb43da80b1034e53b41b589dd13da1e9ca2689fa8f4f0e740ed81d703b21f340de916f22a644b417cc34d05ef0d3c17b82f90f4d3af60eb81d926c9288e0b681d703b24d945114d57acd60e5a512c71b0635288e0b6893f144628944b5895509462872512c1d7015d288e46881d7147a25ac05749bd8172034a4b5c8d102da24fc4de896b12a526f6468816d127e12e42528a1a9377251c4a28373127126d6837947f12d712844a5459592d628dc4b68595144925ae4da896b0b1a25a24dac5910b36288a4d9c63d1c3515de0de87cd0aed26b64d6895b06e626624d6c37106fe25824c9c9a913fa0dc44f7436383b607641b18365034e1ed4954495d9e7e3af475d493f818a1ab495448d182da55840eb94dd03b24d9414f81a10f5a54f20b6c9ad11a2264c0b685ed0bc21a4c806481d8bda178434981d92d262fca0b6c81d02da26cc86f89ad127e26f4a3f859d0b32163c4ae89b524f626ea49fc8d1132624fc04e89ad21be45847e180230bda005c25d96770876355a8b0c8d1132626b480650dfa18626f4257893ea1871f4ca36503f8d2e1284ae8500d83b22fca0b4c2d302d13c3e0ec9510935b5a4c468c9ad2b622342778c67d2b392346468868f2b3926fe34795b12b3926b61ca819111a326b4468895c937312b499d49ad82da26cc4df89ad06fa17244de89b920de24fa4e0c1db03b20e2c9e249b98b3a17244de49b1812256724d7c4ad12eb1674a3f48d1937e20740b689b30f9a0e5449f963b10f223c446881d703b20a0c33e84b12a461ae2468c16d136626fc49f87cd2c7621e447881d703b225d41418f0f0cfa) (q (ReplayFast.packedGroup 6 0x50411e961b1c7210a4428884d11c621c4840886928de521c3cd87670eda17042e189510b3614ec2c1894d09b6253a4f7c9710b92046c4f78a1b134a25b411e81b7013238e4a39949e93df008c4b88017014a11cc4f7811b03b2259c50b899e93df02b41a48397023627bc4ad89f910a2478ca33897303da27f6467899693f3202c04d953893df046c11e809d2de925c605683930b9202b41b6811b12e2252c4a989472a0621ec43894c3085202b408d838d072a53fc4a2893d285e25424b8c0ad0236207c4b88a1b071a0e544f689a5047a586c71c8429109a53fc434950f146d25c608d80b7015a0db43e78971072a522c4cf4971823602b41b687cf210e540c43d8871297651fa40fc0ad06da046c4fa838d072a278c4cd823d2c3638e4214884d29fe21a440f89f888e717242398971143a28f4056836d02360e4c1c6839513fa27bc4d49503047a38a2239c9550b9228f450e80ad06da4cdc4fe847328fd4cde056811b07220e1c4d489ef01324cda0b4cf9502d23edaa16c2e1040d50961c980aca80f37dc09a53f598da31bc2aa8c6a9fdb017c7f653db8f9650e29a3c09b268d4f560ad877f2a9213b41b353c78e1e137c29553bf8132514a9c9c15b29294d768b08180a5e3023c33c825a943f053c50f50ef817206f404e948b08561e76068879d285a2012769d33f087a19d43ca4ba7838650a24c2c7d113092d965b2948317452d965aa936916f6070c5d3831d063e4bc45b24ba79426418c5d08ba70e262e642c6936916f607043e7933310f6238c9ae85c0974f4da45bd81c10b6a284c8318ba1174e043c5cc8eb916aa16341968ed32c1d431687782d721894e46061802aa6cb0dfca3f535d895e298a99ad5e52b914cc605180a11bd14c06aa3965f0e264d6c8038ef6a5ff49ac245968e88ff19b43098623261a004400983f707f210f423f91650eee3e143e087d10ca54bf630685270dd61d5c38c52cf8a4e5632959c04501514abe2f485e10cb1018e2f486250c46018c01552a98be624c432952a1a652067ca78529b8aaa5722947c395030d4a163758523273149ee31281d70c1a1d4c445966f0cee17ca2b8c0350ae2561292dc03100e1189e313964aa4a70cac176401980325afa90fc0192d99480e00c929aa3fb0064b7951fb803253822eac0190ba947e600c92ae8dd3006437443fd80320ff2751c0191d45121600c84848eef00643bb516580325b127b6c0191ed9056600c81588b4700642d151618032533a8a6c0192c3144de00c961ca25f00649c8512580325912092c0190249440600c969aa1bf0064b4a50a58032518a633c01918cd428e00c92b29f0700647c150a180324cd2803c019200d427e00c955aa0e70064852501d803242827d4c01929113e4600c94f29f1b00649984f3f80324a3a787c019213d3c1600c94d89de300649674ebd80324f6a749c019277d3a4600c92a09d1f00647c6492580322492745c01926b904f600c813c831300640c44e7980324a126fbc01925fd37a600c93008057006401545f3803217ca6d6d5ef215126764d28567133936ae05689c1072a2582519c03d145b1b8492d4a09945a2854507855d141128b651685670ab628ca516ca3f0abe28b20d5c1a9035514c62ee85309b0306f41d94a278376289a6afc50b225d353634c8ff086531c7c1944d2b86da4072677c7c52c611c563b9878e855b070438a4117822e0ab254ec0b9287915d697e85748d37156c34d4a4180825c2251dc7cf27e928e66d68d9287e3030c1f84a318fc24c3a515c3351bd128960de95d6944716b488045478e46151a50cc08314551a96352921e93e303246c049db819237da4ecc0c91a55274e0648e909387032474749bb819236aa4bcc0c91abd25ae0648e9292b3032473c491d81923a2a3f9c019051a046c9ea44e38be2138a298c5e50a61197618e95f68aeb19cc48e439f865a56da1b1c5131f510d3e3149252869b06e4a6542f78f925092148ca11211a42ac10d8eea851f57fc85a428985a645d20c8c11b138608f44ca40ad823607641448363299a0a3c14480ad052223440c889a5127a5a4c25794bf133651fc2cc8187021e26820c8c191051d0a4614781d9278e02b42f68023087653fc144899f134610ac8cb428f815a4da4147414982921972147c1d90aea0a0c33e80ad05020a2408d81d7229a44ac148828f12aa251c17b911d092212b4a4e895285ef02b40e0948312a50a3e056828f037e06f44b5428f83ae0a2489581d9229a25e46f08091015a0a3c17b87cb0f9a25aa17bc0ad13fa1f3ca418a3c851f046c1478363069e0a441a68289015a0e7c17b87f313fa277c84389590922527451e47f389624e4a2bac28912f215d41b1811b073e076c0eb81d9127a26a44cd80b70d3206f43e69435229a44ac6f08873069a0d3c3f982f711d6045451289968aeb0d8c144811b03b253321b1c1db03b24f141b1899905125a4c787436383b20a0c0ed81d9278a02b44a28289023619f434789ef26d21a64258963d13c50a26144857506c60dc41b78191132926b62578a2e86c70d8c2ba82890322266c1ba89c491a312eca4e457591a2076c0ec93c50512278c0c88575133125fe7d982631f29234614494bf01590a26056936905110e76258809d0d024e4a1b1d36901590a260569483135a046c1ce8363135a) (ReplayFast.packedGroup 6 0x6f41d5869910f2260c47884b72bb114ee1ce816907721db43cd439d84da0ee408d80b70a7627f446789df0d321f1440e89dd037e0e7240ec8cf03ae1f8ca1b8f0912f914ee1c880ac871f11cc0ed853a84db09b40b480ad071e207404e809b284a0e444ad438f815a008c00b9693071e029a428c1db109b45bc8ec82d5216909b60b482f3023611cc0f6826c903b076c406cf951f6e0b547e6479b868e2d7c144426d82d211cc3b6898304da12dc4c7476d929a0ee61dc834529a114ee17a917b05c242a21dcc1691aa611cc0ed93d3023609b4248961710a207b445689de84db046c05b80ad06da14ec0f689d513be06f41dc86990f3653e47d7956304da265a29dc11b016e02b41b68981131e06f41dc86990f3653e47d7956304da25ca239c1db03ae11ca1dcc32b063e25f215cc1db09250a260ed818fa32242ac16a916882d304fc056836d02361db40b486a105720a243c6853b077212ec4a98a3f031e27ec19b87c91099063e05681dd0726063c4d243b9827e05a435080ad05720a243c687890da218c43b681d7077208bc18e880d128e07741c9818f127920360df946713fe390c0ed81d713e627dc9388eef0e3e27521dcc7cf015a0db4ae485b5023607643c6880d210e0244ace8bf3077120360eb81db0b6a02b41b695c914123bbc1d4895712922a1ca5943b9933a26aa19bc11b016e02b41b684bb147e26943e4948a857305a415c87e1027e1a8405683370f1a4abc36843379aa60ae60ed81d7066e09ac9578757101a0ae41dc89d4901b09ac4068757255d0cde09f81690eda0cdc4c0416d823602b41b69087012202dcace816c866f1a84056836d0f1a1e24368883f0976262c957947f0e2651e20b4c76d015a0db408d81d902d21e3419b881d131e24ec4c087cd210e1e6c048960a903b05a42f085e90cae09aa19bc169015a1e342f483910726063c4b9826b286e4d2419b83b9132d1656263848c8513075c40e4169815a1e340b4818f0eda009c00b85c9129a1c4c08982890b2a4184ad8959d128a256c2cd89a48513076c81b8289217525362f081d70bd2194c119481da98e08ca0b4c0ad072a1e243b6940302d220744d44169815a0e541c9815f02d225843e5811b0d3202b41b6881d129a266a0b4c0ad072a05a24a6d47f2c7a119c843494b837e03424a2c11b145225344f4896928f626823b6c4912dba1db2483c7db2aa51db6248813f0eda241c4aa84af1479241e25884ad12a522b625c89dc8773046c0eb83b890a3263c49d84b9131520360eb8a11065642aa3b6c6a10a7702b43c68d6289273baca748f1688e7449c84682d5226504fe239813f093212ac5004473929604fc2498948827f02b41b6811b08e61a6409f853b016e20343b6963d2ac6119c4da480d837e02dc3e588ad1146203446d890701a2170423395648edb14ec2398851284e04fc08d87cb0eda243cab2844f08a63d3249cc59d138d2146056811b13ea0e441c98387133e259ca3d89e68edb06fc08d80b7015a202c068876d13ea0e441c9899f0132259a3b6c1bf016e202c06887cb11c6170422894268a7711cc09f87cb015a046c4a5876d128e0e4c1c88387127224f44a289410376050411e8e3910a2238c410887121024c6c9078a2728de045429d8951129a0f7c4a7881f89b615323b6c94b027e046c2398699015a0db44da95030382447443d8871089e530a09fc13f015a1db41c981cd12d91db608d876d016e11cc09f8699015a0db40ec881f12ce27d41ca963d2ac644444cf4961823602dc34c80ad06da07644fd896d2c7a558c1ca867d01222fcc4d2481f82361db405b8473027e1a64056836d103e25844b1481f823602dc2398699015a0db440f89618f9a58f4ab1963b10f621c422994268edb04fc23980ad023624e44a58393071a0e5440f8945127a08f40c5961b0ece1db4214944112a105a640e893c827f04fc2e48952827f11cc09f896102d2008c0af8017014a06dc08d80b701360344402934d26d625c44cd823d13c525c635885e10bda1a4c80681cd134905a608d80b7015a0db40b44961815a0e44239879b0b9227ea3cdc11b016e1a64056836d0f3521a681e902705aa402a3d3d43704d51e6eb1e87a72ac504fe4e0811b08e61e6c05b80ad06da04fc1c3899b02d3026cab1413f88e61e6c0db811b016e02b41b68099293e558c403881b0046057c00b80a5015a0db40ed81d9070e59ac09f816913891e6e0af80ad06da046c01181d9002e0e2c1c380a5127a251c828908888e71724239879b10d225844e089ec92c336ac4b081dd1382278a4b0c0ad06da25d2434c11b10d202dc3cd89710b9202b41b68961134626644ad89630f9e522a4ccc1bf015a0db408d89eb13320264a4f880910f2540c4f187752a5527ae056836d0b2227bca3f899a934702b41b68a1b134a27b44fd906121de28da4b0c79b0b9202b44b0838713d925864b888690f3602b44d1838712c1268e0df811b13f2266404c949f100a201c451881b28c2279c4f594c3085216743b980ad06da3b5c09f85889333266483089a293f302b44f78387133127be0df80ad06da046c04c9397293d21a63cd89710b9202b449c8953128a41844a88591070e02b41b6947f128d1e6e3cd8971137e11ca426c9b1210d1e6e4f789710b9202b41b6811b1272252c4a9893d0376)))) (q (q (ReplayFast.packedGroup 6 0x27b45e449fd874633a43e0489593ee22524fdc27113f309bc7ff49f78ace157c64349f5a02e0bac169922093e70b64164916a93df4fa46028bfd0aba30024f6cbd30ab62f3a24dc49b093e12d45ca49eb8a4655024f4cfbd2356111c8d449e798b657848e584412365278e25a83ca93c30dc4ae449df874a04840d949dd868a2a624ebd041218a403a4eaca6914ba12cc53349cd849e055ca48884293970a5c0d949c986aa4d624e3c05d00b206ca4e2c0ef0dee387a4e0c41b044a363a4dfc5f9260d26d63048ec291cb146c472937517f1255e4ab8171036526c63ba83870f2526ae04581b293530bacb0949a5887610e433a858693470a647b749a19f923ef420d8ebe933f2d7c5a48207064e2d321c7c38f1fd926761c7927a8c4f0e3c313499b871e4aa24ccc38f260111fe1c7847e932f0e3c9454995871e5a124c8c38f2d6d19a61c78668931f0e3cb724981871e5bba00cc38f0031095e1c78256858b0e3c16246a9871e1aa24bec38f2cf125d61c78f9892e70e3cb244971871e44924b6c38f2b0d25a61c7967a92cf0e3cb374963871e59324b0c38f25bd257e1c7969892af0e3c8264955871e3e7a4a9c38f20851d961c787648deb0e3c37a4951871e54624a7c38f1f1903b61c780ec929b0e3c9934949871e3e8a498c38f1261251e1c793a0928b0e3c7474943871e4d6a4a0c38f1d15222e1c7888a927b0e3c7c2493b871e4cb236cc38f0db11b4e1c786d280cf0e3c03347c1871e1f020d9c38f036521d67d690908bc317845cf434d83720df443a834c920f44bc3af4495970a2cf45c68b6d092a2e2a468c38f1fda0fda467d2f1191122b62f285dd0cad2256637855d18d920b62ad8cfa904720b447b8d3e8287050c41148518ac61564643413f8dbe04fa40ecc810aba31f23dec5dd0ca91ebe01982171ce11e9e3028d2e8f37179438c45399cee14e23b6c0332a624d542f64721a62217b2383c4f70832420a2f6c03300a2085c038438f871e381a2f0d6b11761171e312865683e30d2c0f845b38602539229cc5390c3916be01c95788b5b181c16a870685af0b5cb29453b8c7218f456645038abe33e225ec89508490e762f585dd0d250e3e1c78df108860e746fc85ad0b6612f21c7c5af0b6636dc1c7843688e7184c349439d873a16cc2d78473086e37c21cec5b30b5e11cc21b844308a2113c224853b0a061b241ce93ff1cc1140e3de87af0daa140c729453b8892114422187bd0f5e1b446f385038b5a16cc73584bf1ac111ce2f185eb0bda3af423944ef802236ca239c7af071e0e7423984ef1d0e112473044ef88c2113c72844738bb617b42f593ff1ed90e761ce8d6d08a23a1a1cec467089e356a1c7c5db0b5e16cc9a88439004a0e3c73084671aa10e3e23084631ad90cde328823885731c9439187b9214a5302149c33d0e52596c3b18625041a04e4979933884db13bc375876f0f2508d611182211ed107763e98c9083231c849dd416da4d641120b4c0bf01863e4209fc6090082140c6df40a5910a220c47788f72631008e0b4894102d204fc056802303b2005c0b6899503ba27141c383930322257c05280991f65077605680230bda0ea40ee87cd0f921f3c4e6820713961a8446884bb072e241c830843c83bb0ea44ca811b016e02b41b681db03b258ec43d887310424d340ee895f072e02649df90612cd612444e4819d1dbe171c4e541dd932a046c05b80ad06da0e340c8936b139a23444e584af291505be14987a3290d05b60b4816d139a02b41c889c5072a0e744af416d815a0e544df4169827e046c0eb801704da1a840b7816d02d24abc36b86d11e12124425d96771276260c4c8898b046a159c35d81dd12e505a60b6816f04da05a40ed81d70f561f84a86879a82db09b40b78169027e076c19b8d5321d24f4c23982b9071e14ec4c18981131612d43e7816d0d92214229dc11b03da01ac4eb438f823624ec0f68942866f05bc13687d9027e1a840eb80171e121b5c3688983092212ecb3b898b1aa608d60b781d71e1202b41b69335130105be13681d7046a09b4a33838f02d202b41b6811b0bc2075c00b816f13fe255c50a81bd016e0cdc1d58a3f10f612d43e7880b20e2034ca3f910910a21064119930d0d920ee623391b282df09b4a3380ad06da05bc4a38949066e254c25396e0866f04fc2c5826c82df05bc1dc826d28ce0e3c09f8169066e14ec2c5811b016e283c4fd84ab282914ee08d81bf0f8e14ec25a85670b86238440492fa8a77046c05b89f3095e034a19bc71f28ce02b41b681d7046618c419b89f30f9206f46c08f7710ee248c2c58747141e282437e8123140a40644b2853b09220bb229dc4af10a10cde318871f2b8a0cdc2c589fa866f18c438f95c5015a0db408d87c9037a36047bb887b083e202c4289071066e1b244d843b984da04fc4a1946713c22754056836d13ae162cb7189dc871f09b40ed81d7063a280c3289467277a0ee41c7832d13a90ee61798323071d0e763e680ad06da046c258809b210d0e3e4f0831f13fd0a26393875e84db09b4144838f0f4e24ea1c7c1d704660a242f085e90ca50a2613681690236076c9e9894308e60e3c0f68289068a24ea136c1db03ae0ee4136839d13c24ef419c87a713210e761ce83b9015a0db408d81db03ae14ec9de831d067250dc1358981131e) (ReplayFast.packedGroup 6 0x45343e045b18d161f4c75e8e790b6152763bb8e930f8108063e981eb03a6075c1004ccf999e1f028fec7d923f931b60798c6ca92b1904a5a8a40a9231f4c3ca548b8d465062a44c9ef1a7e521e3d98ccea8f744bc86787810f8151e6197943717ed10e60468438a8e7271c106546d86b225d25f0cbe103da2f02a1cc93b21bd50964b3958a98435094a1c8c010aca3082a1cc5610ac63012a1bc32b0662081a888c7730f81346e1e58c209a33184c986877300264d4a1d6c7c9075934263d991109837342460d8c210ab2306260dd4390aaa306a684cc17286e305210dc1d31a36085c6cd421583a6346410d82151a1136663768e929a33074c68c82171b31518e2ae92a3165d518619394b297f72fbc6008bfd25362feaa1ec1eb0416251e0e98946a873158ca1bc55d182150965fd8c170ace3052a0ac6e92a8105b60b68eee9953043c72e46cf8f521ed43674b0799520de45834aed9c0e4f22563c58f0b3a2b1a1b8c37915dd0d961b8837f15d9054e1b4815314120d929e8c02107a9261e13589869e3f108c78f53bba7a23ba2561c59d0b322b0a9d0c7c92bb94e5e29a8cd897532ea42cb8ac890eb21d4a964e8d88c61164746497d92fa5a342f9515f9f9a4304132915e8887110c8e85375a16a44b410a91849f4b42bc8da82d522d92d7e1d181b28887471422191e4933f2d7c4cf4abf815a487c3c84abb959a2aec1938abe87f7017c09183fa93f73e944fd8fda8efb1df4633413785c2363a033cdf70056019c09b536b8cee0962932c3a50be63ddc37a8128a23319dc3e049f9a4ca27e488c535b969e2ddc18f8b60a5531f64368869d25512e265c48b870aaa2e329aac01b0411311e6a48e0d04e6364a4cfc99f040e0cc4623535196ee2e34560859d1e81453e8a791b29e2742b48d082251e35316e62d9273229e100c78953378c421cd299ad68104b14cb66f18d1108363822100c201260d4c9e3e98790a62737141318d92a29742ac131914a92ff42d4131915284d354444bf826f04d24272936c2612b2a49b2988d17d1f7209bc85553078d0a1a2c73c904c925f24bc8568fbb04e6468a980c69d243d4b7e328834504714aee46088fea5531a7c90f9104a5172bc42ce8c6ea4f75a34108526d9b8a544c6a4526983d6074c3c28db6888327a422c84411f81499e303889a99570c5c92c87ab0f7232aa7dbc2072dd231aa773c6031dcd00de7db803722f13ec620c840d1f61498e32386c10d92182c01185f32a0219b439d525f8dea437a92ccf77062d41b60e4906ca4af3ddca2e5233835a1b7415252158c9619143a889408117022c90a523187b604e28dfd1bf045d48864a99348a2474f04a9f477d808604e23bcc6050c1257ac891436b86d61de43be5217810a123a8dfc62512c13fa676393131fd146a63348692a2a3182c3c5878512e536ee3058dba9d133a2414751338f721eb43af5125adb63e8288ec6232d19446e1d187c11f4724ec7d151118cf64592885c7b322153b5e76b8256a19f44bc3ad508b8fa6433c3e04f4d9e9a422a1aec67706b9442e33d8f76a1df1dfc93650e982fa04e2867c62707f21cac75e435d86ba0962862c7d30da13ae61c783f88bc33ae42f05091938e0822844c94712c142060f281a126ce178c4b050618bfa58da828c6850fa61a2c3c2904d9eee1f02821c7b306b20c5a820c3a70542210c02c8fdea02f0164107500d8fa2257a7f6c6a3051a046c1d387d9225e1f027efc947041d3eb60dd81b714cd3e8e3bc85f2999f16c439785f29933326466749f5a02e27d4867911a9f3f1a8c146811b074e1a2c7034f99835a068409d477d8efa17ca7c6c0ed27313e1631383f69eff0e5c3c58a092cd53dde398872d0be53d8e33a87c09e9b1d0ca924f4b8b92131a3aac74f0eaa1f027a4d22305413d1e33785f29e8b0a647034ee5895a2a421adc35b1dbf022c6e54ed786b606ca761c7850f161f0264acc9506463302747c05103a939de8a68794818f021c0634e619cc239dc934874124c539de39f874324cd10b63d887bf0da1040e216810288131dbc2f9440788123d2c2038f46881339dc92c840924b939de2038e7688433b947aa8f7f08163d8a203c40708423d12745d12f0eb93a1e04f809d149539de20792569ce343d4a604e61a46648c439e922e9ca7037c7ef4a0d8c5a2832728c1eb03a61bd418786690be538f60d381a10305253e041894f296138e663984c2929f020c4a4817700ba253a714c1c3264136b634587d3132e1e046d64a119422497a703d12f128137e63c38966814b1cf428780a520a537c61808e329bcf53148034dbf8fb243d436b4dbb9c5e194a6dbc947042136ce4b680a89b5b251c2f94dab91fe1d84308912e9b0345840d94c6d98da36b26b6c7d11cf21e3a6b1c2df05c643026b0c2df2169356e6fb8fa699330c8c64c4be397c62f0c5e38327040d3546aef91d682b305642c34d3fa99227ba697d0b51f8609bc8cc4cfb8eee160a648c7ab0f721b52636c2eb1c79316e8a891be979f181c01e8dba947f54a48c74a3d9bd2153251bd6a90ad128a64638568912b22541034a278dd2241a50ed10b25760b5490b4a1b94ce29742ad8a62942b3f0c85a826522a52846175905494131bd41604a05a63e596c31086588b0316040d54a039e922a6a500c7770b1127fe3b9815c93db)) (q (ReplayFast.packedGroup 6 0x5a1c6488c9f1956038ca9d89ef184234fc951811125fe01849df940eaa37546c0f2940f288d327e32d82910c4a4f246488f33027607240e193c10c1e56a464d96731ebe34fca8d8c9f147d51e6a1b9479178d54ee497953b072d3ca611082731e5157de75f82211f2957be1cb825124714ba64cf8a3ea3ff4ba482e91ff2349207640e8206a9fb259ca7e55a9ab524622af5c48d2bc3030ca2355dfa16a3c841109184abbb254c2f955d18c1e4ee218ccf770631572e04f809d148543f652e84af17193bee77d840f21f903f631280fca99b0054986415d803605744e35291a52210647948eeb04e63afa9c3cbed2522143ca6693870dc242a41108f16a49b17ec300924cab6f19cc33b888a9453221439e8a28a48343242a84709a08a43249db85508e071c242e787029e77490479d822521b948b6173922cab63149caa455a99e46088485c559d99364324039558d8e9a2502a7bc63923cd4b564508c9b0a96153431690c89e7310641ff8f3882574a8c104926b041604acb4652998c46195a905c2cb215147fe17090aca1ef039c161505da5d245f2772c4b11dc927ee7c1848693f32ec425c8a6a93cb4b544f2850d20b909d64fc827513f541568ff82d320a941de1739076942328448734315a1ee4a6416a920a84eb09d418a4d2b8d1253da4ebcd2b13ad561e3c38781209928ce51991d0aafb05ec0ba81b2aaf3553432e8206a2171ee48854b93a3d246b422b91d081cf039c5c9556b969a44245ac55618eea254a601cb29180a18ec601555b8ce210da2c0cb4d07962d62076c58101d9554e58586ed16bf03ac0738b5f057d553663b90ab20520bac8c8553f840e18fc5a7863b18e118fe31f9642aa7b19c421e553185ca54c21dcd53d1f7a0ee48d7553daa7a11842318fcaaa7b47bc2328fc6aa772fcc1aa892eaa630b4c8b5552fa15a420c8c9475d8fa21d72888d0ab20520b4c8b44f638fae4442338c6711ec554b652a8b5b09722d62a70cb9b173a12e45304d6384c2538263bcd6320160b8481e4a97952e31dc77242d185a20b9c86640978c8617f404b4d619ac240caa95c7832c4154a64af8fdeaa471c4c3b055218a8e3cfca3d5519945a45baa8bc711128153ae92582c2a92f40cc17591d8a39719dc33987549f83525cb034c6d874a1ca4334486998da21a25aec7d123521d6a4becb5d12f9111ea7592f0888b472c22284471f95111622f84451f81472e7e191c308a6475a223c4472395544e7e191c308a2474a745c7d11d1554463e88792aa1f0684247504d874a4132a0bd17f2156505c64655059f2a42bc22690b2920f1f4448354f78d2251ea7fdcffb02c241f2a7acfc508ca47a2102c247040953ce6399389106d533602094cc850f023c14354ed8bc6176c32b54ebaa2a037a519d033216a47648b78513146553a6819851923b153869788bf28f7b17943de54d989fa4afaa6ac4df19f55346b2794d1235a14548f25417a82e4642a3dc7d128f55346287850b235d16fe2df847d0a2647c258ed26d1d8609a2565c60b0cae178cb03453b8a762c7431f8aca8cbb1974ae5918d0e7a4642a67cf3f0549533601d8f94a9971dd468e54aba9ea41ca9dfc08f005546a63088787235123968d5916f23b2239481951fb91ca42a2717c5d91c5d081610285f2839f03640e7426fa1723f14137919ca39b40e485e82d322ed281e8da91cd089a3f32398c72d0e624294460494fa3063ee4226917e83cb07944a740a5883602924fec7d913f915661bf93be89430484aa643bf8ab2281a133c4a104cd01561df805492e3070c4b84365a9560dec1b24f9f8d0a3e7a840c2972101379e3608de691cb00fc472496f8f9225ba80ed56123f53fce24e8ff285af146c16b45318bd614c2748c023203927360118e90817b02f44e649b18fae26c2a42c0412a61509e252942686b709ec1ad49478d161a1401185f2878307ac4a341cf8782073a35bc7c50d6d4f9628393e48bbf1f2c2ef40d5807a03526e4c1c11b914a960e192a4935340a48bf90ab13524642a0ed00b204609947c349e983da3d5a220c44113d2470c2268fc2a5573e84102942aa52342bc8d982731f7948de805903b04e63e1a7ffd2ab25223ffc22c92b899fb48dc67e52cba05a42bc169916ca4cb47a48d684651f89434617382d121a1496623091d2862749640eb8312a247448c32c425f850a492c12f523ba4763f2ca0e8fc2a47748ec8d5846523ad48ee22f8459236548de91b845508b648ea92fc01b0419492e14283550515490e3ec81db0d82497a91fc6c10d8e18949324fe59fca4b2a092d4850249325664a831f2b5148d62069234a46f490c91b8461247d0ae615c88fea473381c90f957c9f270e2c12f4cfda49648e422b923e972703ac0d9469b97322e4c5b1869b167d140e2818cfc9b571f643af4cad8d0e36aa584c1231612532262bd18522fe11647dc4b098f7625f2580cb011612318c1bb8cac96133e4c1be8c5696032c247c98b00a4ff49fc7fd92b508b24a32a63cf2b083246d2a5dc7171d2552d67b7801b2ab133166628cc10ac632e2a43c5eb0cee4cdc3e053b19bd2153a7b5d48727010d3e1a782329d9b02b489b875727613b167b58ec508963b327b5c465089a3daaa59c5b519b220b62b08567105903b6076898ea94f2fbc602832d1791528e39396d49d7b) (q (ReplayFast.packedGroup 6 0x252400f49cf84ce068409c937b2a9e38949688b33166e2ad4593865d271a273c5928b2d0ac64f2a712d54f0b2a099c0d0813901e61d044978b33166e2ad45939099199a197437d89cf165a158c2cd94f50a41273e37d89cf1642372459749cf8a4e52bc9c049278cba2ec45358b9f17062b345d9859b06fe41ba3a0cf99129204e22cac5950d42099c862459584ce230447f906d0b2a06843a0968f29924014a9289268e834c7c9748740924f249c8dc49118a524c223a0cb33166e2c9c5918b29122e51822cac1391f32099cab681a126f6230447f906d01560e7e9798e29228d0d7e09190452d1a083a133c39f15960e7c1af863103424dec2ca8d5304ce31cc3a08bf316662cd45288b27163e12e40df86991a9a38944878911101621f4838943506da059c4e78ab48e830d7c6a9839f0b2a04e40d080ab25e6043c0be92d116662cd45288b2716462cb459084b9063e28ba133c595073e18c40d0874117e62e5c5998b3514a22cac13387cb0d2e3b8435e890f10e21144a1347418b2a0e7c09c86312ada3e640d0937b172e02ac714810f02fa4b443a04267966a29441338b2a8e832ccc5978b3516562cb43e586970b321554808459582723e644a4835f073e1d047bf85d90bb6183c9578e530b2a0fe4b2390d49ca713147294f7f82723e644a4835f073e1d040ec81a11efe3f04978867929ba1ab431292389f8304e40d0835f073e1d047cc89491efe4abc32b8623091d3dfe5cb84c509ca35445d0c927236d2e665d28ac5270e2e824f6c1d92b1923ce4798ba30aae2e6a479c55b0ac22e623a0c39f06be048c393911d0cae18343e8875e873f0d7c09c956d1f3206849bd864b0c8a008c45e8f290e821b243608d5311e6503c1cf89ed16662cbc5288b290ab63d824f6c0230d8223cc6a986c90c8a09a450a9501091a0fe475c801d03863dfa1cfc09100864a0c735873b2bda0e7c52e8b85171a2ddc59e84a30f9e25fc843474182720d7c3258645117a55b40d0874113d93ca601187d927a61ca43af8e590dda50e24f6c6450c963ca44f68bf316662cbc594855b07b64992794c023260244ca4f6d3ff0046191432580ab021e05f4ac692d129a22cb245ec0230fb204e409192ad0e4e484c14481a30dd652748324741827206841af8f9912921d0445e86c50c960f6c4f68b33165e2ca42ad926493db008c62393bf0cf224d245ed66925e211123a0c0230fb2048c95692130512068cadb86eb21bd0e7e5998b23165e294459488bd16550d7e1cf8fc1073e0d7c7cc81a1281e1b244f692a31e521d0480285e693db0ed41cf86c9027206848509147015627b28a3c10f0bc2267c8c450a180460e7c3608123255a44740d185b0873f196c1af8f990342503c1cf92f321422fcc5998b3714a22ad4a31809b1f8942861cf8f29a5e602aa1cfc3b506be068479492ad073e070c5f98ab5166e2c9c5918a51064e026c7dc4f299e522ccc59b8b2716462cbc193855d23113ca64cf801e873f4b24956435f8cb604e47cc81a112920d7c30593c92b2a1b2436393c10c42188c4a987fb29920d74802826f0e810d7e09c8f9912920ed431881a106be4bcc79490052a4a2cdc5938b2f156a1c741cf8b209e534bcc1da81a125c23e84822953b1f2e2ccc59b8b2914a2159c7b085ff07910d7e09c8f9912920ed431881a106be048c88e86590c1e3ca424892e916662cdc5938b29228e2c8a794cc910aa2326c3fd92f1126927b64cf91891e323ee48c280cb27850d7e1da863103424ba44f68b33166e2c9c5918b2f14a212440de835e9293076402180832b2e37dc4a449ed83424ba43a0cb33166e2cbc528855d1ec10d7e1938e42842b2d54103855d16b1068643a835f042a0a440eb86251e6604ec0d087410c1657ec32b87d911e6503c07e8c6d247d23ce33793be8e830a44312835f21424abc32b860d280a1d0480680fc8e830d7c09c82910c4a428432b860d280a183c9578d531e6604ec0e181a10e6e07943a0900d0522189432b860f0c1a0d7c6a981eb2b52326cace88f313da3bcca6382e12bd11d0614895a92a7628fc5f687412bee326c79492fe93db0a44312835f2b5256744f650a182720a443128f33027606840eb835f0fb2192c908940f04164f4c394875f1cb21bb485089fca4230d7c908951b2bbe0d7c09c82910c4a3ccc09d81a10c961f6410a81d70daa57fc4ce80610ebe1c8c9d5848f097d546e09c82910c4a3ccc09d81c30342546c32581d71aa654ec9e993410d4657ba908c13905221894799813b03860684a8d82152b520d7c49792112bbf1b1435089172bbd48463ec81d7133a5014144875f12be17549a08251058e27b25fed37b25e6070c3e8895491e72fbc6008bdb17fa0c9490888f2abff1f64b39952927a650146748e58a77f1f6432586450baa56343af4eb98c463ae29c3c7cb02854abe899860d1f690d7e1af8874993f50dc660832f18b90d7e10a81390cb656a4148862527823ccc9e4860d0c1e04ec0d081c30392546c64f86c50d9a4abc3a089ef1f421ccc45092a30f824d641af940e8e830a44ad48a3f2a762fb4afb8fa10e823ca43e192ff9de642a41659386a55f196c09c82910c4a3ccc09d81a10386546c0e493c10c1a4f24ad48c9b25d21c244f74c9f8272196c14886251e6604ec0d081c32a3607249e495a9255e) (ReplayFast.packedGroup 6 0x444084906d03ba267c341887e83bb0c5438481dd23111c2630793c083bb04e40848111062a1894799813b038655b40658261103a176c2ee860d03ba1a0c095820d112a006c38486c50d9a0c4c82e830f1c96410c3e047098196008c65580a729d5077640e860d0bba04e408483150c4a032c64d820b0d46077436687150e1213c42954313a2d242ac18982d5232120769e083148d071a8ca5543138626505a102c023040a503a18ac139103a192c1ed8023103a47f432588bd02723ca4836956d26f62444148935b062a1a0c481801d07f25802481c90307f23ae400881c30225240eb00935a8d072074488813905220c54794802323fa192c3ec8737019609842798109144e17ac16087131e4647ac8b991ad217200d45164315a0da04e4794935b004647f432588bd0fb21ac40658261143623cc0848a270cbe17ac1608713062a2d642ad8b54862b273c20c806926ae0c543418903106a439486382cb21f1273e4e782e105963bb24e7cf3505923c0a479c8f3171124468c481390522008c40e91fd0c9622f43ec906d1222043c513869d16f61b52488c31317112076836881d0c1e24444e7899e922324448c4481d922204e483680cb231220744cf931f277a4b84396862101c653ac49396012b460fe2488c1390522008c5cc8b910c1e3e5c48886c50d9a5a1c584900492233244b0f94c9122217825cccf990ff641b443f4b9182720a448369141021e33f45bdc49106264d425b2d4c919b104a6325802323fa1f64b348c910daa4d040948d990ebd29363ec8023280a1d7c4af85d5149a082a583cf39246a3cda55dd70723d1293612380fc940b411492049cfa7822812493cc9f16ee2d3c1968b9090ff267c9518895200a0cbc19594d3193d214630796ce905f58ac272482197622dfc1968b58903b4bcc4cf4741840e214440e46b5a5723fdc23392b48cbb55ecb4e8a668b7320bc87245b78c260f6a2cac7610a931acc09c43b58c7a308a1cfc60f24610c4e78c917f08324622133c09f013a2932065c5c90195095652e8099158109461e09472834315247c640cba6f604e40d0956d04ce09441da80cb0626095405687610c224e0c87a947b201a19bc3fc938d0d690c4e3c6876084ab099c065876104a21e34011825104ce032c3b0861102724e0c87a8737076a55b47cc81a126f609549798e29021e2ff43fc836728f62d94336866f2bea3974ae7965106264be48a585551efd0c4e78d90ad22fa44ac01989f322710956128826701961d8430890f52ada008c4e7947a8197068412a8b37076a2c9c5998a510b2a2ad41cf8255034229442ca831306da2ad459b83b5164e2ccc128813901e64dec5908397065a1dd443f887b10423b6459885892a92507c26d8b2f0aba3cf488480cb1fa916560d08255166e0ed4593956d1f3204e49bd8e29021e2cbc59683bf16410c4e12a81a1166e0ed45938b3304ce04e455a8313073f2cb42b1859b22422c82189c4f316420df41968e61245e43642948567210648aa12ac25106261e3412a8267034204e472e865d29a22e7a189c3b52ada3e640d0813926f60e7c12a83b504a2099c0d08595024216dc493861129f6273c18945b78b2a0484011825504a255b40d081390d0a1a2c18980ab29f616da2cac255076a099c0d08595124e1654011825504a255b40d08139015616de2db85e104dd16de3e9868b0d0a282c6678f6b0ede471a2cac02304aa0ed4128956d034204e49bd87870f0218443fc8367139e15642f0918923ca46748708abb0b360dfc58345598246333c4be87b91cb63f8212ac25104aa1e2c3c283b50272043c1cb878d06da099c0d080230ab2165432e8bb1159a2e0c4d78bb28b2b1a1434587410576495a2acc25104aa0ed409c810f0f1a099c0d080f3133e19748c4918b17622b341038b8314d616dc2dc80990d7e064c2ac42558272043c1da8267034209540568139021e0ed412887870f0218443878595133e273c2f98f7707824c7a4e7c66f015609a23a0c6851d2641322cac1391f324c448be8949229509568ff820715722d341bf8e6084a355b47cc81a102724dec2ca825125e638a4087874104aa0db40be89cf16662cd45938b2f165a294425c929a939f3894a928b631efe15545d28a6316f6166483742558e82094409c937b25e6099c0d082550ec24e0c3fc83671dc21ad65938b231642264c59242558e8204e4128810f1f3255b49bd8e2925e6165413381a10bc2267c12a924724922ccc59a8b270d6a0f2a3a0c1c504a10956968874104e909464e78d530272099c3b0938321ea16547cc81a126f6008c7a6836d0e260e5cb6a900d0e221c9c89787f9142659ac3fa874104a209547858b9916662ad45938b2d0b3651fa5ccc0f31c4a54945b18b991eff2d9c5bf831f16b12e662aa8b9896c72d8c5bc831f16a53c2e2488f0b172d3d364e78d530b2a099c3b0938321ea06847708b33166a2ad45938a51097240343898b2116462cb418f96549dc34b443a0892e9ca709547c849cf876a273c1b6859504ce068409c8e5316662cdc59a8ab5164e294432e906f0b3616441cb8b2d2b622cc2729c3b50b2a04e44e7836d04ce3e640d080f326f638944cf89df036a394c5d88b83159a2ecc53589f90f9e540c2ac809910f6064cadd4e539ca61d047a64e538bde1d0caf14e25947e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b8c6d880ad205e0c5416882bd0a6202f4a2a42d1a78a0b4444a886093070c749718983068e0d7c18093c51e1a2c045818861190a225465b925316193dfe1198f091e193ad63e188a11c65086e10d80269c2b42b48d08f1b232a399402995b2843709fc130821b1c29205e40b82329c2b09fc8ce827f04c242b48d08f1b232640ac11285112105086e6d892d728aa04c409784f3043625b26cdcc2706de30ba652c58f0b3a2c42545cf771a0128169ce8e150bca28024e6cc5f221232024c8cc732d1e2734b17829e930f2c042568b0290c3261c54d88611515261e5808b03055a2c1497b8c5c93072a8c54d8a8b05da292a4bec6292842474a314ceb51f7a11547e1457f84220cec10644e3a16a47541128f2084d742ec8f682251e49057604483d4804f1a2434882810f1a1e143c5839502ba138c013823303ae07ac1e090cf03a6480c1358e331b6e017499c897d272e131c93f426b846607ac0e981d7219e07ec6398e39194a3e1437794c904d5009e1a38ee90a8e433c3938017004e261c9cc811320bd138e19c82810f1a1e143c58d9b02ba0e2c34486910242131c0118ca51eee41349ac831b0782440c502826b99b249fa0aec281072a0e2c3c587850f1a1a2434885350a5603949ac857f04d608cc0eb81eb0782074c90193c712d204c4088812f02ba138caac89911c721102135c347219e09ac4c1457f85020ce43c687850f16366c3448691071614ac9ac853501ca0e540988111098e008c7bb904d1a0218a477889df0afe11026cdd10512bd0d8620c840d240d06ae181830506c206ac0d9421b8436366a7b5c2cf20293d569358209283201642474f53817e4e427a6d5770e053cf6087928e9e732c042ce8b0515ff0dbc57f4f37a502420c8864c659206392c6324f35891a02fc9a94f29a6861f0a505c7ad14150b1607382c497532b1c5d448a58f562292786d60d26a132962e2927f194a3362680d50d068d15967868da48aaf15942ab8d009e1713a49cc93d126c53c0e1e092028d3330946388a8b0d323172776cca30a9d3b965a78e8715f53b865fc860527d53b6604d895c98cb0b446324ed78c164a62743cc7109622a2a73bd0f32276085c7a94d9b9bc6420c6cd4e6192a64e7a34cc1bd0d31396ea4184c69c4b02b43488e790f253766928908321cd0d860d9836121ed1bce3b986f2999300747104abd957a33226ccc58f18fd357ea8889251dd12af67f18d5f0a2a2af26afcfe329b24a4a656c1c3195933f6b5188a1068d330e3d58cc299935bec6af929709ee4b0234cc6991f5d330e3d987b9199d164e2cc8593191532be5b482c1023a04d2656c1872716392a281c50319b1033e04d80ce85a30b446574caba1a2447c1669224994b4e04651c7b30f721eec6674c4d8cda5b2a5afcb5f0581140e4168502957b13fc94346278c4e17ca508d0eb201e058c7cd4903920628424ffcee52d91240e83b911305d2405243fc10f1f4d1cc6a3c93f8882b05dc6d9423784160f043ba81eb03a6082c10490910782006c00e89fe825304a420a8237004632b443f40298052038220acabd025308dc3ec80230c8a105409486c10d0e42942ea875f2ada259a094c129046d105611b8651019508de20a8c4d046e41b43988c4d082a0984358821d120500a601484be993f006c6e54731933e008c398931e989b105455e4b9f94fa026c571425584aa2ca2193cb9f040e318c1938c4c993336c496b4c95ab4655fa20ac4150d9221fa624c1cb2851308e73c879097fb328c18f8cc891a30e3c0d988d1017e00aa5d2c38f0366021c0154b9f99320c7c1968ca485ef0bdc569477d838602843be472d8fa62ada20ad06d045e2e44396899f08291cb6011931f0e5a18848528c90882b2e44130841494833ddc98f441585221054855917f1e3244a4390c72114812e664cf8ddc972308bc0654b8b992a2e2a4d5c08713552e2e1038c49064e31725c4d3671dad2dee4b694b096c3038c4ba4b0987e60fd42f18dd8957b08dc0654903a12e240a37fce870dfd139627283f90036030c9a9873a956f008c73b4a4da29a4c22516c7c9210d286e74986d493f71cec4fd80c307f104a63288128939f01fc90b49119e4242d48ea89c1235510568bf84151e31240e8bf9129231a42ac37c861b292922f652d910914cd21fe1178128903b565c88c8f10882b10548c246838956129c5334641956e08f455e41f38eea0e5a094d06d0c8204a446088ff03e6412c9358f55124e4622320c1292c4623040f981eb03a64dec32087df0396288c12846418252230447f81f3209604ac43a900483e704a446088ff20da4c7c4cf8f990ff604a4460931f212e423c3588b3d16c245fc78c9129231a07cc926803500a24e5432043158e1e1c5c2f9431394b64cec5334205971a2ddc5608b8b0b223d020eec96d014d04a62e480cb02723e64ab683150c4a07743258f290252082c362940f13da29320eec3150c4a3ccc09d81c320da55b47cc81390196077499c9447041e1a8ca2882050bba183c7258fa10f860c4c4939601228250dc6614313862a189409c8f330276070c0ee9339041e511c35180cb1f325144ab682050bba392c307860d04c20c4a102d40f048e1a8c011820524ae1f4c37a41dd82720c5483680cb0222042438481dd133e1a0c935881d2c02249a40ec0cb0272) (ReplayFast.packedGroup 6 0x2b5c5718ae5055a291257cc59715c529e604d8a7895eb19bc9cd943e92ff25fc8cc4af381562c845368ed915a103ae16082bf01d64e321b8c365189e0dc45e34a7fad7a4bc214dc29b26cd164e2c98d99190112b657984ad095e29fa579ca7d0962307a577ce4b16d204844c04399873246624a2c1eb03a62512174c7ab19450b76174924505ba0b8487342e9a48a48b486e42e3a76237a479c42db85d20b8c81e82db23490b8e16e82e320550ba68be919105d240a2073c0e705792a4e053808100fe1b62523c61312070f6c94746b783621efc39d45bf8b1e167457a42818b9216fc13f8f8925a60e2c0b2873704c2131c5598281206647647e191d3216a4d643038163292e19fc8e745bf82ca009c30987d1114a39ac2df930d00263cdcb0b8d5f16c916fe7c4802702ca1f443c987b7098e1dd450587370c2609849868ab325a600544ba828088fb07f41194281a16a47641409518839f16fc23e91eb0a3247920b2c6b7039e0d1c0908f89026a072c62a81650046009c30982610d121e2c1c587850a5e41349ac945f15663dfa35bc1cf068e04847c48135080f072c26342d1993620dc7aa4281a9d2474a0e7c1cf004e3d2c0b286130f161e142e28ab3046609ee6fa897282cb009c7358f4b1f120c7494785c91566240c10391d302ca2bc45238af715f22bbc2b382ac839f009c73581eb03a60ce4011861318aa4c340088013039e19b41ea843d0b921dcc263828104f61e2c6398db685030a044529393196607f47949514839f009c309930d002a08b473583391f120b447a5827b1e3a09842e4838b15660af47e981ce85a3009c309930d002a00441168c551cd60ce47c482610cfa0c74140866f251e17242638ab31526240cb47820705a208442f28e1f039d0b466668ab3098e008c0fe82430be60b44817840713ee2bcc5818b010e3a18e435b95c51dc92a4e11683390916205c244449d893a58fc63c4a8da2ce060224eca8d093a2a4a244c48709120164aac41cf9e4246dc02991d5206647648e18fc3216a45bc2fc81ce9f8342148b74f9ba066476485a82eb23b23c8485a8f9b22593e9e80f82eb21193dfe90e8a329a574b8c6fa4ab3956634aa0b2c1651fb13186a24884298ab51140134af398aa2bcc6304507a0fa4b1428392bc9e4b3c948f641d59efe07520b4c16909193e6e30387ae9f1b07ec8394f898b6e009a792cf252176338c8dd4f85a0e608420eacf21216a46dc8e9916f23863f0c8e7803300a607527bfd1d923a613fc8e7407ba2ae46748e2917300f6476a51ec0e514792a2e5458346807300e49664359860a0d643e04c8f9efe2a4c25a8c8e9eff12dc2598a909eb70e8c15e4f398f563bb2380c70103c53cdea658792804f009c7708f390c463cdcaaa4f39aca2009a79bc3451dad3cb679892090806483278ec3f51c653b86b008e8d9d1a1064b414e8d9e3a10348d34991845a171a102c52b040a13c21facc7313210316b2380c1018a0fd26eccc73098126464c8968f0bb24a526aecf5b05aa3cb24c3c7d529021dcc0d18952804f1724013413fa3b246ac09f91ce8d334594a644167a32e467c2b9919a82cb05940b38f88804f589401346198f021e1c910429f8f021e1c4b94205ab6a14d2077cd5d1bc5009e1028395004e182c2638d2b053e196c76b88ad0b8e1cdc3ab8759236e44b48d58f2123a2476490c93cd006a414c77088810dbe1b840cb91cf22de18740778618853f34ac263860b04c2084c14f95550bca42d48d591d321061454279871923b10a7e1ca87570eb219247124205804e08141d18775053e196cafd8942853f08141c580270cfa0c7411689870eae131c69586990486529414f46998d3231966329198930f009c102877507160e8c3058261098e34ac4b987872356466485a91d318ca261c6464c65a3b20b9c85a4205804e182c18e8c650cb6195c2e384c71a561d646fa89530ee602bc1024d5da106364a632cd2b098e009c1098261063a357413f82d118ca13cc6ec8f391e6d357669584c7004e08b43058f7f0f0a1e2c1a289731bc63a346ae4f7f898e0a047a2844098cb0d14aaa85e52b163192168c21b05a13d16b5e8cb29e1b415417282cd208d3b9652381bb152138e63f9829e837706ec2e14d2ba5ca12c42568aa2990b26449354027ac4a009a5a3c7c70e9124e649c8b46824f049c9d440278b92009a5ced1b923ce338c7914b779f76464c22691968d333a1c34c47db8fb6433a5b2d4dd0981279663981f7106d14164f2850523b613f48d649b983b207f47a249878b3e16645894027804e09f4263897c93072cfc5bc8b9d29f22982430d1ad210642e205ec0a1014602f21afc3011af10b3e1679531215102f60e18fa9280d009e01380bd04fe098418e94b91cb60d7c1198f091dca435c5b68a5d16ee2e341b789ad1bb10d7e13f80ad03d6074c05180a10386501c083894485a331c462e8c6f251626e210dcc5118ba0dcc57840bd863a3dfc013821b017a09fc33e831d2b4636c426382d1067208442f28e1f278a261c85a8699059a45ba168c4c703d6074c3448691015a0c74935937106be0824695958706024f144c382d0817b07ac0e9802704361a24348827f015a024433e831d18e6548471c89912b4636c44c181fd0672480c05e92d726fe51249c6884310c21ee45b240bd98e6)) (q (ReplayFast.packedGroup 6 0x51f4aa485870b064b5456987b9034e4e2442582a7159d16ee3eb944d156a5264568832f0f8e195c52281bf0b82238447885bb15ca18ec35e87a52b8a2b622ddc7c70cae06fc2e082fb91b6219c46f885f15a20e1c56a836d0cae519c83696ed156a0c74569956f29ce1c7c17d8adf15c216ec0f581ed0ee62b7456784db244e161a32bc4af1489164633688a88abf157c3e5924e8abf2ebc3e28bb08a7f52b46a6442d9e9a2f3a215ce891aa10f8632d86910cae18843e887c10f021d7a189c7ad2925050e362888b284902ee05d8b9d14d502ee2158a6107c2299c3e380bb14c6038424888c1024653c4532842d14aa0c4ca5081c906da4fdc80c80f30286290a189ca670922296c80c8a4306fa1644189442b885610b618e906d109e296a215ca5507c2299c2b187c701c21244b1186fd08565bb452b871f168e24a447181bb279e290a215c3e114ce038424888c114b622f451d934f06da0dbc1be88db14a2296452188a30fa61d9483493450d42294c532907514bd0f863ef94e30da102ee0708491085a2304b1180230a6e2e7453580bb0fbe12ec51186d114ba258c52f8a5307c2157c851946f14c2229c1e788bf0a7e01bc93740bb973a29ac29b80e10922299c9e187d301761b449f98a5b0d42294c51d8a5f11b6228ca61842908562994a7f8a430b3a448452a4b9d80464aa2427c32d14a902ee558906d063a1a8c52986a114be02eca5096252dda0e1c52a8a5114ae296411e956f109e504a5c9c60b1c0e55525c4c6232d650ef68f38f23217239944198887235a0ef4a6885dd0bb6479c79190b91cca20cc44391ad077a13cc3088b89157649945c9873724ee11d45ce4b89a1723c8cac5871923ce176c30a8611235a57c47328abb24ca2e4c6a2927708ea46e24e5c08b025e04c44e58b88905b136c95093290f664e1225ec55f0e3a0f8425e45578f820c144ca45038ca2576c14bc50319b220b42ab41e5852e079247ac03311e93fde0ec8df704ba096c3f989809fd719bc0ec86a1199e3faca8393670036422c2474feb818a20da278c969199e13c27f1c5f32ac23c427f0c68f004d3f6e8bb8f17044a42a27ebc9e526aa10f27d8ce5b01553bfe7ca8ebf044a3f22506c9c714192be677d8af91dfd3b267649003081e3faa78fd1b51e56106c8fa4ef58cee096a6dbc7c1061236da68dcd1b2a4e3fea68dd0571fb6058c93047e58f4a49c21e1c3c30fc9233e46790ee97ef346c5fb4af9881a43fa57bcaf908163c7a1b8c59d15ed0d961b283751dea0dc26e9d2f91fad2e661d283a11ba6559c5cc46d382e61b4a3dec7bd2b153dee09d87570f364d2276fd44b03a51e463ba87d50f212bfe4978edf04d1151e2a38cae8437086c7bd837d15fd3b161f5958a8b033bcc7d885809d83532460d4c979d8a3b025b2cb651599312e625832b0642325a34dc69b170d3b6e5938b2d16662cbc5928b3103823b6a5b7cb9b16f227845b74fd9a37e08e27ebd19f232611248cb47798ef24d5a7eacb4d275a2d627e9c6152d9d0236046843a9fa30cac1908bd88d371a6c5cd479b8bb21e6a7c4c0ad1cf254427bfc0c513c93dee97b8b04952b1ec454a4f658472032a601cc0315b20df45f74f2fa05642b48c989b522d53576770957f2ca1300e1bd8381160916067988ef31aba160416a83ff1ef50ed67bf8c0326560ed20c6cacf156a2b645718ae7031a2b4a77acbe506ee2b5a1bac37506e13b9e3a1931c9ae326046b88183035243da6b8c17513be0afa2fbcee7217e17dc85e4af99e4e10348de45819ae23bd210ac2150b012bde57c8c1c8b7f16fc57b41f18cca07c23bdd549271209743bd85829ae33cbc16a8f6484bf492c6b8825e917318e445c4f7f966e4cac5944efb9df6108c2058ef49ed724649bb81009e1b21a444a4c8b9e1a43347b590e695ef2bdc2cb8c8a9eb3446c5b04f51988e095a5f0cbe11665115622a91b29d833d647a884531d813ca68d58f2923a11be637c90af0bfa46c27b8d15b21792bd657a82689ec70b348134f3b8c223cea79cc8691e713d6e717839d28b21cd47614f55a05654c48564a099eb628227a5d1eb22e60b5485c44158156010c20a4f399e7242bc8168fd722d93ce66c78f39218126964d285848c4f19a43134f47a81e405c1504f3b873a1c6253bc0b7017629da79ccd8f23f6402a79bc5c909853ca628890329e074864b044cf78b4a16a42d58cf6803306b400c42818d1e0e443c682808d53487c89786a894831e1c3c086890c22495c52086ed1e053b961e0821085cb42d48cc82e520653b665ce90b8818f0a5c0634ed38d12381a751cf3b1d463dc41118ef89d47089c110910e94233a8c508816305a63f42751d0eb05a64802728c5fd113537a6400800d00e131e61d28c7884c71a1462a41f184c607c216dc2e926850b1e16382da891320dc2444dad8faa1e4a5d6c023299d1ea63d48bac9b330e847b14c47a4da311a6afc1a7210117a62f491fc853719cc14d4d0983b23d1a576d5fb15d933363dc8d08994719cca434c798fa64c1a62ac1d71b59313e0ed8e5092af010c4ab4c1f810a3b4a2b8c40b0ae107c616681f087fb18441fe4c0f815a3a8a606d2ab25c12eb63da946c957f1f4455f4b65975a16445d844a5981e4e3c53e84a518192bf68b0818486eb0e041b2837515f904fe09f90b49607) (q (ReplayFast.packedGroup 6 0x2b4344810b0426520c2638ab3262e1cdc8fc86db04c21c02075c0eb02160e5498b8fe12aaa188c31294831566131c3448691015a4bd418c8fe1038a04968c28f5f171503ae1ca93171fc2520c0858ab3098e028413e82dd2972240caaa83eb0c42189409280eb073245bc896918505ea3112481c395262e3f843448691015a241a380d0b523b244c438043e18216520c4818a450d220f82522ca570142028c0858395134e29140bb865b015a1c4c6fb8f7a948b0e5452b80a3134e02840568a450eae356a52bc39514ae182c1454a579206042ca41816b07c33f847da84c7156637d41f04a5398962d8a481d3ff0c1e240a523ce6b148d2916085865a94474e9480c495b81460f72085d4830216256a4b1d61f264d042e08589629367014410b88f492c71a8434787d328360e5405687970f2a4a3c3068e79183e188c71e848e82171a3c3e9941b072a02b44d9860d06261e5455b91371cf2188c511828b0146307c247896302163d4a511d48312b712fc63d895a93671a3c4d3c3950f2d258e306879b0cb1256e1ca868f0f2e18344ad83db05ed256e1ca80ad0fa61a3c3ca94832a0212fca0d94af152a556c3cb860d1cf2188c89b8ab727820c4c3b2895a80c7069c0a5806292b73d7c24a8f731fde39da49bd3c1025124a63858f6c921344dcb1145b98c0616e247ec023002a0074412935c917b22f441282c2917b2a340c348b98c1e171a454cf11115122ae8a28f389153022c0c048a790d231cc5e68a8f184e31fc641814918a5228e83293a30ede1e3a42ec7b90f7e282c8d48312909f5a2c14d87c090971dcc3eb83930f250dd61d183751bbd1f163e280ab0c16184cb2886110dfe3f147e48ebf1f7a3f3477f80a48fd315442a687ab0f6616244c747cb89e64e6455e47c58d16396a39cc1c3254a1b4ca8e471f847a1ce233fc7612af106ae0d58b5e8caf17742ec8cc91c3d181601f86050cfd18ee0c38d1b031916ee3e9860d0f021a143608df92bb91586011921489530a5c7c89448893f5374aba43378a66060c1c69358866302bc41f9500864312ec41f42ff83d6074c0eb951685f71b24b0342f790824a920c6c321031a0bec573418d852a2b940c68ad705ee291417f863b156a12a43188ad911562b3c87d85bb15a50bfe14a8ae5066e063456b87cd148a0bdc17f89bd15b50bfe19880cb148a0bdc0c68ad7052a2b943e6833701a606540de95d710f6202c24f887710be43ec56984a90c62386c3d282ff03d65372254c3312a450cde52284910972585c5714331948a063456b829515ca06f417b831d2bae21dc41e82fb15ce0d1419e8331156a2b4c318940904522b6c0f581ed29ba2b3a198c331067a2b4c0c68295148a2b5c0de8ae5063a575c43d880b10ee217c17b8657134e127c05881952d2e597a17dc331066e2b6214ac2fb052a2ad42e484a925be2b9a17dc49119260bea14ac63b031a2b5c17b8a450b922b8c4d380b7159e12a457383a7052a158457087d30ee61f0438987251f3e4c22254c4a915b118ee0c68ad706562b422b0c18d15ae1724adc8ae2831b063496343378cae0cda0c6c5c9031a2b8a17bc3310ac22b7c56c86570ab60bda2b0cad9064229140358ab50ac22b9c1a296648ac31724254cae305f60cde2b382f6866b22e4512432195ba0c84198c5c915c50c862da82fb05ee158456c42f785ee2b9419083312dda2b5a198c321066a2ad451d83cb11b60cc446684a915cd0c865698335156a2b4419083cb15ae354c0c68ae6866b0bdc572946715ae0f2c18e8337066a2b9a2e0c3a70fa61f043b28e7903fa5a2217bc2f715ce1ac42da85c115ae0cd458145c1adfe0bdc5738a45037e4c6c473887d156a55440c68ad685ef29140df931b11b6233435885b509522b4c17b8ad7160616ee18f8ad085ef29140df931b11b6219c46684a915a6237c42f829503920edc1b6838715a22b54a738ae11b321c9c56f956f06420bda254c72927a60cf414a900d2a8e1dd43b98add15aa2b84544858d126e5a8c56f41038dc20364081449fa5f62b3a1a0c4bb26f10bde1a08ab4852b12a45738ad9052a159c17b4295852a0bdea718ae2852b0a5457286a3159e1a8456d8a45093e12a45738ad90d2a1ee43e395370fd2237c46d806b12464d344518ab5125a51bca3381eb081e2b5c47e82f6852b127c2548ae715b21a543dc95d9121e21c452282951fe616ec78a449f893e2b62254cad90b82127e24f8adb0d4212a4572449f893e29122e0c5c12d3e2b8a2e0c95b0b822b9434f869d0f6a1eb490f965d0d161b0486745c1948a06fc56c87ad0d2a1ee42e0954715ba158471186310ec5170652281bf15b21a5418e8343068a2b5c4d98ab48b77217456f43239f5e21ec4058871247a034214acadb0d5a2b3c05b86a115ca1a5414a85bb15c50a563568acf0d422b9434a87b928ae2b6456f95d9052a24240f5892319de0c7498f8ad306462b422ddc1bf2a662b6219ac32d15a10bee32b8ae2831b170457287e1148a5bfc32b85bb0b32163c56e8ae10ee60cd40c686a32932410417d83872712416c2c1855d09b62b7a19ac5bb0b1e2b842cc8add0b822b9452281bf0f8e195c9d7833515be553c2ae82fb0b85063639b86570b6a06322e0ca45037e5bfc55a86570c7616ec56885990b1e0cbc56e8ae11c861dcc56f84db275e) (ReplayFast.packedGroup 6 0x1984234410b8dc6133c3a4947116a901965a98065040e042c26496a316aa132c07d410b80ca081c5a983cf14aa12ac09f81bf07f216f446f88bb117e070c28f80f302161024208d3f716a9102629b819109da4f4c5a4410b96a60f3c52a84ab027e06fc1fc85bd11be22ec28f80f300ca081c45f81c32d462d540c896f1169101965a98a55095604fc1fc85b50e6e019420494bd2b161cdc32d84ab027e06fc2de88dd113e109c0858b4b16420ec49b48b4c80cb2d4c52a84ab027e06fc1fc85bd11ba227c46d88cd0b6a18fc03286fb0e7e1f4c2088427169615e45ab884b279a0db4ab54427895627443ba838d16424c9c04e867d08d910465a983cf027e295425583f900de4a32032cb53079e2954255813f037e0fe42de88df11761474264806501f7418c5ab406594aa12ac09f81bf07f216f446f88bb16a60f3c28e84c90f8e148406d863f1246224c0af897b12ee132c2668b5500ca4c142138b2107be154c6f68b4d12de2d22032c0f30c6e18d425581bf0b7a236c46688df12460194034813901f60c744078b4710520e6c3d0842f028e15ea204cb59027e295425592c307f3163c2cc8b5716a624049b48395071a2d3459089e116950c5ea0187df0cb654fc8f3413fa9062d647d5855b10ae2d52092c7ab060a2822060c3a70d0a1a2c01186c30b82330c06294dd1efe53cc0fe815b128e1bbc3fa40758d1e104403a822d0d9204fc53f8c93027e182c36484110c8e008c03a822d0d82488c78786c707f234244b389690b623faca8080c12a0e004c2a5931702490306208813f0c160fe43648647004601d411686c124463c3c3638feb2a0234244b4946512ce1bd42d88651049e1fec06084a9256a28742a58592827f104418b8e6b0b621374323865107f21b2436386c10c16008c20484ef015624f4abf94430e6a25a437a896720c61394b7b9501027d0c5e2d8841109ba191c32883f90d921b1c360860b0046102449e873512d2259c2a594450a060c5c23f46098b9227ba2d8c6c10046104432383f90b61152eb63852a824b140caaf40758d1e1b2464984dd0822191c32883f90d921b1c360860b0046152c204893d00ea1cd441789690dea259cb7b9501024a04fe7af884d027d0496305923080eb182c208854b09ba194436480752dee5404a339231024901d61fc80230c1610443238409127a330c3378075045d152e305841107f21b0436380230c8e19b42f9896912ce152c3648409199e13949e390630156140c93f44e589ca3cd46d2454b87b614bca2244dd80461b04208864718f112f6661854a89371e4c204c66b081110463478410892b324c14b447f9ec2179c53a44118d92182c24d83f908fe324c49287752d121b04911802315da188c89b87b30ee610447af84bd267e5bdca8080af092912f658e8a751a7e3d8224dc3f90d8e19a4b438751019510463648c93082111fe363860b004624f44a985d50cb110463648e6b08223d84305847f261a5114008849b2c0a297434191d089371a1c363860b004618949e09673067a289a23fc47f0d9239ac2088f61079a0fe4363860b0c62032c18e84dd0c124f249e089532c0a346452e8a6314ce29acb7b849b0f8e12f452f46098c12032a26ec0cb08fe1a62208c3f90d921b043058023261a11fc008801309ba032c34c873b278240142548411015d1a6630580230c125a1c34c460987f21cea26ec60b08fe008c34386990d0e0984305930d002211fc1ed83f90d921b04011944902721234a8084dd015e401439b8645282a490c51944dd8c4a3884b3993d32cd90fe636483f90d8e068c3f586c108fe37d40d88411891a54021fcc6c90d8e068c3f58dff035e06c432883f92b2a37d4931849f188e4c4cac98dde87f3191c10986c903a61b040118261214a1044694805107f218246f184dd1b51182630595be87f337fc20c8d2507f2378a208c0230c8e429413082130d921b1c0d187eb03621b04a80848d07f237fc6f184111bc6074c68887211b25137630488f4893f27bc26e8c2088ff1b24347847f093e37fc688841f1be9127e311860b0cb21cec065447f8c46182c32c868f01961d4424f86230d921b1c30580230be619b433486b708fe13bc1fb449f8c46182c32c86c100461a3c065875113fa1b1c2f5849f04b21cec51c8b2916da2cf411e8dc48e771b042b0447f988e28e459443f98c46182c9869445002221141fc84dd035a06bc23f873a893f0e9c24f80c512d24b5218bc6c92bd901d61fa86c70d82182c3118c851d6a1f0c78e822d00ea15146278316948b0034b1b4a238c8e08e24d3c4191b1d24de49b865a92b7181c01982e10442079a3f3c4190fcd208e2fe82251cca103c411475d8e521d72483c17d026204bc5bd435b86b64102481cc2b0e32062437593b08e0350cc51243e1948e0e544d3861507c205ac511895a8db73cfc7b743e18d66269a1ccc6ed15dd03ae99190c480c70e5407580630f2d0bd605687d10c92193c61142dd81863ea213dc1072195018e30680eb07c20e5405680630fa2192473c879480c7042c0318f3d1d89018e08580a1014618343298395038609ec9d28063030509ee0878ec481d70f840858395015a520c348868901d61e1c3c084c7156609ec38591f881d703ac051810d251d03aea41810b072a2acc26393171fc20b74075839507c2)))) (q (q (ReplayFast.packedGroup 6 0x1a3c3429369070e36840458237287e0d6c36186a10b8a106c57d8efd08ba257220dc65d142a10947e1435b8d1e52841c387850d0a022ca1f946726d21f84b7681c9046e36843c6906d0742155c1ad841b101a109eae58425831a026c528441b95e629545a58ab9142e2ce2045d4670fc25284b7681c907421a8c8209689011625521add4670fc25284b7681c907423c24a45878526d208dc1ad895488231f142eb4409ac0e08e21fcc07528610fde03a86d687c7153c2a6862b07ed0f46019803d1db90f161e287c70f9232fa1e2cced0f9e33021cdc4b52606252a1c4c28b1f260a121bac3630a0d0dc61ce88250fde02aa1b4c2271dcd0d7e1648a54866f250c06542c78d922b2a14ac2c922f507f623a8888828b07f4345807504661a3c16386c304021a140f581d318aa08e49868015002600441ed81450fa6282414a80c10663172425f429583d6074c3e9868f2a0e36dc9348e3304d21dcc0c389d7052a2f245e88a6d0b2e026c76442c7846608e498680110fa61b5c82483392ab107f6198814503fa1b0c4be41fd83d6074c16381450d161a143e984f300ea1b5c62a81fd06e2251a0fec68f0d0a07ac0e980750fa61b5c62a8213078218b431781fd0f0a1dcc3ba943f06be2c74af3952f179217246008bff0b1e32aa163c1450d161a14347807500460da419b86c328ce0dd43d98e790f0a1e043ba85c1287e08c458e82010c5e0b1c5f18cdd17910dd619b86c30d161a143e98075004608c40f583c103a6251c18a837192d2152a1b4c023225e1c4c5104337828a25f2198c0750465051619881452ad10cc634780ab0d161a143e9807500460da4361869f0d420c54198817d02ea05eca41815f1cd65404af9833711c90da634780ab104a1a2c34287d3004639ac1b496df287614b448084f086d31a3c08780aa86670dc40c6433180460c5424d4317830e0632159c7b520364022151d40f0546288c108429f9c6649ea139d19f22ea0d2c8ac424b8a9e33f43d593e6835f4dec1b441abab46511a0c8d10b28b905fe07780431525051eb51890281df1ec40d180ef2652051a077c0ef0f6e1ec4ad34147828a1efca2a84c72d4e34aa0a2c1d303d60514119814501de2e620a2c0751c1a4ffc6f184611c0503be0e980ef028e05fc6c98e091bba34440a28dff0e6e108c32188fb0bd905fe0a380ef074a0e8418e9581133d051e0a387572ad9051e077956d028b0e943fc81d303d61eec1d08d0081df074c0f5822f1dbe051410983a50ff206bc3d881a30f760e843ab92fd028e37fc2a79329052e40641ba93e901dd051eacb81a9074205f46ab414584260984359814501de4cb413086b31bc6084c0a28dff01de10641ff81af0f76149c2a78d21203232520a2c7bb1b0e37fc76f875725fa3b149c0850281df13cc29480ee827f42ec7e3827323dd04663b482b30289045630885bb053d02f601180bc8217042c28b851123c9042e81a8509206d03360e1937f030501ce0e18073026a04540e18073029e0e8c0118123021604e486d87510eb21b7408c807513fa1b1475c96d7004627f435186c512761a84066833108562e8208cc11500e6046486d813903865bc408e88ad058221a436e954313fe015426380ae8233045403987570271021e043884e822b070c03996f10a8e3392085c11f0386008c05e817e80ab01545a74073820e0434085833d025e26043f994b900e64d9c2f58b6919c901ce08a810b025e0e8c08680230386041c0a794b9174a0d1419e89810fe642441258ce504c204bc039833d068a043c0e180230e6e32bc3fc85dd0fb63c244798ed8822b0e8c085812f1302043408387f3297204541c482610eae008c0e1814f174a01cc7a9810f2d3e4e2c9ea8e9909d6046467492e309862144af68c651e050466b4f87590eae0d1419e83a321220d9c4a18caf298a177436292d906622af434d4115810e0a6c77a894282174bcc0838023074633943fc82c1226617942ee86f1128103160629514819b0e8c0119501156620fc674893c812b1bd40d54065a1ea51ea02ac05529062d6202ac13f038629542558065021e06fc1fc85bd11be22fc02a8095040e03345aa871d0a82045409a40cd838624840324095ade22d240c8841080ab019408784c900aa081c034c7130a5d015609f8a5509560fe40328317012a036c0af84f301fe203c45781bf0b7a237c491810f03861f1c02a84d50dbe042a02ac13f14aa12ac1fc8065062e25ec4bb806900a9025626480fa80d304640ca87c701b6057c27980ff26ee246440784ab037e16f4470880911be248c03483d107360254066841b0c0a555a034c53d022a16f446f8923112613cc21286371b3a0f1443f40558e3a1f1c032831701b613240af84f301fe204c442881110ca203c52a84ab027e06fc1fc85bd11c2202446e889f11be248c45f88e7021e16944bd89770a860f8c8318b57028e102429983e116420274982846b01a201a402a414787a23b3c1cd874b0166051c19987f6862f04fc52a84ab062e2d641fc810f20f90c5e09f9543062d1026032810f027e295425583f920fa1bec2648065021e13cc52a84ab027e06fc1fc85bd11ba227c46f892311b616940e1815f12f625dc07f80db101e204445788650e26418c1038b570f8e042c26a95571daa1c7431a8637066620a43b5842f11d6) (ReplayFast.packedGroup 6 0x1554a92813f246e14344c14555965a41ec5998555165d0dbe07796d5068a06bc3e882090f6a1c4438580231e7e50f4784910116ba0d0c1a2831d2d3e2e5c1b784a5898a0a3a1b7cb2714a22cd41918b2a84e74b445938b2516422c8c1b794de841303bcb6a8343068a1c2c38981af0eaa1e043b987752a565644b4f84a526d64b441048f09165a2ccc5988b250b1a09ca104d69f035e1cdc1048c9b003a0be49cc864321ae3b6a252c0ef2daa1d54b4f952b0ee21dd43b9878106860d1438587110e261f440d787370c6e326c17c94f30de618fc96884a51db6190e792859917d63c4a31fc0ef035e357c40e825d0e720c5c0098e668c6f59d45d642bb802656620d7c33d0e525b5419e87290fa218dc0d7875f27a60cf431f41af81de596c31287d127a60cf401182bb0eea257c8039323157e56dc0d7463f9cb204e231bc0ef0c6e1ca43e8878d1d8631b431f86c12c0d18de19e87292daa354c9e986430dda19541cb82c31c9618da32ac0ef0e52190c3a9965b0c4a4f4c37680230c1a17cc338807301561c4caa089348c870cf44c2463f867a1d7231bc1c311f90c8e0de869701720c8c512463580461df219bc0ef066d18ae3d98fa2896754cc31c84b30fc916e600980210b71181611781fb04721934351802302723e64a078e91048a3e44281872b094d170607781c31b0116f60e58f048b733e3480e45b1a7fa01d498744a781de1a3c3e98ebd0da10ae632882b88917148c32880751926129c2d880750915129e03a9525192601d47b08a7514fa129c35a45b193de32449c0448b97e6324c03a8c910a46191c328860f261a004c3bd81f723ee16c42f5825b0916513ca808d5113dd16c607780751922008c32386510c1e266a18bc92f1ba20c5a20dc60f08361acc11686470ca2084c01186b11cf21f4c3ca838b0a5a557496982850b6213cc18a865f0cf216e48598f952176423477590b71d1e42a22d8c0ef0ca2183c1ee942500261a8c7b7441b81de191c01186ed1cf21f4c749841b0aad16be34686870fb201d401190ce8b3703bc33987831116472c7b24599979a2f4c2cd858d031a418c5e845938f1e1dcc45145898d420fe2102c4250e261dcc3b782048af711d4584438381de075c82683830f8103c607885892c6915e60778db2870744bc120c08b068d000e1a582cd0c0619941c1886d10de18cc4188241000607a22a9c0ef0ea61d343248669243d153e6568eae8a971a84a8a95ea8a8f100c92a437f98062f2462e837f15e103ae34780ea8a870e2c3c8426784ce29e40c645418eae56b229ed1d5230a476468a90328a53180c2fe91f289cb098406542d58d46441a11bc237098d025e01982170846025a0e9c2eb09c9068e30187ae81df55a40d180ef1c21068e359853c81df364c0778c47034638246a48d8b1bb60b543708dff0e7a16bc2858e028347344429e8dff1b16376c0778d4903a61ec40d187bb0a8213cc2928529270237ec9948e110dbe181c16a85af13ee26ca2a0c8510a7b55a40778d491bc6118c701452d8a464a72290c42324b502ee05d8a68843f087c4df451f8dc24d7a1bac1611f850d8e1ba83630a32140495f41b98372370228eca5d09322e121e8c0750caa009c717403187a240540188ef885bf45f48ff90ad13e60b7c72c902a874b0e94399893089e31244103961713fd117e7e4845f09ba475403691bc83e3180c0f844eb81123d4c21d44e5807a2f3cac18de9106513768e4844f23d91356091896d251106a6419803d05d62052076c1a901d906c60778956810f06c404344cf81de241a0ecc1d90db5133601a87e689971eec506441581de1052234c5e508d112ae03a872c8343067c0d044a98faa1c52190c7df064104963dc812484f7047413d449b870e5852249c2992969031e02c80c688ff1edc3d444719f0627ea1d3c2612a750e8e1d389b882a70e8c0a9446d8c2a53f2076c19d01d911ae58e8bf288d31774a6a44599c4a1e5a167c36d059d06860d681a0885f18344f6442b8c22561a212c7132cb90d6e347835a88371a3c1c58ab687f31b5c03a86d487431a3c1c5847086b7018c194c7d3005108de35084be839b02b40e18afc8393588c01187d30f1e1c3c7b640fd95ee57f2045c08b01fa2ac4a7186a1097e038207ecd5301fa081ca3396ed2c4a07245908a6d17862f2419485c917a5072683694a12c4a0e1c9b4808b28ce354c3f081c92d0e08dc1c3936907421b140e6825904ba48cc4d542378daa4c3ca8481cd81562fca07ec3f90d8a52841c396ed06b6539483683a12c4a241c09793690116519c6a981c92d0e03f4b448257039a2fcc96782371e96124c7d28419177a2ca45ed8be703db07b4155912681fb272c07e41cd9aa6519c1fc86c529420e1cb76835b29ca41b41d09625120e04bc04587e10392095c5f981cd0f66188432c860d26110736b128d5307421f042a78783039a27bc7a543f9a9420e1cb76835b29ca41b41d09625120e04bc9b4808b1aa61f840e486d5261e324441f8c9324362fcc1fc854f122e18248e843f9a59e08dc406884d08b23e921add4671aa60d6c30683a10fc252843c189530cb10d6ea5087e1070e5bb41d081c901160d6c362899510d10d6e36a930f107e29244344237808e14949fd408b846e1b24045423787f21b04045d4a128ce1f84b7681c90f0a)) (q (ReplayFast.packedGroup 6 0x37bc9e6933e8193276c13e80ab1c260ae46f094bf1cd637943648e0b1b8e024406485a703321e7c2d2807d113223bc1658ce7155e307466583cf06f6041439f87028597276c70982b90d964f3215cc0ab02fa35d470286c91c1639ac6f28d950a320bac4e08d1284fb384c15c89db04fa020c95986c91d3237946898d951c16010c6ba851b05950ae615c89da85970bac4e042b984fa3ec2157c5ab0b52014c20183e6855b27d44e64293863a032a115d449091908a606992a483df070c08388fc83bf176c2f5866f0f223db20e2c1c300464ecca034117807a225c0f44105837a58e2076c6552d0d034e0879628817b070c01180bd0142028c1c78171280d033e9f893ee80d707145428293063a0d0c61981bd00d60eac1b682ac80d730dc54281c505260d1459f806b184e0cf4616834318660c744db887b10162a7461d82b901a631043ec81050b1630fc25a89e30ab630f407680cf15d5034e43c88f110ee217c41e806b096e18f43e686b901a61af411582290c06065405987a50cc2077c17e8117055e07ba15ccc37150a0714149834318660d1459f887b10162a7461d887911e21a543508c41096e18f47f842ad838a0a4c613834318660ab40398aeb06fa30dc5428345167e01ac78d42ad950a07141498343186606f4613833d185a0c746178d9b05560eac43b885f29b630f4b51935922d50a4e0e28d53055a2cfc0e287d105265b549c18729067d0a4e15c81c50fa22a1461981bd055a30dc59f811b00c62bac613829306560df461683ab10ee21ec42f880b153a30ec165875f220218fc3ba878305bd0b2e0e287d10f661c9c39287230e9a30f4607956f11250ae606582ad838a5a7c1978c41038a1f441568bbf06ce30b461b811b187e0d6c61982b905961924327855b1cf230f461382890ab20c7c2a987bf003d0d6e61f8a85065e31040e282ad177e0edc1c9836d15d616749a542cb950a5964473887d186e07141d8906b05950cbe1568bbf06ce30b461b81c50ca2519c61985c9187e0ae654284b5038a528c61e855b184e0c7c9a742ad838a046c15682b918810ab619781c51aa62a146198367185a0d6c156831f184d0d6e61b8c330ab630f4613838706b62baa1c3c1c325590d9e0e289dd187e354c619838706ce31021c3c3c703890d9e0e28c37150a0e1c57580731b365bac1b3855b18790e1e613835b86fa26ba19fd43d1e110cb634586850ed50b2e5758073185d071661b8c43059630fc0e2808b18662a142b387e2838b310c61b8c3f0ace2a140df81c485970cfc62182cb065a022c260433f98860b2c0e58c37291a30ec62085771fe60c744998c3c865b30dc2e58c9318660cb42bb42cb988630dc1658567065f172461f42cb986e310c54284e7187e06fc1ad81c59882222c0e28b3f09660cbc61341c5988630dc61f833f2a9e0db431c8a850f8e54dc46d8867037e12d4711874509661e8c1c381c5184e30bc57582cb06a1222e5428c330fc70cb44f1435b89ce30fc61b8c43011630cc3f1835b11162efa3f1ca85186612d4b708c2686b70d6c44f8aea89cf139c2c58c4089cf30dc2738c330fc61ac432d94f71885139e5428c37096e310c19a832d865a309a0acc02b09ce056244fc37d184d224e1c58c2e91170dec61348898e3a1cea43fc77506dd1ef63de886f8fa61f92436c78d015a0452283d08d216e3e5485990a91d1e3baa0f9c79703e61e3a1b1c50706c63df481e4865a09a28221a8c14106a115de6198c41187615dc542450786c6141c81e84ff20f1215e74e80331ad1213e41f968a9097040c7ed44d5951e320c62f962d18e903be07784d4854703bc151406581de019208ac0ef022920fe07789aa8fd303bc3f445bb81de16ea25ec0ef097915860778560905f03bc7f5482981de2e4a40ec0ef1fc5155e0778556812b03bc04a414381de050a369c0ef0da520560778fd881cf03bc073435981de0d62313c0ef0c4d204e0779472902303bc7ac480f81de3d6a3fbc0ef20a11fbe0778ed283bb03bc0ee47eb81de398230cc0ef0c310b1607782c48fcf03bc5b047e581de50923f0c0ef11a1068607781a088db03bc236425181de09422acc0ef0ab11f6e07790f68f8303bc75c442f81de10ba3dfc0ef2b6d1eee077953c8f6f03bcabe467181de19c23d8c0ef2a511ebe07791a88f5303bc90a47a181de3b0a3c8c0ef19451df60778cce8ed703bca3d475d81de5222033c0ef00cd1d5607791508e9703bc845474981de422239dc0ef1fbd1ce607787548e5b03bc848426381de098a395c0ef1c511c860778e068e3b03bc4e3438f81de0e3a37ac0ef13391bce077899a8de303bc4cc46ef81de265a371c0ef132919a607786688db703bc4c7425781de095a36cc0ef12e91b1e07789728d8303bc4b646b781de259a35ac0ef12c11a6e07793208d3303bc4a9469781de1bd2332c0ef1261195607789428c8703bc4a0463f81de222a31bc0ef1279155607786d886df03bc3e041b381de06ca076c0ef2d461c9c0768e2886cf12e4ae4429981de1f4c3b9895284b303bc011930912620c5211dc0ef05322672104c2ab1f9d055e62d8c6a82273ba407787d1035e008c38987110e165b5418e8345068608243da91011e7e50f4784836f0476472c12c957328ee156403980130042055c0898b0b06ce0db43c6969f172e) (q (ReplayFast.packedGroup 6 0xf6601c86150b56169c2d485a5161a2c4c5878b1107e60fbc0368cfa878f0e1c6a585a513e24a944e181632dba2c4a1dbc6b31c990e1e1738de4867f131c260948308ee1df458742e78d6600e2163d59f05ce34e215cc6e501ba13620fec5fb082e01be71a83d280a7100415c8ece807719ac31f40398076352c0298045007213cc1ec40399c02014c0fe806f13b600e4709833f058e0e1c6c48d911afa113c0368d7e870f384c1c388cb106a014c4ed80392d760edc0368da71b7a113c6da43b79c260e1c46588352d760cfc6d142c79c2607f419f8d2300a6276c01c806d1a6a349c2278d3c83fb276c02993ff00723acc7528eab089e3a040368e73068634e2037c05327fe011401c8e1300de07f41638eb31d4a36e427c96b5116e20d44ad930b1c6239140be80a7025e04c436042c780a64ffc03781fd1c261b7c2d385a9076e0b1c736882709fe3a82163c4c909f2108c16343b780a6276c01c8e1300da58a427996b5116223141c38e7d1d42113c75343878b5216941c341fd9c261b7c01c8d391a6234f427c873d2d6a22bc489909a80df014c0378197076e07f2173c5ab0b525a820fec9db00a64ffc01c85a91a5a3a7c74d95851cd201b473d844f1d2d01be02993ff1c2616a42d288c300de3a546968e9b0e7a108c2b7406f876e014e70980530cce014cb5c8e1280a700e4029840500de10b41e3846103fa112474241fd808600e470985a70b4a4a0c975826102be05f472482e70b4207f46eb43c780a610c4202806f085a010c01c8e131d5a112c73f928325d609840be8e4105ce323420c84b280df014c2188e13078e01bc259c03909663a82216c0391b6a11846de43c7807236242308d9080a700ec01c8e130b4e16946a78e5f1cae113c72780531056234c2d0815f25d602ac6bd8261078d014e01d8d4f1c2600e472f8e57089e393c2d385a5085a16840af92eb015635ec02982611236367c41a88ec885b384c01c8e5f1cae113c727803b1a9e10c446b88d5106a246402992eb02fa10b2029ce13032e276c01c8e5f1cae113c72784310b56169c2d28d7b00a6393423a853519e612a467840538b5616a402983ed0ba2429c1758d9e8863347c2188d348967118475344318072118469e442d9c6e367a202c03b007235ac2308d6480f302140418078878f23b46cf4393806a00fc683435b971215ec24195a280df146c2d485a520a6106471a403b807600e44b58467138500ee01d846500de379401d83b706b6119c6c4435b9c2600ec1c98de506b60f1c6da88b51056065c750806d1cde16ac2d48d3500a610341f343c788ce00ea1dbc5252c510e1e39e84230ad101be1c9803b00de0d6e2338e7e80df37941ad803b1c2601b41db806f08ce39bc709852f1d4256941e3406f8b52502c0378e9b070e34b21f9d51f0f5620b21e3c33f1d550ede44788b32d6a119c74b43b18b56169467b84db19e50e4e229803a86b7384c279835b2d721014b148e56870f5614734435b9c26142c28a84f32d8258a472a403b80723a9c01c803b1a790cfe2d485a508161cf451b959e807700e419f803b1cea0d0e2d585a90b4a1034b57433f8072384c2858eac807700e401d8e5f00da3a1401c84511d5903fe29296ce807700e4709803b1d4e143c07f844d1d663a141a18e75067e34f474f841927d90d0e709850f0b5216941ff8e3517f10cfe2d585a70c4611d469e83f30832334c26d8cd0858f16ac2d4833f111e0d0c1638e72868716a42d2873d2b3e15a4b558e68867f16a42d288b3118e5ad42b4873d1d350b7e2d485a50ad503fe28780fe858f0f9c0298d3880f3373403e8e4e807301e401c427d9caa07d62068d1e81931b0ca2c403980720b7c0648d591c9e06662318e7e81ff16a42d2827c80f3032401c8d4b089a379201cc2df0332032470980ff007201e419f8e130192066407f82df007203ccb0881f51b721b2417d940d0cd6195409c41f585d607d45e78213058e382a0fac1f50d92382a0fac83111de20ac0fa944509e6184c23985d70e061cdca068e8100fa375203cc9791ace1b2417d940b058e350ca0684f304260bac39b842c807300e42db8d408073184c2d585a707b627c46c68d7f1ade1b2417d82c700f2181c2eb865f042635cc21882650072227207fc5b71aea384c06482df06865114b3b80170026004430981992c220d6c1b380ff1b4e11446da43679a4e114469a40ff85d613ccb5d883326ee0d9c73f816301fd0d9e2d3882b106223bc0fa85ab00f210c422885d311d23a821adc5ab1ab2350c68296bb1056065c0fa890d00fa35546a3866f0bae09743ba874a868725e419fc95908a2270a16fc9db0cda066417d8e130f8a1a4c7058e010d961cf401190cf05be108c689432f8b56169c2d28c0b0976307217ec4631d420ffc73742df8b56169466b84bb19d90b2e20b8ea085734b74acf427d882e28a45fc41998192066470941fd906a235a0ccc2610b4e16946a58d951c0a118c6f28613288a0f6c2798d7511da058c41988d50b410326709827d019209fc4ed8dc71b2a37846898033121620ac0cb81f500fa37bc0fe8deb1cd60abc6f240c981923ec44ed40c984fa384c4ed86c91b8e382c0cc80ab290603220ccce6b04fe36546f28de10082242c415819703ea01f46f781fd1bd61004acf40c993b61b2c70982b90192) (ReplayFast.packedGroup 6 0x3a5a002c5a9000a00ec06a800d1d2a34b474d8571044a36ba006c0dd01aa0e4c01d800d07be579c16381971102049c2fd83d305960e646c2412780763a946c68d3907b23aaa06ec0e5007241943758527273a0f7c02994c900461eac3d9872f1d064b5c0b883fd0f2900ee01c80dd024e1bac01d896b015b1e340b180ad200d058e43687810c7d00ee01c81270dd6014c0b18075033209fc0569007007618843c3878106dd00ee803860d2aaa00ec2f941998c1a032471787810c7e55520b1c0dd1c1d049e0028dfc81bb001406a844b08c2180474b8d35006a0374157819711020f4c448880302c600e475090591b12370c97e84cd024d058e0028e97055e065c44080531d42416473f8d89010a010c0729455128a02a206ec00d062a09f206acde5001b00e430a800500a64b64279852301aa3a52002c0530072557400680051ca900360028039001a13cc27a84fb01ba1acc72b400d800a16a42d2800d1162231409e81f50ad504f6029955d0071003600280390b56169c2d496a509a6134400685d107da223c46382df081a102c09e86b31a3d04f60298d7b27fe363206ec05300723aa46bd40058b56169c2d4813d09ee0ffc0b184d309a2001406e41638b5616a445888b3262a22141f283e70b9a3ada09ec13d09fa3a8209ec1631102065c09e41638b4e16a40b184d309a200142e783d3080634c20b1c8b1262a04f61578d3081bb00342e7970507cd03561a18d2c80a7352c06a80dd00a6118c6c44053864206640b189db01aa00e42d5813d067e1e1c1b38ea11d56105c0298e6f08ea2c246d2882d19a10d9e06a84631a9504f60cc8039067e008c09e432181aa0c841b383998a2e3a821b3c32101ba3612190c0dd01aa0b2e28885091b11058e19089db01aa352c2d2836702c62c4c231833f05961b24755416382c6352a1b3c4c713b5058e1b381631c090d9e06e8d7486430cfc06e83f3030d0c561ff8e0081bb03740cc42fd8e5604347a942b991660ae20ccc0d51a9611340cc41c7a9064ce206ec0dd067d049e71585091c59037606e89db007218443368787024e149c17e80750046071c77684bd033e11d499484be838f03546a585a90b4a071c670846305963aaa0e3c9db1a9616ac2d484bb2806071a17ec03913b619b43c3861101aa0f342d385a90b4a1644013878d0f021594056847708561df417e85c919fd0bf601c878d0b521694aa487f5033a52041dd8c87194232d44c98cc6824f00e433687870c22049c375939d20ca1e342be80ad05d2189ca64412780721e1c06a89db0072159423b82fd024e19b4308878d0f0202b43be41278b5216940938ce085fb19b401c861100461f543c0818906dd049e2d485a5079e33e206ec9db00721fe472c80dd0b4e16a417e95490642049c66f42fd80721fe472c82fd06290cfe06a8d4b08ca118c75642fd8072169c2d485270801037601c87f913b603546a580dd0a4e22842bd82fc81bb037401c80d5079a276c72c87f9065e0044009833f0e521dd43e8900d0ce211dc21d433f8dda53ecac5879b0c225acc210432f9cb21bb4757838d0a9d0c862d585a70b52228467a4315862a004c04483991d5d0c5637687f9273a1ccc096831508ea154218ac4bf08761f54338412788ea37b206ecd4b08ca03566a580dd1bca0354190812706290c86190891c824f049c4ec842313a5049e01c89eb024e0cbc69c8eab081a1144739857b1d010cbe211840b1a4615ec1b343219a623a847528451081e39f40368e6c862b00e46f289eb1a96169c2d485a5062a33fc831833f16310c566f280390c2a4c3400b801113d61acc6a583150f660ba4197848306410cbe2c38583034a10cc1f143218b4e169458d809b155d0c566f2803913d64e0206ac0391bca035408a86150b5616a41eb89eb262e0044009801707de0f1c18a86792d0e2fcc142848b065e10cc4d28c09034a0f8a18ac0391bca185406a811507ae27ac98b8013002e0fbc1e386b31a96169421e843b2a920c8418a8bf3050a4a945cf43159e8a189418a43ef8eae1d4c3a6870d0ce21eec2f991f92a9218940658f4505090f1e6f29317002e004c01c861513d6035408a85a90b4a194ca0686230c4a10f425e96d92a92358c7a28285130e306208ac61507ae4c5c00b8713022903566a580d51bde00e422884530f1a3ab206ac0391bca18543598d4b07ae27ac27983c708a2169c6bf8e3b1b4e035473d43c78b4e36d46c48e4101aa3a5a09ec66d10da1d4c09e87810d310e1e30686cd0c7e1a6432c433f81362ab20e3cb1701362aa206ec38701ba35ec1e38d4b007216ac2d385a90b4a071c72b8163161a2c4c5888965097611442338e4f1cbe10cc30887870ee60cfa0e3d483070e169c2d2841319cd03761e38387007216ac2d385a90b4a185406e8405038e339c66a8ce1141e10740a884851f0606041f7950e838f037480981c70302054401c85a70b52337c4f596c32805101606e90130072169c2d4806d080a071c0c0815119be27ac2a6440580da037480980390c2a169c2d485a507ae339c40f8ce081bb03746a543f38f1a00e21ecc50d0685037601c86150b4e16a41eb930d13d613cc00a801707b20fcc6838d891b06361406e8d770dda38fc1608401aa92228466f40dd8b56169c06e95bd1afa01b42288d7e87e7058c75096ad1d2d))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5a003c10300d203341c6808126d2520c0bd8175012a062c00386971179062e38e9371053a277a003c00729064da404080cd071a01a4081817b012a05d4011818b0f0a458c3fb87a104a2132c63992e309863a8a0c5d48300d20334081808126d20e340bd80950292073c048836d0f1e1b443b98a190316229c26a418b8cfe14d418386c12565001e03481030102520c9b480cd071a05ec04a814901220bcc1b6815f169a2d645a581c10f9e540c439886701f604640e7800701b2062c85d926723e1001e81e900b207216b4489891b10a620d40038904831703640c591f51ca243020c5c0d90dc23b4428f8853007a244c8538276823345ec81390a922ea181c28c8bcf113620c408c87f081f70e345a5836d05524d6499780fa829321a4180954c812b02441b68f0903323bdc3c786d10ece1dcc50c82a1038e21a4aa68c7705520254058818b14b62dac5c08b7d02922cea0c5c18b17562ebc5b9942f1689062e70e887310ce062c5b88a590972558a0c5c18b265e2d020e3cb4d16962d6c0c58b3883333c24048836d004619f40cc8b4d16b229545a581e103823d243fb8b392a5a51d45ad419990d2553463b935906060d8c36092b30a662e1c5308b9b16f257944f14103819a0db40409369290606643dc87b5038e19f4081809102f605d44448f0903c255341a380390225078634a8b4d16b22954a81887b10f2202c47895390bbe2d443508b5a8207020406681990f6a01a41c6815f03c207d439d90d325a600748af8f71283a0af42fc851910d2040c8a441f580d203341c6808126d2520c78481c3030205441ab9227041d078680990bb1f8e09948ac81c30ae9071e77b819980d203341c6808100464da4a4186e30332071c0f087730ee207d478481fd0542083e4348b4d16b22d2c5ab942f167107f63d9835d010e0a920fac069019a0e3404081f517e6070c45441f5810203341c6806910d2520c0bd81751e221cb46398a9709490786a418081019a0e34034936900461b8c0cc878f038f1b8c33e87850f4221a40e38f091e922d6452a8b5b16961c7c59c41c7a87a18b41078c9f2081066636b86d109221e84342868b10d20ba4897899f068e21d410a41639212257a06ec9090f6101a606e8869019a0e349ac8363019a0e349ac814701024da40b1806917e1058ea419369010203341b6838d05524d648318163028e03740de819910e6219c034813c83330eaca81832b1665058e5398a7d14e229eca859502828f4da4067413d871a2fa41b682a926b24cbc8318c1281bb4da406e80ce824f520c075c9ad17a5037604080cd26d22f1c536948317a60e3401180eb035e0372075c7d1010203341b69369178e29b4a418bd32a0621ec47180230f1e1dcc4848bd11dc62f5206ec7d106da540c43c88f10f9e2c8433e878501ba2f5425c9565207e1ae45da8bcb0c623c24a7980610e7503763e886850d163fb4897943d0c6e3c2206acbc716421cc419281af1785023641f825c8103020406a808d072a018c0758e5a81ab0f8441d8fe10c690236040810f072a018c07583e126d2520c55995f323b247548d58f2123a2486465c8cdb014a18a41138f4081030e543cb839500c603ac1f0802329063f8434486911566131c745853c80fb4e245f94079a906131c3c68395071a0e740379483156501be42690b51c96525a02fc6c30f5a014e33680230d160fdc3508e93086e56640469277267a004c1ee897c808304bc09881b0807700e43ec8711004624a201cc075007200ec6df4039807200fe3ec874f0cd21d5c30880230e163a4c3b5403b807200ec3898ff880771b0c01c803b0f021ce201dc03904c604a201cc7d9004616bc01c86c90f8a1a14867403980ea4eea01ac4ef1dc9003630686b70be50016700804100a636e401c805f0eae0014311860d00a6003401a8511007e16a42d289bb1a16343420c8659007615ac109804b11f2232a02fd2b10019014e689800d006a144420c806e8083003401a8511007e16a42d281fc8077001401a89bb1b7a2e242258da6800b00146f54035827a3792006c0530072003401a955d1af500d60068053007200d40bb803b010a020c09882e700f2367c68f8e271c9e373444e80330442211c41a80ab04c24df40f083490592396470c403b80a605dca2a4035801a00d40298023007601040b8838f1f51010602994550077014c01c807f010a020434d8a130b4e16a42d28585290233fa01ac005076e00e2006c053007200343758d750a4e4e7401a81cb0076014c02180390a4e008c07281c7005500ee03f80810d3500d602980390a4e039401d803502ee4b5a01dc0530072008c07290650086001403f8f5300560ec402d85091cdd00d60298043006a02040b880a6806b00e429386eb0d364e72006c00d1b060e4c683841901a9003601d800d083234b469c800500a600e4691803500360214041957f1a4e343c450807d0ff2226415c8d16806b001469186230046014c02180390082183401a957e8083515402f801d008605c40bb87e0806b3e440a3400d806a010406a800d00df16a42d2806e81ab16a42d284f701a900d62d485a51b5e13dc6858035083203562b585a70b52230c46388af110a13442e783d28077105c2d485a5007634b427b8d0b00df38d4a42403b882e17ec2d485a5006a01bc27b800d8a12) (ReplayFast.packedGroup 6 0x188c7c480c081cf123424392ed00864a0a040c0791cb501be00c8079290601bca5c906725e21314971951280df0064a1f8079000e084ca41839d09864b8c8ec808109e6392c03790b522de181c2d6891b106a078c4bf817d14290206a418079098600649b492e323a650fc8a991d9073a39748d5851500de4be485a84d504ca2f3200cc081003201e6003802100f2034e03a82388033001c01080d300321e5c09c817d021e0ee4428823881a7070c011814f29720e3412780d3030641fc7d4401981ce006401080070d4e102200cc021000e008c7a4884303f60062073c021000e19bc20440d38eea3ac2067c41118e5030e3e985b0812b008403182388043025401092a481531e841ca8ecb12f90256067838d012a0e54003882506720af204ac0a900fe033c1ca92b3004221a404a80c3000e084ca41815f01a6323c26380d5a3a646ac23091d681530254067817b071a0e540618021000e084ca41815f0f6e0ce4091811f01ce21a44ff80a91aba034a054c0450152021426391d32386113c8eb40d38ef222aa067c797012b030c04a802126d20594067878b274a070c0c186c102a24acc99f80d2819f0254061936902ca033c45293cd0cd24cfc23980d39f622fd2067c09501864da40b280212906057c3c2817b01a60dbc067861325661b041858123101d034e04a80c326d20594765809501864da40b280212906057c067cfb106e22acc8b791d920660b5c8d540c3812a008418e800700464da4a4187d300f21a3c3458685028a20947fc80c306da1e1406786c300be2fd2067c3f90efa21942488f0d228a0ab2061c079000e05147fc868f104a1f4c9b488a514164f3460f826d0eca417c6e94079800e008c52680698fa63bdc368402180421e5c03480790c1e043cb674079804220ec1dc4069a906001c010883b071a3bdc86280d30c2e05cc0bc82330e3a008c19c8107021a043c09786d31f5225c4a728f53053e022440b84c325c628140ea4021804201e4003834500d216dc7f080070466030603a8dba80d3001c01085b7012a3f8401194830672070c087812f130201a402081b329ca07ec57a8151189a3084aea4095868a001a034c10d0b8100862db8fe1035a001ca41841500421f4c03a8069046e12fc06080c30466080493492ec80d31f4c36b86a102ba1102010c0230042057404482dc8043520c26381ad1fc2105422040078102001c01081ad082a01a40038ca9000e01a401080232906025405f82dc812b057425f8440810f1cc406a81af1fa22c9c18f8b2280d7070ca8e4021800e0084035806901024da40e1810f025e1b4c4a88087179a4be459692790b66218a043ce5d29a101de0b8814f15fd01ae01080690102001c0119369290601ac3dc87ad0f6a01dc1c6817d02f205cc04381ad05360234083810d021e3d4c71c85e71bce3ba4784834724ea1782046c94d04a1021e003807982f21b4a03bca0b00d7001c03480812906070c086812f00d601dc03c86930cde15e413440798f8a2acc2bc8d2e80ef01ac003812f021e043408381c300d20204011936929061f4c345868500ea4f342bc876b0db609bc1a388a1052d01ae0e18069000e008c9b4838d02e61e2c3d087e7099601ac3458685225e2a2a035c00702fa0204034838d02e6070c3d084cb2446179c083810d0da61fcc0118f530f0a043c9b4806b068e1d4439187271e123c2c72e8079157a2d4a035c785071a520c806927500f21d02034c081000e20ec0108797071a05e40348bf30da6041c086812f0fe63d42034c007021e001c3cb93b702f20db4010808100464da4a418069165a30545f8950310e64d34433813d0da6041c086812f0fe63d4c0358c0723c607ac18d927c80d301a400387971dee0e34040948300ee29f404387d12cba1f9c3b997030b1a29ea043ca810dfa158c8f54077800e00843cb808100d205cc0bc838d063a20ec9b4948300ee0d1c4ef8107021a1fcc93a8c1b23d63d7437e8bf680ef4edc3e88593157a2144774406980420c740409369178e29b40938bcc805f2f1c5368bd3135a2f32010c0810195001e09c8081000e01a4066838d00464da40e18077005e00840d79671026a51249bf84830f82021c0738868810f520c0468bf30bde566c043408da09e020c80940879d1a4fd2010d369004603341c6800700ee00bc0e1808100d20d1cb43865b297a04843e980210c1e021c4348095011a2fcc3db91451556055a04ac081019a0e34034800703864da40118077068e196ca5e81210fa6021c9db8d00810f0c143ed82c3010e00542bc8bf2804352f4b43802327823ddc25080150042501a03bc78b0f0a182cafd80ed0caa155c9e08a8a805f001c29a860f05ed001e9b480070fa2033a003c0070206033404081c30242213c09f4007812a001c08180691ee20334034941d22be0bcc1c692d3005e21a40a482eb1f4e4d647ca909d1dd6074430d90b700ee01441e194ee805f03341c6836d26d2520c0af8b4d16b22d2ca81887310ce03ec08c802f0a3e14647ea4095800e040c1798069019a0e34040815f1e12052404a90d322be5074969826b0a32147c43a83011fb502560818f09012a0c2443a413f871a20fc6e5878e812b0204066838d00d2040c0038f09012a05240af87a10bee04fc5f692370a324b4c4254095861e1b641b7846b0042)) (q (ReplayFast.packedGroup 6 0x3eea040cce501e600fc01a8019000e1bec011936929060db43c4878300b605cc04686950aea06cc71c831b17e63d4c0438081012a2f1c5dd8be503da2f6204ac09514fa2f847ab8bc0812b4ccc439934d012a29b45da8bcb2cce2f0a04ad33310ee216c17782f1012a0aac5dc89e914e102569998873269a1f3c5ee8a6f176e128c4de8217125902060438b2116662c9c5918b25266621647c74077821a001c02a832f19ca006401a8059020e070c01f802326d2520c3d587b30f7252bc03c86d102e606cc3f98f5304a2095c7848bf3172e2cb45998b27010e28ba02ac019006a016401f817d295e015202cc12f019501560b8817d021a041c0e1803f006a0064003802326d21b040d88fa90fe61c7402a94b900e630ac04a4055ab1238fc18d827305223c243ab8d00807f006400393690f1a070c01f805900aa01dc021812f0af101de7fc81c3274a38f40c1898102a2052c71f96d3267e141403792f902ce31fa02ac03f0386001c308878d0f0e00d400c8023290613cc087870f0e264e9471e8d7101521b04959806f00aa020478482630b45016601a8019019500fe0e180070f1a00d400c93692906061c97a81852716043c0a8814d00ee39646e58087007e0fa48c5917d17d62f1201fd0650f1a092c02c8c1b0e9e1d5c01f811281531e043c385bb0fd5000e968806b015242dc8cd91e122e2000c8aa40a9a5a2034c054900b215a427406690a881a740ec8d1917922ba0336280834b17d102a630180a3204e40ac00190228147036c08b406ba17647748f79159233e07c48ba4035806a001c020878d0c22061c97a806b0dce070c087958f0e3101ae00380410f1a01aca5c80a300324da4a4180a90dd61c2c387841d2702306c02c40a9800e01043c0878706de19a430880230be6401c62c406b800e01043c680190cde01aa051c00700821e3400c8035030e4bd49768077038606ca01ac0070082008c01a83450aa608e201ac00700821e3400c80350672048420a93a6806b001c020878d003200d49d380d3021e3cea01ac0a3000e010430887810f0e006401180a9006a08cc2dd86c6806b1e043c38034815352e400380410f1a006401180a903f602fc71e940f10ba210a05fc12f12e102a689f9361035a25c471e40a3800e010430887870032008c83391630cde33943768d09103a11f2044d179217e0b4c81d4005800a066a02dc7890f060dba02cd1e5233a2fac2cc404183860164020817500b6022405180bf0d4602a205fc0a3003202243dc8041071a001c02d805902ea05f43c1878906da070c01193692906033405486a70d56427c4548233129a048c1fd82d525c603f405f40cd86721ab41a740bf851e2fea054c339069d028e044805b000e1504011800700b201040be80890906187c30680190f721e0c1c681c30426199435082591d261b14aae88a92b56140c3758f5f0bde14144304089838601640208175000e016c3c486b70f060dbc03d81b302fa512203dc3450672048c99b87350c5a08ca02dc05921d2010600c80590386008c18994af019a05c4020805b1292277c421881480b705c40868107038601fc3f980e71f5101060038059295e03341898089014618340868107021e00640e1802326d2520c1a2812f00824bf4a7d8c2b0d8202547a9906319ca3ea4968843f00b63b0403d919d17d64792051c171021a041c08780070032070c089879b04720ce402082330fe61ad2044c4ab2189020655984c71916244202cd2a50386006400380232906043c083810d01020ce41a2812f18561e6c04a8bf301461eb43da83130da605cc3f98f530d5e016435a80890466562c0a1849f088501660518007021e02041a28c2b0f36043408381c306261b4c3f980231ea61abc0b98fa900b23ff41198a130a060accb148aba81470064083810d010204bc003810f068a30ac04a8bf3065e070ca41815f01461eac3c4818502a241949c08c1b217246748ab91e9000645ca051c6b70fca11b438c8c21077902560e1883f1fed020604a80070f061e2408780a30f720202051c09502e6001c3c18789021a043c19781c3004651741b78239102a183435186a71e7e1aa41f54095821a070c01181cd0036319a040c23900f318fc3f2406f9eaa0b3c7b1900a804300848eb845523dd008601091ab08b646ba010c45724b1006600c839500420a2a032d02d2062112c81d402181460e540e280190042070c03183e1072a001c0119483021e041c0868c2b00ca05ac0508171062637dc86281b31ea6130c4f34065838613ac97781b31bee02841434021800e1c2c00c80630fa2008c3888f6d2906131c003870b0032018c3e880230e223db41f094831566035200cc06307c2008c7f086890d22019434794831566018c26383e11fc24614003802314824da4af98b8a800f001c04a8019004204e200cc01900de20ec03c948309864b8c8eb91d308ce3f0a00cc06f0f2e05e40b980070042006404080bf13be2052040c007004200640378797276e03b40118fa880df006403c8021000e01bc040878b02e605f40bc878501f608c43a481030f4202a43e2945882071c740118311036602fc7d440fb81021e143c5806f00f2008ca41860b0d321d54a2c87a110521c9c391866d098e11c2076c17902e6039e7ee88148103282c0378021000e020407382390c16) (q (ReplayFast.packedGroup 6 0x20403f802b0ca21934b368075010a549451f892f0a06020c5c54085810a022c328864d2cda020403f94a7011a4622042c08b0102214403f802b0ca21934b3680751fce2e2c03a802b0516020442886510c9a59b4041850324c9020601586510c9a59b403a808107b63f9a040c08500fe00ac328864d2cda01d4011808b1716529c0ff82851f220924047824d24ae1f4c04087e6810b01fc01586510c9a59b403a802304c228fc4978bf30116043c1d38b8b072e495c0ff8e5280ff00ac326807500fe54941ed929080ff00ac03a807f10a20234af6808507910236328864d2cda3e649bd802b00ea191c28189330e56308414582850c0a020c99c8210810f3d84042c5ff1dc1020e45089c91f4101fe015864d00ea191c011807f1f22020c3e1968f05b610d41ed893481070214043802300fe3e440848111005601d404680831ebd023604586510c9a59b47cc937b0c8e1b1404690450125023636286cd0ca21934b3680750c8e008c04a808d1f0a09348a6904c811b02345f14095850a0a8c046c9ef0396277a042c02300fe3e44326802b00ea191c04683db0109024e7c28be2811b008c3e1968f05b61a9423a83db0791021e328864d2cda4624011807f1f221944326966d1f32191c043808d074a0b6a046c6510c9a59b403a864700461f0c58386b3229a4edc12c40878046084415182530d4616e416d860880ff1944326966d00ea008c030807f23122c1c041c6b3149901fe01186510c9a59b400d85bd00c207fc0fd808b005601d45f18327150e0a1412f807f1ec21b3404181df0711021693991ad08ca3fa2041ce1701fe3b8203fc5670ab6081c5fe8e1701fe149c2c0402b8056568c01594550ca21934b36807f01060a8c0438083010a193403a802322161944b36864703221f4c40840878c9a01d404280818d8a0f6c4f3402b80861944326966d00ea191c011817d02ee05c438e80810056251405093310506039489282e3048e0a7a040c177291e010c328864d2cda01d4011802f18ce02141ed8aba805705c40bb8043004600ac0409125025a1f82040cf1d03ca38ca015c17702e21c74011904500561a8c35a402b808641141089021147a00aa03cc2750c7501de3c6807700b20ee203bc6150dda01dca6682c280ef01dc00a809280ef01e4376861503b602047c18f3700ed020637682c107161e2402d8359061e2e4203cc6ed058218543c4878303b63a4c4af835908da04e203bc6ed058218543c486ed03b6286c001838b00b20d545f986150dda01dc8b387890f06076c040895f0a5a1fd4b6e84ad00f102067c19599088901e619991d280ef18540124059800601641c580aa80e70cec11740598dda000ca4d40558782083201ac0b7020900be08782968033135c00a8d32800f0a3408d8f3e8007001c0018713021e00d40a34003805e0064003800300aa52e44128e3e80ab00bc02a81c30032001c04180591856287c7884059800e1bb400c87d10e2206bc03981d90dc5000e0178019000e008c672805900063c442f185db0ce6190c6154003800600bc02a803f006a0064003936929063aa403b807902164b2a03bc077010d01e604080778216453a02cc03f295e001c672802f0032016403b8f1080b31ee43d9802f007e001c011805900f21854a00867b031101e600386e7000601540e18505034204ca02cc02f02ea001c373800300aa070c01a801926d2025426583470e323bbc30a850503de34ca001cce5005e01540e1803f006a006400393692906000c375807900b202541a3958b0242028c3c4878302ea0234399830911823c2459694e10bc22dba046c08d1a01028e03792d1179902563a787570076044a03cc0070dd6006401193891e2253fc2f185db0ce630ac274806b8e4e190a02cc055007e00d400c936900b2294c888801f1799016602a8ba6800700649b48ce500aa070c01f803520c6000c02c942914a501668c39111179a31fc8c5801f0ae64e248c14003807e0064003802300061d3c3ab80a8800709ec00c936919ca4be4017809100aa070c01f8035000e520c1a38c2b02423c4400180b1034e016426587ab0f661ee403c86d11e1253845308b790abe514a02cc1a70f3634047788813008a0a7402d87bd1e863cba001c15f0f6e01bc001402f80aa070c01f80350032001c37d93692906404c02c8981036605440a596d300d638fc017836d00b615d45f980870146444404a8be918262fc460a933310e6219ca738bdf067a305c6e49381182102a69548112812b001c02a9013038601640d9814b02a25b4c04a40a3803200fc0e1800700aa404c02c81b300d6052c4c08e3f005e016c2ba8bf302a25b4c5e6809584521412017c03f006a00649b49483005d01ae00380552026070c02c8981007e00d400c936929061b9c3ed806b005f24bc0378087005d020653680eb178d01ae00380552026070c02c8981007e00640358bf3115201de2cd8c2a80d7001c0e186e700aa404c02c89810fb600d49b480190f5600fc3d987b900f21b440d9814b02a25b4ca41815f010e01ac2cc9111239a1d3c1da406ba06e42ec8ee91750a520b4c0514059834e060202ac019006a01640868107038600fc0039369290601541978ce500ee020418992ed030a05440a6906500d6547482785e305fe30aa035c92f00d616645f591a308ce) (ReplayFast.packedGroup 6 0x42d407980f9292d03ee03b919881f342d407982e505a603b603b916e81d7188c04240e78086077206ac5b72be502b604d809d0319028689987ee80bb18e492e4033815a1c2c1f5401f80c2511a003c0d500ba1b743128f330246084c003801f1e3242ac8c491910066181c0f38833110e2324829917f0c1e55fc42880ff010a460427991870e6e10342b6401f8dba04e2003c60d0dba189479981a5033e048440a8213023a048c0d681d7010a1d4c3a6823b000e154c09c80a11a66007a06ac6dd240a06940cf8121102a048c00682130c4a075c073860d0ca604e411d85530d66284c00fc01f01a9039e07386dd031d039e090811d05821774902800d0dba18940eb86530242047416085dd0bd606b40cf9553226648e206acf19215646248bf8707230d001e306823b0e1a001c42140d3837a02e43ce94528183178c2ed808480f3048ca54406b8d320212008c011073d00be3e887148023183c9868017002200bc311847b2afe01ac042402f8182183c986801707b64ffc03c89eb0eae02142f1861f0c4212f402d828b125e182401740798c1e4c3400980170182035406980852cda039c2e4860f261a004c04285e3087a000c060801727fe131c25f807f0d9a20dc247838904b602c45f9875d2c0a2cdc2138a51166601e459440e7853212a426340d38fa21954069871521d903560608ef681a71ea426394812a1e1302060c60f07ae1b24069839f01ce503406084c726da0352073c60f261a005c07390070d92004c9ff87d10ea2195433487a10c861dd43b982fb0c4613044f28d1c81cf183c1eb86c901a64c3400b85e50bd60fac391839d0ede1c8411b9545050236b2038c03d1a6e01c202bc057081a14e492d40dd996e126454d40d582ca581a05ec68321f9028e3ef8340810f0b8414a40858cb2003432940618fa600340658139017a01d4987806f0d46008c0458f990ff6503ca2886250e123ccc122813b0396070c25f945500c256a48c483c92b42249c0428ef3010e0d7a030c6251e6604ec0e181cb01aa5a1c06e8f910e2a018410180a281bb4ce414b946b2ce5035630686b3126d02f600686a3017a282400a801d2ce64c5c09440bd801a01bc35180232d0e02f41528129035a183c18c40bd801a032c03a86a3061a0c3c1b780bd0486410c14140bd8fce04e2002c141000a21ac1a9406f817a1a8c01187a9017a01d43ec86a30046058c05e864b0c8a003435180231e8e10bca028fed048e01ba05ec6a3004602f2069c70f01590336006838680df1f643258645066e3d1c315867700dd02f619692a8815357ec3d040a39fae0b42050c6b30ebd02560a0823d02dd024e0068145218a4f8c0e44091801a0382046c0e3107102262fc822503a501fe006823280cb18343e985bb143501060de8dce8073010401c800d1ce20d14020c03900fe1f6436890f500721f6403f86d10d42552c34e88c10bd228d402080230112568c0bf857f1e121d6c37494692bce2b045c38b4f01f20192044c7d900fe00e4a41802880ff1b149ff8023012201fc362802300721f6406e95432b4501fe362864b0c8a01043ec8023097e273c049808900fe1c8c04685d481271b149ff802301231ea4094408d811219c433a847927561ca4421943c8113123c41b95e081071ca4a1e407b8f92041203cc7c7073500fe347803f0155010601c85e90082550c25d95c0808300e43ec8023046e00a4a6093ff0f521f64094804100c21ecc3d8406fa66a0972020c64b001a1f64094875f0dea321201bc9470f1d00d661c8035154500be1458078805705a4115400d8c9a01d4015800d07b60ee2006c02b00ea0ee403786cd02720104017944928ce00acaed808d0c9a194403a864700464c5ca058011001a123cabf902f0de604e498b8011289200bc02080230c8e01d4328864d011a576c015946700de1b34a05800d091e55fc241937f14020ce400a8a09045a151401b82612cfa29342df841b011100de01b84f32cfa4b4c2df83330a0e0b4c91b400d86724c5c00a8a0900264dfc03f800d0bd619e403d828506d640641cb8316801b0ba40068f0c80ff0dbc3bb87ba80df00bc3e983f8808300acaed808d0ca201d425f9501192248ec2228d51262e037c0088285108a34fa017c02b00ea1b14350923b088a0aec98b402b808200ac64c8139008200ac64c8db1011a140caed86510c9a210403f833910de45147db8869264a04949c0402b811a1944020850302461934420807f00ea070c09a802b082a098401740418c9a210404895db011a194403a86470046519c02080ab1b62020c116833902fe4dfca2487fb00de2254103902f05b60b046cb809325162bc462e93a118a1024eaf6856709222c045488c63145a30a2037c0750c9a210403f8041010605fc19c8db12b4602ac01180932bda3b846ae86cd06b628240378279199a129a049cdb1015613cc109833902fe024c29882c081270984965808908c2420c85d408d80ea47a48f2846108ce46b49ff8fc4810b3cc41b08f2c810704e4015c64d108200aa017c17f291e05fc0b8817d004600bc0878c21025e041c05e82fd0506037c3f4402b805604a203fc0750f5a1b14350807e8103475c85a826104e23544267919880ff1b54aa589e680570204428807f00561944326966d00ea022c041828517e6529c7f340838116)))) (q (q (ReplayFast.packedGroup 6 0xc60188804808f54043508f990919010e3ba904d02a500b6001839680431b14066401f898a007a009c013008e010c1dc40138026011c7f0401fa5c6000200bc9ff18ba31c429f8c24802b007c09440138086004c02383b88027011c009801500a601d4afc8725002e00ccaa24017802a011c00980751dae3b8430585c705222e3c3188b8d0042005c0868ac0804312e44ea40178cfa1ae448788e30b3a4f6a00ac013045e189430580572c66005c01980a08027011cb288013005a010c023826100e621d411c8b4f002a008428e8a5d21fa12c4b308b8e802b011c02180152a0a0b8416c8a070f1a2dda00ac0470df200b400b801500265b9c33683d526a611bc23b80811dd642c485e83692171020637c82e10592439416c882b1c2a065c0408f2b1e2e18443c38ae910c90206040878d23e90206486878d238101ce43a8f1921564634731882b18ae253c0cb96e707aa52dc8c04071831e021c90590c080af003411c40538c1624da028c5ff25cd013e12383a2809b1ca43278642809732046358c7d18be156c1e5403d8d461a7c350925f2b3100c69a688670129002e33686930f16014a002c60d0109000602591d90002008402880212066012c8ec8081000a148c8e780db09e600c48ea90b50bfa560c01884e2800b000402b803100964764010903323a2138c8e9850d00a22d4a000d0b500ae00c48ea804b23b2020430a8021206647446f9916f01b20b4c01e912d03ae01cc79084e300e2108c74e906109f6215c4158833239e46dc319885310024b64375862f24d6326c29080011f8617cc14682f30016013c02681b70132058432f823f056a0adc3b4800480e713cc038d0b500624754010903309c6424a01ed16f006247548e8803d08463c8201ec02120660b4c01891d5007a08644828833100217b4790405780ae084c01891d5009647640408615004240cc8e890b5007a17f4790807123320b9448288331002148452292d906e901c685a82130062475402591d9004240cc8e8807722de025c8494057842600c48ea804b23b20204010903309e6148c8e780db216a17f4849808d2b05014603b82e480630084819803128464612018c08100964764010903323a20c7407c8757216a00c40288f9700ae5744003807300ea152c8b791d701b2180c03881e910664ddc08080978a1a474a038c08104c220641478d512332031c02287b70fd9015e790804b23b2014404b8021206642d407c912d0346475c03a861880a3025c8e8802120660204790804b23b242d43ab80f90c2a084c116800d225a014403885ed03461ff48eb819705621e0407591b70c3a015c29b91cf0dd6148c94284ed09d2055407480f0812f0204790804b23b21d5c30a91d1081a021431191b68103008481991ab1e52012c8ec95ed010242d448889b5011b03b41724081a3a200848198f212bda3ca48d5804b23b242d43b689b5225a45bc03991851ac20392039c6ed03ae18343ab822d00ca4ee2025c021206642d41758607009646ac03980812bda02bc3d38f0722de27148e74081809646ac0109033216a0bac8e88513134e3c82039c04b235642d4010903305d6474428980fb2309012e010813923a2008481990b51e42012c8ea860f0c0e0bac28986fb01023e6c057840d179e560c8db81a901ae036431191cf22de02149929359285604943ac8073127653b2040d1d1004240cc85a804b23aa00f4312822d01021cdcae88075011a0bcc1808fc0811b082c5188346810347440109033216a181c175803d0a264f948e789c522de03647b595708097144c21180888043038c2db8021015242d48ea85fd23a203fc8ec873d009645bc4269571123620d474e8f2080973c848e8802123aa03fc8ec873d0152475c071804b0a4a473c36f909b122a23dc48d8835216a040c211930b1cca087c8cc828f011a44b2025d0b5004203fc08181db23a247548ec873d01c6011c27185fd1d5e0204790842319c6025c47a91b7225a012c05f8df0820747448ea91d90e7a46143b0942c81ff1acc071c02109c602a485a91ab2be6420c13080e310320a3c6a88d032331038e8d580a9216a0084af99485110623dc44288ef09c647548e880e323b21cf498c40e3815246ac85a80212be6138c6c780e322de0b3408540e381fe02a485a91ab004257cc271908304c24754a42888311ee17f40718e47024a44b448f86b10f5d03fe05490b523560084af984e3210609847b240a9a3a202a48d5850923a502a68e880a923b2142c8e940a989e63f4a010d1d10152473c01084f523a503ee79080e588322152010d1d3216a56948d580fb0c1a03943ab95ed01fe363c6468021042646641e8881881ff03ec07290b52b4a46ac79095ed00424664166916f1c8e040a010c78d0041039607d90b52b4a46ac8c28f212bda215416482d901c903eead291d9235642d48e88f2120a6221447780fb0b5a45ba07dd0b523b202a48e791d12b4a46ac7909053110a23bcb6891990a56038c741897c81cb03ec8b740a98152043c01040a9a3a6039485a91d10c1601d408492fd23b2142c07f89911e4246ac05789a7109a319437b8b69024a02a419d875482130424087c52510a1042e3c691988213182c03a810923a2474c8d58509230a42d408391d92bda04da084c2130b8e4dd2083c0750065040e3b6912c81f3) (q (ReplayFast.packedGroup 6 0x10c00686c50006019403c80210156568ca23902128aa006413c8c608043019400180ab00f2010c03e80210f06006203ec079008600644e8806500f24ffc02180030d8a003413c82a1048249d4ad18d5c80f301949ff812900ca0184001800d0355019600886c90771017e02180210f060064021800d0c1a004449b40438d921b1401187d3001a058c03787a926820044094403f837e24fa017c003005e00fc0214053991251041cb40438b9202ba017c5c900a6131c0008ab3005e2acc03a8ab30922010a02ec05301c2576c25f404381c2014c070868d2462038434686870252017436b80371f321234021405d82521a848818f4f10ea147400040538d1e00ba021c7df017d00be03a802f00831f4c00086d70d421714a80402f800602ac029808b00461b0c364802f00860104198404386fe0172020c6c90d861a1434587d300820d943ba8043070629fc04c4053800600fe1a2868f0d1605140559445007e1c64377897c807f0514a22868f015600341a2803f1e3e26840408266807f0514a22868f0156003401f86ff1f0e3f2475f8fcd01b602247ca40419e364684211919c807f1a3c020803f0d8601d40988003025e039c045802306fe014c02e802f805e1fdc120405d9f763c4c12a4053808200fc2db80750262000c09780e7042601fc13186ff1f7a3f2475f8fc5014a3f32020c5b7019900fe03a80d5192601d40988003025e039c34786ff007e3bfc05e8000807f1f4c03a80030672051406193391f1500de9358c9b0f863034450403393fe0002018cccd22164cda017c68b0d0a44bc3d04027801a49ac0544019803200341208075001604840e5948327be43c4145401980163b3400694bd004e006425f40278d1e008c03289628033002c347828b05063b343e980190bb2183422c4019818201acb36877529ba34ea007c0230ea227f2005c075000618c4055800f0022002c3cb400f800602ac007940b12f9003e03a8023010d002e1dc800f00ea003c00591ed2362118c01f8fc8801f002c01380330b2247b48d884492391002e005810723ce39ac7e4800f08ba0002007ce6b1f921acc81c8f2713d611448ef91c900da003c8de400b822a47b2004c0030032038c01b85c91752167c5cd8a670136002489a80ab00623eec0558a670ee6262c017868b00a60174005865d013e3e0ca6b402f8fa644d45bf8773131600bc851930900e60e5c410836f0df6056c38d804100f2401202ec7730002014e342868b0f1a1f4c06486c90fee0dbc8978073068e0232018cb3316fe299c04d8baf21ae1a043e6962d0fba00047e58b95019e2d0a004c5c9006e00640718ba900120db41c58b71028200c434780bd00a500c65ac8b7f14ce026c7d687730b3e2e6c4c5802f00e620843e483af0d7e21dc07b80f5124600c43e990a326120dbc37d87170e361d1c31881c88063299c4c68989175e435cab18701016602d4ad78031012900262e4803700322dfc0718ba90b3e2e6c533809b0ee626344c488d900e61f2402f805d29221e5ca578baf21ae2d6441086fb28fa558c3808ba3032602cc05a800912561afc84a80f52b5d0176039868f171a02f432d84c700ba2eba02fcb7f06fa2d6200cc0e3006e17245d4859f17361dcc3eb8b5900be136c03e836d07024dbcaa78793166600647f0407dac4a00dc07185c91752167c5cd805f14ce026c5ac80ab00fa025c4d893591019025e293878d145640ac9c99591012d01f659984db0fae126c38a801900fa24d202fca6701362d649ec87052c4a2ccc055877b00be2fcc045859080bf1dcc2c381552a921c143eb87150f26203489e8f9d00be0e72071c0370b922b2201bcac3158e16742da8a43095e00dc03980e301ca2b02071c59d158203a434784270b6a2b1c2ce8ac3148612bc01b80730f8e06fc018839b0b86038c0ca88df0992136c45f9535158903a62da8ac70b3a2b0c52184af006e1dcc07487d326121c5c035802881d31674560859d0b6a2b1c5618a43095e00dc03980e5806214ec32d92b681c71c142b2954927b21a3c01f8427031a1dec63986411f6500de3b98713084a00dc29585b70a5d00de26f80230ee61f4438986f10e4a00dc02940318b921a0c01187370ace4254533902f00062ea456484db275e51f403c8fad01364f64aa492d50f561ecc3dc872f033a069c5b882c501de038c599877b06f20a9c5a180b70062527a071cb672406571c4108b59068e082206dcf871f9a146c7de40d980ae032a06bc74300e502be26380ae819b01d4b2840c7897e02fea808000815f2acc00040ad86fa0dec0c640a9801a152a050c497064500662918018805f1c4c017409f8be211a204cc68b105d025e0798a10812b12dc19a404b89e2012a046d5d31f71020604086fd2d2102060568a81013e293a039c0730b922ec2039c003159a16d40408bb3011a01cc59b838b13f202545c18097204a2d94b20947e812f02045d98a6b000624e4566409594d602340398b3701022ecc0018acd070a24e2039c003159a16740408bb300062b345358073269502365ba85b5010229ac0018acd0282157c8008377040d02060018acd14d6022c5c187cf011a0204347877507165242046cb7506e6050480040878fa6258c36a870f2975020653584af166e000c566859d26ca022c5c140738702081a029c4c70001) (ReplayFast.packedGroup 6 0x2304680402fa7e6004c030402b804200e401d86cf2cb900a60108028804b17240128017011600d2012c0030116009465f8b05005620244708033078a00ba019c0010e520cf4019402b8056031a017ccc10376483c6628cbb275e32f2015c025160a32fc54d80010d42026c4a580b1032602dc618802b078a40041bf9451043500ae01c833d1f7100962e4802f067a0094676831d00062c4c0dc887b18de0df4011802b19b600dc6738aa30b2e4d1a01bc7d300421c5400a90a30da100ae3e9802500062a8c676802f063a2c4c1d483c5077e0d346708ce70e661dcc1b786a100563352017d2f3002e0ea40218737124e00dc012800100424c7ca2e803f03d60aa40de8dc110e64d34433802f1626011c66a91e31872018482540478d421f4c3b2836f19621d9c1b98350805f12ec0174043806e0094000804300671f6401940438242010a01bc0250e52048401f803700874f74676403f82424f7455140378f924bcc00b83a90e52249c0128001005e12ec589809b020a064c09c80f30d7e31ba017c12127ba031a012c001005e00dc1e58f41002e00840118025000600fc3518ef721460c4c03b816d296500fe3e9836f0ee63292012c1c10f9e00dc1d9887b11c60f2c2da8733112a0bb401240378752005c01ac001063a249c02196fc80671d8c02f8daa805f00840118043255100ae00b83a9124e06f41d987d300422e340158c3927e655d40309045048100ae439934d10f621c4a37966707be411464e40258006013a00bc037000600cc03a8047092200340108017050a00fc05180df126a00340109623012655049844017a5be005c1d4804d00420e5c37f87d3004a0f1401a8f4103e601dc4678ca4804b005c1d483970eea1bfc96f804d06da00bc43d8871001a0084051802500562a9c5418a4b153e1f243cc94c3154210a402940758156568c010800d1182008c03f8057067255642534033801a0084b119490805f0eb41d581bd154d00ae0de802b020a03443e48809162a21e4ae6402594ea3014015807a802f519c01b800d004600846188a9b005e000c8628c5d160a00cc3508cb7007e428c65c80170136167c4038025103632f49b983a1194d00fe010800d065100be5f785c9006e30c400687d325be2a6c65f83c5005e02dc660809d0d7600fc6628cbb0b3a163c5828849197901c601088c080d717242638aa50b9233ac257800080cf0084862406580424aea031c631063a1d0c47f8072802f026c00b404f962a2c3c589855d14750136493831d00ad012e00693f2808f0084048403780420034825402f804212449bc8a02804b32dc06e90752822005a010c02f004a1244010804721860092019c1b7037a2c12012c02f0d1e032c00086c9004900ae05b80b91869008603a8021005e3d92010c075004a1a1c346802f004100960178238804300dc09485b7005e04e200fd2912a49007639f807280373bec57c91168033183c042400f805e1f640079378802f1264270400b805e0a2c00540158c1a1d5c0098023010a3b14a2d86230b92007c263802a80271d5c00980770031004e306808b001a1d5c1a381212245001e312808500c6176c3058007045a004ca23801b2b460e22009c0170026001c116801518e6182c3e98331261d005e035860f0c1609e41dc4015867a196a009c06b000e08b432b831d0722183c30585dd00c60d1cb398c9b05f21cdc325801d0f961724102804b267221a2003c06b0722019430785dd0bea098400b80150426003400381f9057e008413c83f518e642ac8bf80711e3257a48c08c5d18e231a40508546800f001c00b860f0c16098402689a8800f0054031860b0c1e005c7f38013001a001c05386c10396131c5599184802b0054010c0170c1e182c7f340158042183c03195a30029008632d87d10c164edc3af401780d60e44032860b002e009401087d10c96013cb0b8289018a007a010c9270bba00343278b8b0002008472580711d0d0086624954d0065005e00b8067004207e4305828500ca32cc3078934804301ac1c88021130a019e03583910c4a019c4cf90c90c96101c09d40678c9e01ac1c88b8b001a182c00b828500ca124c0eb804d1f3204e40fd85b90026101c033401780d60e441b680650c161774318807900fa00340fc804d02424b6c54c813b1c9606d4038801680fb01ac1c88279004200e46ec804e8043196c010892680f301ac1c88079001a008432593d680f301ac13c862500c6568c2608c73042101ae305879680cb182c2a189d1015d013e2ee86250fa2193ca23934127c2007416187750716303a026c005009a08b432d833d268101360268025000a1f54263404d804a00440268e331dc10136002804f00ca196c012801103fe013477087c308f621fca35404d8e660132032c64f0ebe1ca49a0404f8c4a00940088005132202143e88289009b1f0c77040258c4a00140eb95ed0c1e22e404282f527fe0e2c142804f19660f6c032804d004a268a032ce33091235e4446849d00010016035862500ea01f40118065000a1a7403c407d801a01ac01087d301024f04307807d0da9020603586250046192c6b6407d801a440c7af4079804644dc31f406b80d600bc01080230fa61b5434e869f00ca3bda035c0750042008c3e986d519221a7434f80650ebe587c035860f0251019690f80048043))) (q (ReplayFast.packedGroup 5 0x1c00080210006325c0088f69001a018c00380210051000e000800700421112000c0010016000c0068061000a009c9a0926b092200447708024800b002c000839f025100060058003001a5984007802b0012007c00c8f19000a087405e800108ea165484a8073208a159cae140058006002c0078009001a59840118013000a00d43d5887527690016001800b001e002400f80230036003400980191e3200acb30812b200a04e400282230d660b847c0401f82520144af94009800600340159661003e02f40049143004a4d6a011c00308ea0102007c0032cc2003c00686b1003e002405e800108ea00ea00fc00b10e900660038423081a117c01c400b8006002c00ac6a100cd002e00a800b0022000c23a84911dc200ba00ac0030d421582005c7d30b12000e06f8003000e008414280d88007000c06f808b002a589c7fa843900ce00840038285001a002c32a802d1aae09043e98358802b008400c80150952031a00cc08b001a008406f8007050a003c21486b10082124400c87d9035e00cca458f0901762cac2138b27164202b4069401980821244045800d0042037c0038285063a003c35880670d4600f478480bb163e109c593807314ee01ea007c01f0082001c0108bf3007e005400f826101be111c9c481f70902188c0ad800f003215540fb877f01be003c0478007009214d402183f10045010e0038021092a3ffa00fc01f000e00845f9401f8086438c13080070042019c008801f00061bfa021c261001a0a4c13095a125e212440038fb91d7e3efc7e2806f081a00ba01dc03b25850016a1b8004807f0034272403ba53e3dd441191148063198c75d4017a31e3ee42299182801b003411980410d62005c07e9229006100e6010841f081a000403692a6806f13748f940299ece3de476340058b921f4c62e80050051003e350800e80570084015403580424fca019c0210da100c60108005218900be3588025002e0902011c02302b100ae3508ab0802f005c03540138fb2008447f938327e6020a003c021000e0c4c86280130056008400387972922008c30691372aba24da009c021000e1e5c1898013218900ae01080070626003486240078056015c003402b800e1f4c01587830006568c010804b00fe0ce4772402b800e00340108068800f008c010802f000636c4ad180ab0722001c0159309276e242423f8d008057000cad180ab000e0e44017802100b2004c0158032805f008400195a32cfe02ac0038129008a1ffc017930927fe588a017c7d30046008426b86150e26428c3878f6d0062016a003c7d30042001c3c1802f00a9001e01180212612588c48480068067) (q (ReplayFast.packedGroup 2 0xc3188065001a0014001822700e61d0c00080030c62001411385490011000e00180010042003c0088036801f001c0108934801718c40948007001a00841e4801301ad0026003800d00423f943b0801c800b000c0008021000e325c0088071000e00040108003192e00440028235000e00840188f00800b) (ReplayFast.packedGroup 1 0x172405780010006005402e4001800e008400089350002001c01080110889000e0008003000e008400b40038002001400182270016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34957 : (runProg 6 (evenMask 217) (s34957,get4 s34957 0) p34957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h110 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R Z7030 u108 108),(R u1 Z3 1)⟩,⟨Z952,(R Z4558 u100 100),(R Z7584 u110 110),Z952⟩,⟨Z1821,(R Z5378 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R Z7165 u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4797 u72 72),(R Z7750 u110 110),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2016,(R Z5568 u90 90),Z2016,Z2016⟩,⟨(R u38 Z2769 38),Z6619,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z483 u12 12),Z3813,(R Z7263 u82 82),(R Z483 u12 12)⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨Z2143,Z5858,Z2143,Z2143⟩,⟨(R Z2987 u62 62),(R (R Z6762 u68 68) u82 82),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z719 u110 110),Z4210,(R (R Z7503 u24 24) u88 88),(R Z719 u110 110)⟩,⟨Z1517,Z5265,Z1517,Z1517⟩,⟨Z2340,Z6143,Z2340,Z2340⟩,⟨(R u126 Z3208 126),(R Z6882 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7066,(R u65 Z28 65)⟩,⟨Z984,Z4652,(R Z7626 u108 108),Z984⟩,⟨Z1837,Z5413,Z1837,Z1837⟩,⟨(R u113 Z2622 113),(R Z6434 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z281,Z3675,(R Z7194 u82 82),Z281⟩,⟨(R Z1177 u88 88),(R (R Z4863 u72 72) u100 100),(R Z7788 u108 108),(R Z1177 u88 88)⟩,⟨Z2038,Z5639,Z2038,Z2038⟩,⟨(R u127 Z2840 127),(R (R Z6675 u108 108) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3859,(R Z7291 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1396,(R Z5194 u90 90),Z1396,Z1396⟩,⟨Z2162,(R Z5994 u68 68),Z2162,Z2162⟩,⟨(R u63 Z3037 63),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4286,(R (R Z7519 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5298,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2371 u62 62),(R Z6198 u82 82),(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨(R u63 Z3237 63),(R Z6909 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,Z7096,(R u1 Z45 1)⟩,⟨Z1048,Z4716,Z7670,Z1048⟩,⟨(R u38 Z1925 38),Z5491,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2670,(R Z6519 u110 110),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z343 79),Z3721,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z5063 u100 100),(R Z7839 u110 110),(R Z1285 u90 90)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5715 u100 100),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2886,(R Z6721 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3994 u72 72) u90 90),Z7380,(R u15 Z621 15)⟩,⟨Z1438,Z5217,Z1438,Z1438⟩,⟨Z2212,Z6031,Z2212,Z2212⟩,⟨Z3087,(R Z6828 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z768 15),Z4362,(R (R Z7538 u24 24) u88 88),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5323,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,(R (R Z6238 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R Z7133 u110 110),(R u65 Z130 65)⟩,⟨Z1076,(R Z4777 u72 72),(R (R Z7723 u108 108) u110 110),Z1076⟩,⟨(R u38 Z1941 38),(R Z5536 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2701 49),Z6564,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,(R Z7235 u82 82),(R u65 Z437 65)⟩,⟨Z1303,Z5083,Z1303,Z1303⟩,⟨Z2116,(R Z5775 u100 100),Z2116,Z2116⟩,⟨(R u49 Z2921 49),(R Z6745 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z688,Z4142,Z7411,Z688⟩,⟨Z1492,(R Z5237 u100 100),Z1492,Z1492⟩,⟨Z2253,Z6076,Z2253,Z2253⟩,⟨(R Z3121 u108 108),(R Z6853 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z885,Z4462,(R (R Z7555 u24 24) u88 88),Z885⟩,⟨Z1770,Z5348,Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z6994,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3395,Z7036,(R u1 Z7 1)⟩,⟨Z964,(R Z4566 u100 100),(R Z7592 u108 108),Z964⟩,⟨Z1825,Z5391,Z1825,Z1825⟩,⟨(R u49 Z2551 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7172,(R u65 Z233 65)⟩,⟨(R Z1127 u82 82),(R (R Z4815 u72 72) u90 90),(R Z7755 u110 110),(R Z1127 u82 82)⟩,⟨Z2025,(R Z5575 u90 90),Z2025,Z2025⟩,⟨(R u126 Z2788 126),(R Z6634 u108 108),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u76 Z489 76),Z3828,(R Z7271 u82 82),(R u76 Z489 76)⟩,⟨Z1376,Z5144,Z1376,Z1376⟩,⟨Z2147,(R (R Z5962 u68 68) u82 82),Z2147,Z2147⟩,⟨(R Z2991 u62 62),(R Z6768 u68 68),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z723 u110 110),Z4237,(R (R (R Z7507 u24 24) u88 88) u108 108),(R Z723 u110 110)⟩,⟨Z1534,(R Z5271 u100 100),Z1534,Z1534⟩,⟨(R Z2345 u110 110),(R Z6155 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u126 Z3216 126),Z6894,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R (R Z7083 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z995 u24 24),Z4662,Z7632,(R Z995 u24 24)⟩,⟨Z1871,(R Z5427 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R Z6474 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3684,(R (R (R Z7202 u24 24) u82 82) u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨Z1235,(R Z4877 u72 72),Z7795,Z1235⟩,⟨(R u38 Z2042 38),Z5656,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2849 127),(R Z6686 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3863,(R (R Z7308 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1403,(R Z5198 u100 100),Z1403,Z1403⟩,⟨Z2182,(R Z6002 u68 68),Z2182,Z2182⟩,⟨(R u127 Z3051 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4302,(R (R Z7523 u24 24) u88 88),(R u79 Z749 79)⟩,⟨Z1606,Z5303,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6206 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6914 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3531,(R Z7102 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z1057,(R Z4756 u72 72),(R Z7680 u108 108),Z1057⟩,⟨(R u38 Z1929 38),(R (R Z5511 u90 90) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2682,Z6527,Z2682,Z2682⟩⟩,⟨⟨Z360,Z3730,(R Z7218 u82 82),Z360⟩,⟨Z1290,Z5069,(R Z7847 u108 108),Z1290⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨Z2897,(R (R Z6727 u68 68) u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4010 u72 72) u100 100),(R (R Z7398 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1447,(R Z5222 u90 90),Z1447,Z1447⟩,⟨Z2231,(R (R Z6046 u24 24) u88 88),Z2231,Z2231⟩,⟨Z3094,(R (R Z6834 u68 68) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4402 u90 90),(R (R Z7543 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5330 u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6298,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z154,Z3591,Z7143,Z154⟩,⟨Z1084,(R Z4781 u72 72),Z7731,Z1084⟩,⟨(R u38 Z1945 38),(R (R Z5543 u90 90) u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,(R (R Z7243 u82 82) u108 108),(R u65 Z447 65)⟩,⟨Z1307,(R Z5092 u100 100),Z1307,Z1307⟩,⟨Z2130,(R Z5780 u100 100),Z2130,Z2130⟩,⟨(R u113 Z2943 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z692,Z4162,(R (R Z7489 u24 24) u88 88),Z692⟩,⟨Z1497,Z5245,Z1497,Z1497⟩,⟨Z2263,Z6094,Z2263,Z2263⟩,⟨(R u63 Z3137 63),(R Z6860 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z889,Z4486,(R (R (R Z7559 u24 24) u88 88) u108 108),Z889⟩,⟨Z1788,Z5356,Z1788,Z1788⟩,⟨(R u113 Z2533 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,(R Z7004 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7044 u82 82),(R u65 Z19 65)⟩,⟨Z969,(R Z4576 u100 100),Z7604,Z969⟩,⟨Z1829,Z5397,Z1829,Z1829⟩,⟨(R u113 Z2572 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z247,Z3651,(R Z7177 u82 82),Z247⟩,⟨Z1142,(R (R Z4822 u72 72) u90 90),(R Z7761 u108 108),Z1142⟩,⟨Z2030,(R Z5582 u90 90),Z2030,Z2030⟩,⟨(R u126 Z2797 126),Z6643,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u76 Z500 76),Z3832,(R Z7276 u82 82),(R u76 Z500 76)⟩,⟨Z1387,(R Z5152 u100 100),Z1387,Z1387⟩,⟨Z2151,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2151,Z2151⟩,⟨(R u126 Z3002 126),(R Z6778 u68 68),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z731 15),Z4246,(R (R Z7511 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u126 Z1541 126),(R Z5275 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2352,Z6163,Z2352,Z2352⟩,⟨(R u126 Z3225 126),(R Z6901 u82 82),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R (R Z7087 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4682,Z7640,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1897,(R Z5454 u100 100),Z1897,Z1897⟩,⟨Z2647,Z6483,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3699,(R (R (R Z7206 u24 24) u82 82) u88 88),Z300⟩,⟨Z1248,(R Z4895 u72 72),(R Z7811 u108 108),Z1248⟩,⟨(R u38 Z2046 38),(R Z5668 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2859,Z6702,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z603 76),Z3875,(R (R Z7317 u24 24) u88 88),(R u76 Z603 76)⟩,⟨Z1412,Z5203,Z1412,Z1412⟩,⟨(R Z2186 u108 108),(R (R Z6011 u68 68) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4322,(R (R Z7528 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),Z5308,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6214 u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z6931,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z7106,(R u1 Z91 1)⟩,⟨Z1064,(R Z4768 u72 72),Z7690,Z1064⟩,⟨(R u38 Z1933 38),(R (R Z5522 u90 90) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2691,Z6540,Z2691,Z2691⟩⟩,⟨⟨(R Z377 u24 24),Z3738,(R (R Z7223 u82 82) u110 110),(R Z377 u24 24)⟩,⟨Z1295,(R Z5074 u90 90),Z1295,Z1295⟩,⟨Z2104,(R Z5761 u100 100),Z2104,Z2104⟩,⟨(R Z2907 u88 88),(R (R Z6731 u68 68) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4030 u72 72),(R (R Z7402 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1470,(R Z5227 u90 90),Z1470,Z1470⟩,⟨(R Z2240 u108 108),Z6064,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,(R Z6840 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4416 u90 90),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1725 38),(R Z5335 u90 90),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2515 49),(R Z6330 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6960,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3613,Z7151,(R Z165 u12 12)⟩,⟨Z1094,(R Z4787 u72 72),Z7738,Z1094⟩,⟨Z2001,(R (R Z5548 u90 90) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2738 113),Z6590,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z455,Z3773,(R Z7248 u82 82),Z455⟩,⟨Z1314,(R (R Z5105 u90 90) u100 100),Z1314,Z1314⟩,⟨Z2135,Z5818,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z702,Z4178,(R (R Z7495 u24 24) u88 88),Z702⟩,⟨Z1502,Z5254,Z1502,Z1502⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6866 u68 68),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z926,Z4506,(R (R (R Z7563 u24 24) u88 88) u110 110),Z926⟩,⟨Z1809,Z5366,Z1809,Z1809⟩,⟨(R u113 Z2538 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z7011 u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R Z7050 u82 82),(R u65 Z23 65)⟩,⟨Z974,Z4630,(R Z7614 u110 110),Z974⟩,⟨Z1833,Z5404,Z1833,Z1833⟩,⟨(R u49 Z2597 49),Z6411,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3666,(R Z7185 u82 82),Z261⟩,⟨Z1168,(R Z4836 u72 72),Z7768,Z1168⟩,⟨(R u38 Z2034 38),Z5604,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z2815 63),Z6662,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3848,(R (R Z7285 u82 82) u108 108),(R u15 Z530 15)⟩,⟨Z1392,Z5179,Z1392,Z1392⟩,⟨Z2155,(R Z5982 u68 68),Z2155,Z2155⟩,⟨(R Z3015 u90 90),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z739 15),Z4266,(R (R Z7515 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5292,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2359 38),(R Z6186 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u126 (R Z3229 u110 110) 126),(R Z6905 u82 82),(R u126 (R Z3229 u110 110) 126),(R u126 (R Z3229 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7092 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4696,(R Z7648 u110 110),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5469 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2664,Z6498,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z309 15),Z3708,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u15 Z309 15)⟩,⟨Z1260,(R Z5059 u90 90),(R Z7825 u108 108),Z1260⟩,⟨Z2050,(R Z5710 u100 100),Z2050,Z2050⟩,⟨(R Z2882 u24 24),(R Z6713 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z3978 u72 72),Z7350,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5208 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2191,(R Z6019 u68 68),Z2191,Z2191⟩,⟨Z3073,(R Z6820 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z761 15),Z4346,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),Z5315,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2466,(R Z6223 u82 82),Z2466,Z2466⟩,⟨(R u127 Z3257 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7126,(R u65 Z126 65)⟩,⟨Z1071,(R Z4772 u72 72),Z7702,Z1071⟩,⟨(R u38 Z1937 38),(R Z5529 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2697 u100 100),Z6558,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R Z7227 u82 82),(R u1 Z414 1)⟩,⟨Z1299,(R Z5078 u100 100),Z1299,Z1299⟩,⟨Z2109,(R Z5768 u100 100),Z2109,Z2109⟩,⟨(R Z2911 u88 88),(R Z6736 u68 68),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z659 79),Z4122,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u79 Z659 79)⟩,⟨Z1480,(R Z5231 u90 90),Z1480,Z1480⟩,⟨Z2245,Z6071,Z2245,Z2245⟩,⟨Z3115,(R Z6846 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4432 u100 100),(R (R Z7551 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5341,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),Z6346,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6985,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3617,(R Z7158 u108 108),(R u1 Z201 1)⟩,⟨Z1110,(R Z4792 u72 72),(R Z7743 u108 108),Z1110⟩,⟨Z2007,(R Z5563 u90 90),Z2007,Z2007⟩,⟨(R u113 Z2745 113),Z6603,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z478,Z3797,(R Z7256 u82 82),Z478⟩,⟨Z1356,(R Z5112 u90 90),Z1356,Z1356⟩,⟨Z2139,Z5839,Z2139,Z2139⟩,⟨Z2961,(R (R Z6757 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z709,(R Z4198 u90 90),(R (R Z7499 u24 24) u88 88),Z709⟩,⟨Z1508,Z5261,Z1508,Z1508⟩,⟨Z2318,Z6130,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R (R Z6876 u68 68) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z948,Z4534,Z7567,Z948⟩,⟨(R Z1815 u100 100),(R Z5374 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),(R (R Z6376 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7020,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R Z7031 u110 110),(R u1 Z4 1)⟩,⟨Z960,(R Z4561 u100 100),Z7585,Z960⟩,⟨Z1822,(R Z5379 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2548 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7166 u108 108),(R u65 Z226 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4803 u72 72) u100 100),Z7751,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2019,(R Z5569 u90 90),Z2019,Z2019⟩,⟨(R Z2775 u62 62),Z6622,(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨Z484,Z3817,(R Z7264 u82 82),Z484⟩,⟨Z1370,Z5135,Z1370,Z1370⟩,⟨Z2144,Z5883,Z2144,Z2144⟩,⟨(R Z2988 u62 62),(R (R Z6763 u68 68) u82 82),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4214 u100 100),(R (R Z7504 u24 24) u88 88),(R Z720 u110 110)⟩,⟨(R Z1525 u62 62),Z5266,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R Z2342 u110 110),Z6147,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u126 Z3210 126),(R Z6883 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R (R Z7068 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z985,Z4654,(R Z7627 u110 110),Z985⟩,⟨Z1838,Z5415,Z1838,Z1838⟩,⟨(R u113 Z2623 113),Z6438,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z290,Z3680,(R Z7195 u82 82),Z290⟩,⟨(R Z1179 u88 88),(R (R Z4864 u72 72) u100 100),(R Z7789 u108 108),(R Z1179 u88 88)⟩,⟨Z2039,Z5641,Z2039,Z2039⟩,⟨(R u127 Z2841 127),(R Z6678 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3860,(R Z7292 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1398,Z5195,Z1398,Z1398⟩,⟨Z2170,(R Z5995 u68 68),Z2170,Z2170⟩,⟨(R u127 Z3045 127),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4294,(R (R Z7520 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5299,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,(R Z6199 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z6910 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7098,(R u65 Z66 65)⟩,⟨Z1051,(R Z4751 u72 72),Z7671,Z1051⟩,⟨(R u38 Z1926 38),Z5492,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2671,Z6522,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z344 79),Z3725,(R Z7215 u82 82),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),Z5066,(R (R Z7843 u108 108) u110 110),(R Z1286 u90 90)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5732,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2888,(R Z6722 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z622 15),(R Z3998 u72 72),Z7381,(R u15 Z622 15)⟩,⟨(R u76 Z1439 76),Z5218,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2214,(R Z6035 u82 82),Z2214,Z2214⟩,⟨Z3091,(R Z6829 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4374 u90 90),(R (R Z7539 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2479,(R Z6279 u110 110),Z2479,Z2479⟩,⟨Z3264,(R (R Z6952 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3578,Z7137,(R Z139 u68 68)⟩,⟨Z1081,(R Z4778 u72 72),(R Z7724 u108 108),Z1081⟩,⟨(R u38 Z1942 38),(R Z5538 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2706 49),Z6566,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R Z7236 u82 82),(R u65 Z440 65)⟩,⟨Z1304,Z5084,Z1304,Z1304⟩,⟨Z2119,(R Z5776 u100 100),Z2119,Z2119⟩,⟨(R u49 Z2926 49),(R Z6746 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z689,Z4146,(R Z7419 u110 110),Z689⟩,⟨Z1494,Z5240,Z1494,Z1494⟩,⟨Z2254,(R Z6083 u108 108),Z2254,Z2254⟩,⟨(R Z3122 u108 108),(R Z6854 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z886,Z4470,(R (R Z7556 u24 24) u88 88),Z886⟩,⟨Z1774,Z5350,Z1774,Z1774⟩,⟨(R u113 Z2530 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R Z6996 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3397,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u1 Z8 1)⟩,⟨Z965,(R Z4568 u100 100),Z7595,Z965⟩,⟨Z1826,Z5392,Z1826,Z1826⟩,⟨(R u113 Z2568 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R Z7173 u82 82),(R u65 Z237 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4816 u72 72) u90 90) u100 100),Z7758,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2027,(R Z5577 u90 90),Z2027,Z2027⟩,⟨(R u126 Z2790 126),(R Z6635 u108 108),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z492,Z3829,(R (R Z7273 u82 82) u108 108),Z492⟩,⟨Z1377,Z5145,Z1377,Z1377⟩,⟨Z2148,(R (R Z5963 u68 68) u82 82),Z2148,Z2148⟩,⟨(R u126 Z2992 126),(R Z6772 u68 68),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4238,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u15 Z726 15)⟩,⟨(R u126 Z1535 126),(R Z5272 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2347,Z6158,Z2347,Z2347⟩,⟨(R u126 Z3218 126),(R Z6896 u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R Z7084 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z996 u24 24),Z4668,Z7633,(R Z996 u24 24)⟩,⟨(R u38 Z1873 38),(R Z5429 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2634 113),(R Z6475 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3686,(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1236,(R Z4879 u72 72),(R Z7798 u108 108),Z1236⟩,⟨(R u38 Z2043 38),Z5658,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2850 127),(R Z6691 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3864,(R (R Z7309 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1405,Z5200,Z1405,Z1405⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6003 u68 68),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u127 Z3056 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4306,(R (R Z7524 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),Z5304,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6207 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6915 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R Z7103 u110 110),Z88⟩,⟨Z1058,(R (R Z4758 u72 72) u100 100),(R Z7683 u110 110),Z1058⟩,⟨(R u38 Z1930 38),(R Z5514 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2684,Z6534,Z2684,Z2684⟩⟩,⟨⟨Z366,Z3732,(R Z7219 u82 82),Z366⟩,⟨Z1292,Z5070,(R Z7848 u108 108),Z1292⟩,⟨Z2084,Z5743,Z2084,Z2084⟩,⟨Z2899,(R Z6728 u68 68),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z645 79),(R Z4018 u72 72),(R (R Z7399 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1452,(R Z5223 u90 90),Z1452,Z1452⟩,⟨(R Z2236 u108 108),(R (R Z6047 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,(R Z6836 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4406 u90 90),(R (R Z7544 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5332 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u108 108),Z6306,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3272 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z160,Z3595,Z7144,Z160⟩,⟨Z1085,(R Z4782 u72 72),Z7732,Z1085⟩,⟨(R u38 Z1946 38),(R (R Z5544 u90 90) u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2731 113),(R Z6582 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3767,(R (R Z7244 u82 82) u110 110),(R u65 Z449 65)⟩,⟨Z1308,Z5095,Z1308,Z1308⟩,⟨Z2131,(R Z5783 u100 100),Z2131,Z2131⟩,⟨(R u113 Z2946 113),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z693,Z4170,(R (R Z7490 u24 24) u88 88),Z693⟩,⟨Z1499,Z5247,Z1499,Z1499⟩,⟨(R Z2264 u12 12),Z6095,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3138 63),(R Z6861 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z917,Z4494,(R (R (R Z7560 u24 24) u88 88) u108 108),Z917⟩,⟨Z1789,Z5358,Z1789,Z1789⟩,⟨(R u113 Z2534 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7005 u110 110),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7045 u82 82),(R u65 Z20 65)⟩,⟨Z970,(R Z4581 u100 100),(R Z7608 u110 110),Z970⟩,⟨Z1830,Z5398,Z1830,Z1830⟩,⟨(R u113 Z2573 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z249,Z3654,(R Z7180 u82 82),Z249⟩,⟨(R Z1153 u24 24),(R (R Z4823 u72 72) u90 90),(R Z7762 u108 108),(R Z1153 u24 24)⟩,⟨(R u38 Z2031 38),(R Z5584 u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2802 u102 102),Z6647,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z510 u90 90),Z3842,(R Z7277 u82 82),(R Z510 u90 90)⟩,⟨Z1388,(R Z5153 u100 100),Z1388,Z1388⟩,⟨Z2152,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2152,Z2152⟩,⟨(R u126 Z3003 126),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u15 Z732 15),Z4254,(R (R Z7512 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u126 Z1542 126),Z5285,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u38 Z2353 38),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u126 (R Z3226 u110 110) 126),(R Z6902 u82 82),(R u126 (R Z3226 u110 110) 126),(R u126 (R Z3226 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R (R Z7088 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4686,Z7642,(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1911,Z5457,Z1911,Z1911⟩,⟨Z2652,Z6490,Z2652,Z2652⟩⟩,⟨⟨(R u15 Z302 15),Z3703,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u15 Z302 15)⟩,⟨Z1254,(R Z4898 u72 72),(R Z7813 u110 110),Z1254⟩,⟨Z2047,(R Z5670 u100 100),Z2047,Z2047⟩,⟨Z2860,Z6703,Z2860,Z2860⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3880,(R (R Z7319 u24 24) u88 88),(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1415 u12 12),Z5204,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2187 u110 110),(R (R Z6014 u68 68) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3063 127),(R (R Z6814 u68 68) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4326,(R (R Z7529 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R Z1631 u24 24),Z5310,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6218 u82 82) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,Z7116,(R u1 Z92 1)⟩,⟨Z1065,(R Z4769 u72 72),(R Z7692 u108 108),Z1065⟩,⟨(R u38 Z1934 38),(R Z5525 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2694 u100 100),Z6544,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z378 u24 24),Z3742,(R Z7224 u82 82),(R Z378 u24 24)⟩,⟨Z1296,Z5075,Z1296,Z1296⟩,⟨Z2105,(R Z5763 u100 100),Z2105,Z2105⟩,⟨(R Z2908 u88 88),(R Z6732 u68 68),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4034 u72 72),(R (R Z7404 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1471,(R Z5228 u90 90),Z1471,Z1471⟩,⟨Z2241,Z6066,Z2241,Z2241⟩,⟨Z3108,(R Z6841 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4422,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1736,(R Z5336 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2518 49),Z6338,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6970,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3614,(R Z7153 u108 108),(R Z166 u12 12)⟩,⟨Z1095,(R Z4788 u72 72),Z7739,Z1095⟩,⟨Z2002,(R (R Z5549 u90 90) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2739 113),Z6591,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z459,Z3774,(R Z7250 u82 82),Z459⟩,⟨Z1341,(R Z5109 u90 90),Z1341,Z1341⟩,⟨Z2136,Z5819,Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z703,Z4190,(R (R (R Z7496 u24 24) u88 88) u108 108),Z703⟩,⟨Z1503,Z5255,Z1503,Z1503⟩,⟨Z2300,Z6111,Z2300,Z2300⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6867 u68 68),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z935,(R Z4514 u100 100),(R (R Z7564 u24 24) u88 88),Z935⟩,⟨(R Z1812 u100 100),Z5368,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7012 u110 110),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7051 u82 82),(R u65 Z24 65)⟩,⟨Z978,Z4634,Z7617,Z978⟩,⟨Z1834,Z5406,Z1834,Z1834⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3668,(R Z7186 u82 82),(R u38 Z262 38)⟩,⟨Z1171,(R (R Z4849 u72 72) u100 100),(R Z7777 u108 108),Z1171⟩,⟨Z2035,Z5606,Z2035,Z2035⟩,⟨(R u63 Z2826 63),Z6663,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3849,(R (R Z7286 u82 82) u108 108),(R u15 Z531 15)⟩,⟨Z1393,Z5183,Z1393,Z1393⟩,⟨Z2156,(R Z5986 u68 68),Z2156,Z2156⟩,⟨Z3018,(R (R (R Z6795 u24 24) u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z741 15),Z4270,(R (R Z7516 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5294,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2361,(R Z6190 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z6906 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R (R Z7093 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1023,Z4698,Z7650,Z1023⟩,⟨(R Z1920 u102 102),Z5481,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,Z6503,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z3710,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u15 Z320 15)⟩,⟨Z1274,Z5060,(R Z7826 u108 108),Z1274⟩,⟨Z2064,(R Z5711 u100 100),Z2064,Z2064⟩,⟨(R Z2883 u24 24),(R (R Z6714 u68 68) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z3982 u72 72),Z7355,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1429,Z5211,Z1429,Z1429⟩,⟨Z2198,(R Z6022 u68 68),Z2198,Z2198⟩,⟨Z3082,(R Z6822 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z762 15),Z4350,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),Z5316,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2475,(R Z6226 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3259 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7127,(R u65 Z127 65)⟩,⟨Z1072,(R Z4773 u72 72),(R Z7714 u110 110),Z1072⟩,⟨(R u38 Z1938 38),(R Z5530 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2698 u100 100),Z6559,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,(R Z7230 u82 82),(R u1 Z415 1)⟩,⟨Z1300,Z5080,Z1300,Z1300⟩,⟨Z2110,(R Z5770 u100 100),Z2110,Z2110⟩,⟨Z2912,(R Z6737 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z660 79),Z4126,(R (R Z7408 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1481,(R Z5232 u90 90),Z1481,Z1481⟩,⟨Z2247,Z6072,Z2247,Z2247⟩,⟨(R Z3118 u108 108),(R Z6847 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4438,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5342 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z6987 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3618,(R Z7159 u110 110),(R u1 Z207 1)⟩,⟨Z1111,(R Z4794 u72 72),(R Z7744 u110 110),Z1111⟩,⟨Z2009,(R Z5564 u90 90),Z2009,Z2009⟩,⟨Z2750,Z6607,Z2750,Z2750⟩⟩,⟨⟨(R Z480 u12 12),Z3799,(R Z7257 u82 82),(R Z480 u12 12)⟩,⟨Z1363,(R Z5113 u90 90),Z1363,Z1363⟩,⟨Z2140,Z5841,Z2140,Z2140⟩,⟨Z2965,(R (R (R Z6759 u68 68) u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z711,(R Z4199 u90 90),(R (R Z7500 u24 24) u88 88),Z711⟩,⟨Z1511,Z5262,Z1511,Z1511⟩,⟨Z2319,Z6131,Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z949,Z4538,Z7576,Z949⟩,⟨Z1817,(R Z5375 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R (R Z7027 u108 108) u110 110),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R Z7032 u110 110),(R u1 Z5 1)⟩,⟨Z961,(R Z4562 u100 100),Z7587,Z961⟩,⟨Z1823,(R Z5380 u100 100),Z1823,Z1823⟩,⟨(R u49 Z2549 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7170,(R u65 Z227 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4806 u72 72),Z7752,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2022,(R Z5570 u90 90),Z2022,Z2022⟩,⟨(R u126 Z2781 126),Z6623,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R Z485 u12 12),Z3823,(R (R Z7267 u82 82) u108 108),(R Z485 u12 12)⟩,⟨Z1371,(R Z5138 u100 100),Z1371,Z1371⟩,⟨Z2145,(R Z5955 u68 68),Z2145,Z2145⟩,⟨Z2989,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z721 u110 110),(R Z4216 u100 100),(R (R Z7505 u24 24) u88 88),(R Z721 u110 110)⟩,⟨Z1528,(R Z5269 u100 100),Z1528,Z1528⟩,⟨(R Z2343 u110 110),(R Z6151 u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u126 Z3212 126),(R Z6884 u82 82),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7080,(R u65 Z30 65)⟩,⟨Z986,Z4658,(R Z7629 u110 110),Z986⟩,⟨Z1839,(R (R Z5421 u90 90) u100 100),Z1839,Z1839⟩,⟨(R u113 Z2624 113),Z6446,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3682,(R (R Z7197 u82 82) u108 108),(R Z294 u72 72)⟩,⟨(R Z1180 u88 88),(R (R Z4865 u72 72) u100 100),(R Z7790 u108 108),(R Z1180 u88 88)⟩,⟨Z2040,Z5648,Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R Z6679 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3861,(R (R Z7293 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1399,Z5196,Z1399,Z1399⟩,⟨Z2171,(R Z5998 u68 68),Z2171,Z2171⟩,⟨(R u127 Z3049 127),(R (R (R (R Z6802 u24 24) u68 68) u88 88) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4298,(R (R Z7521 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5300,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,Z7099,(R u65 Z68 65)⟩,⟨Z1052,(R Z4752 u72 72),Z7672,Z1052⟩,⟨(R u38 Z1927 38),(R Z5509 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2678,Z6523,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z346 79),Z3726,(R Z7216 u82 82),(R u79 Z346 79)⟩,⟨Z1287,Z5067,(R (R Z7845 u108 108) u110 110),Z1287⟩,⟨(R (R Z2081 u72 72) u100 100),Z5736,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2891,(R Z6723 u68 68),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z630 15),(R Z4002 u72 72),(R Z7392 u110 110),(R u15 Z630 15)⟩,⟨(R u76 Z1440 76),Z5219,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2229,Z6042,Z2229,Z2229⟩,⟨Z3092,(R Z6830 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z787 79),(R Z4378 u90 90),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6294 u24 24) u88 88),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3269 63),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z148,Z3582,(R Z7140 u108 108),Z148⟩,⟨Z1082,(R Z4779 u72 72),(R Z7725 u108 108),Z1082⟩,⟨(R u38 Z1943 38),(R Z5539 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2707 49),Z6570,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R Z7237 u82 82),(R u65 Z441 65)⟩,⟨Z1305,Z5085,Z1305,Z1305⟩,⟨Z2121,(R Z5777 u100 100),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z6747 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z690,(R Z4150 u100 100),Z7437,Z690⟩,⟨Z1495,Z5241,Z1495,Z1495⟩,⟨Z2256,(R Z6087 u110 110),Z2256,Z2256⟩,⟨(R Z3123 u108 108),(R Z6855 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z887,(R Z4476 u100 100),(R (R (R (R Z7557 u24 24) u88 88) u108 108) u110 110),Z887⟩,⟨Z1786,Z5352,Z1786,Z1786⟩,⟨(R u113 Z2531 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6997 u110 110),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R Z7040 u82 82),(R u1 Z9 1)⟩,⟨Z966,(R Z4572 u100 100),(R Z7600 u108 108),Z966⟩,⟨Z1827,Z5393,Z1827,Z1827⟩,⟨(R u113 Z2569 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4818 u72 72) u90 90),(R (R Z7759 u108 108) u110 110),Z1129⟩,⟨Z2028,(R Z5579 u90 90),Z2028,Z2028⟩,⟨Z2792,(R Z6638 u110 110),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z496 76),Z3830,(R (R Z7274 u82 82) u110 110),(R u76 Z496 76)⟩,⟨Z1381,(R Z5149 u100 100),Z1381,Z1381⟩,⟨Z2149,(R Z5970 u68 68),Z2149,Z2149⟩,⟨Z2994,(R (R Z6775 u68 68) u110 110),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z727 15),Z4239,(R (R Z7509 u24 24) u88 88),(R u15 Z727 15)⟩,⟨(R u126 Z1536 126),(R Z5273 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2349,Z6159,Z2349,Z2349⟩,⟨(R u126 Z3221 126),Z6898,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R Z7085 u24 24) u88 88),Z35⟩,⟨Z1005,Z4678,Z7636,Z1005⟩,⟨(R u38 Z1874 38),Z5436,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2635 113),(R Z6479 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3688,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z298 u102 102)⟩,⟨Z1238,(R Z4890 u72 72),Z7801,Z1238⟩,⟨(R u38 Z2044 38),Z5659,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2852 127),(R Z6695 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3866,(R (R Z7313 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1407,Z5201,Z1407,Z1407⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6007 u68 68),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u127 Z3057 127),(R Z6808 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4314 u90 90),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),Z5305,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6916 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,Z7104,(R u1 Z89 1)⟩,⟨Z1059,(R Z4761 u72 72),Z7685,Z1059⟩,⟨(R u38 Z1931 38),(R Z5517 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2686,Z6535,Z2686,Z2686⟩⟩,⟨⟨Z375,Z3733,(R Z7220 u82 82),Z375⟩,⟨Z1293,Z5071,Z7852,Z1293⟩,⟨Z2089,Z5747,Z2089,Z2089⟩,⟨Z2902,(R Z6729 u68 68),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z646 79),(R Z4022 u72 72),(R (R Z7400 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1464,(R Z5224 u90 90),Z1464,Z1464⟩,⟨(R Z2237 u108 108),Z6062,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R Z6838 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z794 79),(R Z4410 u90 90),(R (R Z7545 u24 24) u88 88),(R u79 Z794 79)⟩,⟨Z1712,(R Z5333 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2509 49),Z6311,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3598,(R Z7147 u108 108),(R Z163 u12 12)⟩,⟨Z1086,(R (R Z4785 u72 72) u90 90),Z7734,Z1086⟩,⟨(R u38 Z1950 38),(R (R Z5545 u90 90) u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2732 113),(R Z6583 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3769,(R Z7245 u82 82),(R u65 Z450 65)⟩,⟨Z1310,(R Z5103 u90 90),Z1310,Z1310⟩,⟨Z2133,(R Z5784 u100 100),Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z694,Z4174,(R (R Z7491 u24 24) u88 88),Z694⟩,⟨Z1500,(R Z5248 u100 100),Z1500,Z1500⟩,⟨(R Z2266 u12 12),Z6096,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3140 63),(R Z6862 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z922,Z4498,(R (R (R Z7561 u24 24) u88 88) u110 110),Z922⟩,⟨Z1791,Z5359,Z1791,Z1791⟩,⟨(R u113 Z2536 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z7006,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7046 u82 82),(R u65 Z21 65)⟩,⟨Z972,(R Z4582 u100 100),Z7611,Z972⟩,⟨Z1831,Z5399,Z1831,Z1831⟩,⟨(R u113 Z2575 113),Z6406,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3656,(R Z7181 u82 82),(R u38 Z251 38)⟩,⟨(R Z1154 u24 24),(R (R Z4824 u72 72) u90 90),(R Z7764 u110 110),(R Z1154 u24 24)⟩,⟨(R u38 Z2032 38),(R Z5598 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2806,(R Z6655 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3843,(R (R (R Z7283 u82 82) u108 108) u110 110),Z512⟩,⟨Z1389,(R Z5155 u100 100),Z1389,Z1389⟩,⟨Z2153,(R Z5978 u68 68),Z2153,Z2153⟩,⟨Z3005,(R Z6792 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z735 15),(R Z4258 u90 90),(R (R Z7513 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R u126 Z1546 126),Z5288,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2355,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2355,Z2355⟩,⟨(R u126 (R Z3227 u110 110) 126),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u126 (R Z3227 u110 110) 126),(R u126 (R Z3227 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R (R (R Z7090 u24 24) u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4688,Z7643,(R (R Z1020 u68 68) u82 82)⟩,⟨Z1913,(R Z5465 u100 100),Z1913,Z1913⟩,⟨Z2655,Z6494,Z2655,Z2655⟩⟩,⟨⟨(R u15 Z305 15),Z3704,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u15 Z305 15)⟩,⟨Z1256,Z5057,(R (R Z7823 u108 108) u110 110),Z1256⟩,⟨Z2048,Z5694,Z2048,Z2048⟩,⟨Z2871,Z6706,Z2871,Z2871⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3881,Z7340,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u76 Z1426 76),Z5205,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6015 u68 68) u110 110),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3068,(R Z6817 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z758,Z4342,(R (R Z7530 u24 24) u88 88),Z758⟩,⟨(R Z1653 u88 88),(R Z5313 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2454,(R (R Z6219 u82 82) u110 110),Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z6945,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3557,Z7121,(R u1 Z101 1)⟩,⟨Z1069,(R (R Z4770 u72 72) u90 90),Z7694,Z1069⟩,⟨(R u38 Z1935 38),(R Z5526 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2695,(R Z6551 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R Z379 u24 24),Z3747,(R Z7225 u82 82),(R Z379 u24 24)⟩,⟨Z1297,Z5076,Z1297,Z1297⟩,⟨Z2107,(R Z5764 u100 100),Z2107,Z2107⟩,⟨(R Z2909 u88 88),(R Z6733 u68 68),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4038 u72 72),(R (R Z7405 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1478,(R Z5229 u90 90),Z1478,Z1478⟩,⟨Z2243,Z6067,Z2243,Z2243⟩,⟨Z3110,(R (R Z6843 u68 68) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4426,(R (R Z7549 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1758,(R Z5337 u90 90),Z1758,Z1758⟩,⟨(R u49 Z2522 49),Z6339,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6977 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3615,Z7156,(R Z167 u12 12)⟩,⟨Z1096,(R (R Z4789 u72 72) u100 100),Z7740,Z1096⟩,⟨Z2004,(R Z5559 u90 90),Z2004,Z2004⟩,⟨(R u113 Z2743 113),Z6595,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z465,Z3793,(R (R Z7252 u82 82) u108 108),Z465⟩,⟨Z1343,(R Z5110 u90 90),Z1343,Z1343⟩,⟨Z2137,Z5823,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z705,Z4194,(R (R (R Z7497 u24 24) u88 88) u110 110),Z705⟩,⟨Z1505,Z5256,Z1505,Z1505⟩,⟨Z2303,(R (R Z6115 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z6874 u68 68) u108 108) u110 110),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z940,Z4522,(R (R Z7565 u24 24) u88 88),Z940⟩,⟨(R Z1813 u100 100),Z5369,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,(R (R Z6374 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3326,Z7014,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z7052 u82 82),(R u65 Z25 65)⟩,⟨Z979,Z4638,(R Z7619 u110 110),Z979⟩,⟨Z1835,Z5408,Z1835,Z1835⟩,⟨(R u49 Z2610 49),Z6426,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3670,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u38 Z263 38)⟩,⟨Z1174,(R Z4857 u72 72),Z7779,Z1174⟩,⟨Z2036,(R Z5613 u100 100),Z2036,Z2036⟩,⟨(R u127 Z2834 127),Z6666,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3854,(R (R Z7287 u82 82) u110 110),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨Z2157,(R Z5990 u68 68),Z2157,Z2157⟩,⟨(R u63 Z3024 63),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4274 u100 100),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5295,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2363 38),(R Z6194 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3234 63),(R Z6907 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R (R Z7094 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1025,Z4710,Z7659,Z1025⟩,⟨(R Z1922 u102 102),Z5488,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2666,(R Z6514 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z340 79),Z3716,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),Z5061,(R (R Z7833 u108 108) u110 110),(R Z1282 u90 90)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5712 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2884 u24 24),(R Z6715 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z3986 u72 72),Z7369,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5212 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2204,(R Z6023 u68 68),Z2204,Z2204⟩,⟨Z3085,(R (R Z6824 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z766 15),Z4354,(R (R Z7536 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5317 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2476,(R Z6227 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3260 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7131,(R u65 Z128 65)⟩,⟨Z1074,(R (R Z4774 u72 72) u100 100),Z7715,Z1074⟩,⟨(R u38 Z1939 38),(R (R Z5532 u90 90) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2699 u100 100),Z6562,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3759,(R Z7231 u82 82),(R u1 Z426 1)⟩,⟨Z1301,Z5081,Z1301,Z1301⟩,⟨Z2112,(R Z5772 u100 100),Z2112,Z2112⟩,⟨(R u49 Z2917 49),(R Z6741 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z669,Z4130,(R (R Z7409 u24 24) u88 88),Z669⟩,⟨Z1482,(R Z5233 u90 90),Z1482,Z1482⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨Z3119,(R Z6849 u68 68),Z3119,Z3119⟩⟩,⟨⟨Z875,Z4454,(R (R (R Z7553 u24 24) u88 88) u110 110),Z875⟩,⟨(R Z1763 u102 102),Z5344,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2527 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6991,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3619,(R (R Z7163 u108 108) u110 110),(R u1 Z213 1)⟩,⟨Z1112,(R Z4795 u72 72),Z7746,Z1112⟩,⟨Z2010,(R Z5566 u90 90),Z2010,Z2010⟩,⟨Z2753,(R Z6611 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z481 u12 12),Z3800,(R (R Z7260 u82 82) u108 108),(R Z481 u12 12)⟩,⟨Z1364,Z5127,Z1364,Z1364⟩,⟨Z2141,Z5848,Z2141,Z2141⟩,⟨Z2981,(R (R (R Z6760 u68 68) u82 82) u110 110),Z2981,Z2981⟩⟩,⟨⟨Z714,Z4202,(R (R Z7501 u24 24) u88 88),Z714⟩,⟨Z1512,Z5263,Z1512,Z1512⟩,⟨Z2338,Z6135,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6878 u68 68) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z950,Z4542,Z7577,Z950⟩,⟨Z1819,(R Z5376 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2545 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z7028 u108 108),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3393,Z7035,(R u1 Z6 1)⟩,⟨Z962,(R Z4564 u100 100),Z7588,Z962⟩,⟨Z1824,Z5390,Z1824,Z1824⟩,⟨(R u49 Z2550 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7171,(R u65 Z232 65)⟩,⟨(R Z1126 u88 88),(R (R Z4813 u72 72) u90 90),(R Z7754 u108 108),(R Z1126 u88 88)⟩,⟨Z2024,(R Z5573 u90 90),Z2024,Z2024⟩,⟨Z2783,Z6624,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z486 76),Z3826,(R Z7270 u82 82),(R u76 Z486 76)⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨Z2146,(R Z5959 u68 68),Z2146,Z2146⟩,⟨(R Z2990 u62 62),(R Z6767 u68 68),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z722 u110 110),Z4226,(R (R Z7506 u24 24) u88 88),(R Z722 u110 110)⟩,⟨(R u126 Z1530 126),(R Z5270 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2344 u110 110),(R Z6154 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u126 Z3214 126),(R (R Z6887 u24 24) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z7082 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z990,Z4660,Z7631,Z990⟩,⟨Z1840,(R Z5424 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2632 113),Z6455,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3683,(R (R Z7198 u82 82) u110 110),(R (R Z295 u72 72) u102 102)⟩,⟨Z1181,(R (R Z4866 u72 72) u100 100),Z7794,Z1181⟩,⟨(R u38 Z2041 38),(R Z5653 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2847 127),(R Z6683 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3862,(R (R Z7307 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1401,Z5197,Z1401,Z1401⟩,⟨Z2172,(R Z5999 u68 68),Z2172,Z2172⟩,⟨(R u127 Z3050 127),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4300,(R (R Z7522 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5301,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,Z7100,(R u65 Z70 65)⟩,⟨Z1053,(R (R Z4754 u72 72) u90 90),(R Z7679 u108 108),Z1053⟩,⟨(R u38 Z1928 38),(R Z5510 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2680,Z6526,Z2680,Z2680⟩⟩,⟨⟨(R Z349 u72 72),Z3729,(R Z7217 u82 82),(R Z349 u72 72)⟩,⟨Z1289,Z5068,(R Z7846 u108 108),Z1289⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5739,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2896,(R (R Z6726 u68 68) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z633 15),(R Z4006 u72 72),Z7397,(R u15 Z633 15)⟩,⟨(R Z1442 u90 90),Z5220,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2230,Z6043,Z2230,Z2230⟩,⟨Z3093,(R Z6832 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4384 u90 90) u100 100),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5329 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6295 u24 24) u88 88),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3270 63),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z153,Z3589,Z7142,Z153⟩,⟨Z1083,(R Z4780 u72 72),(R Z7726 u108 108),Z1083⟩,⟨(R u38 Z1944 38),(R Z5540 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2719 49),Z6574,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,(R Z7241 u82 82),(R u65 Z446 65)⟩,⟨Z1306,Z5086,Z1306,Z1306⟩,⟨Z2122,(R Z5779 u100 100),Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z691,Z4158,Z7488,Z691⟩,⟨Z1496,Z5243,Z1496,Z1496⟩,⟨Z2259,Z6091,Z2259,Z2259⟩,⟨Z3124,(R (R Z6858 u68 68) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z888,Z4482,(R (R (R Z7558 u24 24) u88 88) u108 108),Z888⟩,⟨Z1787,(R Z5353 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2532 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z7042 u82 82),(R u1 Z18 1)⟩,⟨Z967,(R Z4574 u100 100),(R Z7601 u110 110),Z967⟩,⟨Z1828,Z5394,Z1828,Z1828⟩,⟨(R u113 Z2570 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R Z7176 u82 82),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4819 u72 72) u90 90),(R Z7760 u108 108),Z1141⟩,⟨Z2029,(R Z5581 u90 90),Z2029,Z2029⟩,⟨(R u126 Z2794 126),(R Z6639 u110 110),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u76 Z498 76),Z3831,(R Z7275 u82 82),(R u76 Z498 76)⟩,⟨Z1382,(R Z5151 u100 100),Z1382,Z1382⟩,⟨Z2150,(R Z5971 u68 68),Z2150,Z2150⟩,⟨(R u126 Z2997 126),(R Z6776 u68 68),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4242,(R (R Z7510 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1540,(R Z5274 u100 100),Z1540,Z1540⟩,⟨(R u38 Z2350 38),Z6162,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u126 (R Z3224 u110 110) 126),Z6900,(R u126 (R Z3224 u110 110) 126),(R u126 (R Z3224 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R (R Z7086 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4680,(R Z7638 u108 108),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1879 38),Z5447,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2636 113),Z6482,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3697,(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨Z1239,(R Z4894 u72 72),(R Z7810 u108 108),Z1239⟩,⟨(R u38 Z2045 38),Z5660,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2855,(R Z6698 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z594 76),Z3868,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u76 Z594 76)⟩,⟨Z1409,Z5202,Z1409,Z1409⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6010 u68 68) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u127 Z3061 127),(R Z6809 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u79 Z752 79)⟩,⟨Z1629,Z5307,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6929,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,Z7105,(R u1 Z90 1)⟩,⟨Z1063,(R Z4766 u72 72),Z7687,Z1063⟩,⟨(R u38 Z1932 38),(R Z5521 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2688,Z6539,Z2688,Z2688⟩⟩,⟨⟨(R Z376 u24 24),Z3735,(R (R Z7222 u82 82) u108 108),(R Z376 u24 24)⟩,⟨Z1294,Z5073,Z1294,Z1294⟩,⟨Z2095,Z5748,Z2095,Z2095⟩,⟨Z2906,(R Z6730 u68 68),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z647 79),(R Z4026 u72 72),(R (R Z7401 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1465,(R (R Z5225 u90 90) u100 100),Z1465,Z1465⟩,⟨(R Z2238 u108 108),Z6063,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,(R Z6839 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4414 u90 90),(R (R Z7546 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1723 38),(R Z5334 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2511 49),Z6314,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z6959,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z164,Z3602,Z7150,Z164⟩,⟨Z1093,(R Z4786 u72 72),(R Z7736 u108 108),Z1093⟩,⟨Z1977,(R (R Z5547 u90 90) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2733 113),(R Z6587 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R Z7247 u82 82),(R u65 Z452 65)⟩,⟨Z1311,(R Z5104 u90 90),Z1311,Z1311⟩,⟨Z2134,(R Z5786 u100 100),Z2134,Z2134⟩,⟨(R u113 Z2952 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z695,Z4176,(R (R Z7494 u24 24) u88 88),Z695⟩,⟨Z1501,Z5251,Z1501,Z1501⟩,⟨(R Z2267 u12 12),(R Z6103 u82 82),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z6864 u68 68) u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z925,Z4502,(R (R (R Z7562 u24 24) u88 88) u110 110),Z925⟩,⟨Z1808,(R Z5363 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,Z7009,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R (R Z7048 u82 82) u108 108),(R u65 Z22 65)⟩,⟨Z973,(R Z4584 u100 100),(R Z7613 u108 108),Z973⟩,⟨Z1832,Z5401,Z1832,Z1832⟩,⟨(R Z2593 u82 82),Z6410,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u38 Z256 38),Z3661,(R (R Z7184 u82 82) u110 110),(R u38 Z256 38)⟩,⟨Z1167,(R Z4827 u72 72),(R Z7765 u110 110),Z1167⟩,⟨(R u38 Z2033 38),Z5601,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z2814 63),(R Z6659 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3847,(R (R Z7284 u82 82) u108 108),(R u15 Z524 15)⟩,⟨Z1390,Z5166,Z1390,Z1390⟩,⟨Z2154,(R Z5979 u68 68),Z2154,Z2154⟩,⟨(R u126 Z3008 126),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u15 Z738 15),Z4262,(R (R Z7514 u24 24) u88 88),(R u15 Z738 15)⟩,⟨(R Z1547 u90 90),Z5289,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u38 Z2357 38),(R Z6182 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u126 (R Z3228 u110 110) 126),(R Z6904 u82 82),(R u126 (R Z3228 u110 110) 126),(R u126 (R Z3228 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R (R (R Z7091 u24 24) u88 88) u110 110),(R u1 Z40 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4694,Z7645,(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1918 u102 102),(R Z5466 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2661,Z6495,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1259,Z5058,(R Z7824 u108 108),Z1259⟩,⟨Z2049,(R Z5709 u100 100),Z2049,Z2049⟩,⟨Z2880,Z6710,Z2880,Z2880⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3885,Z7346,(R (R u76 Z614 76) u108 108)⟩,⟨Z1427,Z5206,Z1427,Z1427⟩,⟨Z2189,(R Z6018 u68 68),Z2189,Z2189⟩,⟨Z3071,(R Z6819 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z760 15),Z4343,(R (R Z7532 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),Z5314,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2465,(R Z6222 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3256 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R Z7123 u108 108),(R u1 Z104 1)⟩,⟨Z1070,(R Z4771 u72 72),Z7698,Z1070⟩,⟨(R u38 Z1936 38),(R Z5528 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2696 u100 100),(R Z6555 u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z406,Z3749,(R Z7226 u82 82),Z406⟩,⟨Z1298,Z5077,Z1298,Z1298⟩,⟨Z2108,(R Z5766 u100 100),Z2108,Z2108⟩,⟨(R Z2910 u88 88),(R Z6735 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4042 u72 72),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u79 Z658 79)⟩,⟨Z1479,(R Z5230 u90 90),Z1479,Z1479⟩,⟨Z2244,Z6070,Z2244,Z2244⟩,⟨Z3112,(R Z6845 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4430 u100 100),(R (R Z7550 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5338 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6342,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6981,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3616,Z7157,(R u1 Z200 1)⟩,⟨(R Z1102 u24 24),(R Z4791 u72 72),Z7741,(R Z1102 u24 24)⟩,⟨Z2006,(R Z5562 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2744 113),Z6598,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z476,Z3794,(R Z7255 u82 82),Z476⟩,⟨Z1355,(R Z5111 u90 90),Z1355,Z1355⟩,⟨Z2138,Z5824,Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z708,(R Z4197 u90 90),(R (R Z7498 u24 24) u88 88),Z708⟩,⟨Z1506,(R Z5258 u100 100),Z1506,Z1506⟩,⟨Z2304,Z6119,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R (R Z6875 u68 68) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z941,Z4530,(R (R Z7566 u24 24) u88 88),Z941⟩,⟨(R Z1814 u100 100),Z5371,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7017 u108 108),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R (R Z7054 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z980,Z4650,(R (R Z7623 u108 108) u110 110),Z980⟩,⟨Z1836,Z5412,Z1836,Z1836⟩,⟨(R u113 Z2621 113),(R Z6430 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3672,(R Z7190 u82 82),(R u38 Z267 38)⟩,⟨(R Z1176 u88 88),(R (R Z4860 u72 72) u100 100),(R (R Z7787 u108 108) u110 110),(R Z1176 u88 88)⟩,⟨Z2037,(R Z5615 u100 100),Z2037,Z2037⟩,⟨(R u127 Z2837 127),Z6667,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3858,(R (R Z7289 u82 82) u110 110),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1395,Z5193,Z1395,Z1395⟩,⟨Z2158,(R Z5991 u68 68),Z2158,Z2158⟩,⟨(R u63 Z3025 63),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4282,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5296,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2366 38),(R Z6195 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3235 63),(R Z6908 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7095,(R u1 Z44 1)⟩,⟨Z1046,Z4714,(R Z7669 u110 110),Z1046⟩,⟨Z1923,Z5490,Z1923,Z1923⟩,⟨Z2667,(R Z6518 u110 110),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z341 79),Z3719,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),Z5062,(R Z7836 u108 108),(R Z1283 u90 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5713 u100 100),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2885 u24 24),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z618,(R Z3990 u72 72),Z7376,Z618⟩,⟨(R u76 Z1437 76),Z5215,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2210,(R Z6026 u68 68),Z2210,Z2210⟩,⟨Z3086,(R Z6826 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z767 15),Z4358,(R (R Z7537 u24 24) u88 88),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5320,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2477,(R Z6230 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R Z7132 u108 108),(R u65 Z129 65)⟩,⟨Z1075,(R Z4776 u72 72),Z7717,Z1075⟩,⟨(R u38 Z1940 38),(R Z5535 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2700,Z6563,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R (R Z7234 u82 82) u110 110),(R u65 Z434 65)⟩,⟨Z1302,Z5082,Z1302,Z1302⟩,⟨Z2115,(R Z5774 u100 100),Z2115,Z2115⟩,⟨(R u49 Z2920 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z671,(R Z4134 u90 90),(R (R Z7410 u24 24) u88 88),Z671⟩,⟨Z1491,Z5236,Z1491,Z1491⟩,⟨Z2250,Z6075,Z2250,Z2250⟩,⟨(R Z3120 u108 108),(R (R Z6851 u68 68) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z878,Z4458,(R (R Z7554 u24 24) u88 88),Z878⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z6993,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3620,(R Z7164 u108 108),(R u65 Z221 65)⟩,⟨Z1122,(R Z4796 u72 72),(R Z7749 u108 108),Z1122⟩,⟨Z2015,(R Z5567 u90 90),Z2015,Z2015⟩,⟨(R u38 Z2756 38),(R Z6615 u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z482 u12 12),Z3810,(R Z7262 u82 82),(R Z482 u12 12)⟩,⟨Z1366,(R Z5128 u100 100),Z1366,Z1366⟩,⟨Z2142,Z5853,Z2142,Z2142⟩,⟨(R Z2986 u62 62),(R (R Z6761 u68 68) u82 82),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z718,Z4206,(R (R Z7502 u24 24) u88 88),Z718⟩,⟨Z1514,Z5264,Z1514,Z1514⟩,⟨Z2339,Z6139,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z6881 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z951,Z4546,Z7581,Z951⟩,⟨Z1820,(R Z5377 u100 100),Z1820,Z1820⟩,⟨(R u49 Z2546 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7029 u108 108),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34957 ok34957)

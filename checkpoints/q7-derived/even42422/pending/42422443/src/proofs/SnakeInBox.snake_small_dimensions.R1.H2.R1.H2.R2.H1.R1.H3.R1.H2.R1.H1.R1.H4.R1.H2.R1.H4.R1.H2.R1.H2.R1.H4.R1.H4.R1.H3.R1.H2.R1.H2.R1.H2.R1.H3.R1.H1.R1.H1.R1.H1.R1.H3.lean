import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30133 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 864770298930003984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 909832137485139980) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 134154915053656) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622097) (lf 138548935098396) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 120959097602096) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 891803990382542886) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 1134999476013858856) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 117660629778496) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1099008064269221996) (lf 778331) (lf 778331)) (node (lf 9445872513900345131196) (lf 108857020432440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615939724) (lf 1008919577168183374) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940565910645915652) (lf 8265105228598277226574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 12616958000) (lf 15369543845) (lf 15369543845)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 8855446040869469945872) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965201) (lf 891817739512496148) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184944) (lf 990873288056373268) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892722831) (lf 13087408144) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 100066832859176) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 115455096930360) (lf 6510288921) (lf 6510288921)) (node (lf 16443580633) (lf 120952453529648) (lf 16443580633) (lf 16443580633))) (node (node (lf 48932092846101) (lf 1335380) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010609527555859234970) (lf 123159664394326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942040) (lf 90169885884436) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105583) (lf 1062977062656868408) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1080983770423492698) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 8855446079352376918102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 13153894456) (lf 7584161833) (lf 7584161833)) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 15033171992) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 860290893927120932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 7748524305053594992660) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 113262784528408) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443220133) (lf 8855301938875533361192) (lf 16443220133) (lf 16443220133)) (node (lf 9224371956933029675210) (lf 945863680263340100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1098986069003108400) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 878307492130979886) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 7084387493895012302902) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 8560181070686570725444) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830169) (lf 8043483056850111528976) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 11946156082) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 120958896275516) (lf 16040943819) (lf 16040943819)) (lf 3457327))) (node (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 981902372551442456) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610133) (lf 945860936517435434) (lf 64327403610133) (lf 64327403610133)) (node (lf 1675407238955417700) (lf 882795691481890852) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861204) (lf 134153237332048) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245805) (lf 1098999263142838320) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288176160) (lf 927847081992372288) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258149) (lf 93469628776486) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1098987168514834502) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 9664364560) (lf 1368227) (lf 1368227)) (node (lf 15906463885) (lf 14764728412) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 129755660517446) (lf 16175177963) (lf 16175177963)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 7896134284241535614992) (lf 100616656707719) (lf 100616656707719)) (node (lf 999912930287337614) (lf 990896930777956364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 76969572433932) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62126769446953) (lf 8265006121918684200988) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 105015306289202) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 846770192460939306) (lf 2023639) (lf 2023639))) (node (node (lf 1677910023) (lf 13087653934) (lf 1677910023) (lf 1677910023)) (node (lf 94902964506261946789871642) (lf 138551351017536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 97865930522636) (lf 1827035) (lf 1827035)) (node (lf 9445872510601273245884) (lf 115454224498744) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270351) (lf 1135020368882270286) (lf 270351) (lf 270351)) (node (lf 5839118407) (lf 9298140911126400680014) (lf 5839118407) (lf 5839118407)) (node (lf 7047274535) (lf 655408) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 864776894657298456) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222141603906) (lf 945837291984273428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279994892218925104) (lf 945837291111645204) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 13892706439) (lf 13892706439)) (node (lf 16308920467) (lf 11274977320) (lf 16308920467) (lf 16308920467)) (node (lf 51133398278219) (lf 134153237332024) (lf 51133398278219) (lf 51133398278219)) (node (lf 140753999134936) (lf 103359462211632) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10330573028833030774804) (lf 14362894422) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9224227823600260169882) (lf 138553095848026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 97866467393556) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056431) (lf 945859281344397372) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 1135030262339436640) (lf 1826971) (lf 1826971)) (node (lf 7047012421) (lf 9298240000213807661152) (lf 7047012421) (lf 7047012421)) (node (lf 16175145189) (lf 14093533240) (lf 16175145189) (lf 16175145189)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 1135002771930857496) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 105014366961700) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547))) (node (node (lf 10738606220) (lf 123156241842200) (lf 10738606220) (lf 10738606220)) (node (lf 134153036513444) (lf 8855446054063609479208) (lf 134153036513444) (lf 134153036513444)) (node (lf 9224371956382669815962) (lf 1044942878508122180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1044946171204288560) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 981891932828155950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 9298023804341949300790) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 11006312484) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1098986069003206724) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813393) (lf 6420223621556246741008) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 13154115652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 108864805060676) (lf 15772246187) (lf 15772246187)) (lf 3309873))) (node (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 92369446043676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 1044928579018416170) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955302996) (lf 7969840206738331500580) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 119858981978166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103322218715) (lf 990907373118521426) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 882808885621522488) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 981886984287633466) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151776) (lf 8855365002464456196160) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 107763280150566) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 990910671452045392) (lf 3178765) (lf 3178765))) (node (node (lf 1315073083908046852) (lf 131951059927056) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15906611341) (lf 16375513183) (lf 15906611341) (lf 15906611341)) (node (lf 16980517101) (lf 14093533264) (lf 16980517101) (lf 16980517101)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 981863889644453904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223439) (lf 860277698713649172) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 7748371182666264117268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (node (lf 11216124835161333678120) (lf 8265069172313467502620) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5973401685) (lf 972875382422962226) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 93463857528874) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 123159127523406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555800657) (lf 108861046964236) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056863) (lf 134148203872312) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 123158389325908) (lf 778267) (lf 778267)) (node (lf 5839052807) (lf 981902372551442516) (lf 5839052807) (lf 5839052807)) (node (lf 15638257863) (lf 15570108464) (lf 15638257863) (lf 15638257863)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 11677319192) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361377491) (lf 990873288258060308) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 7969840197942238478356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398541) (lf 1080953530431176720) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 131952670539816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 945859282216828988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1062952873400696880) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 7084369475098456277038) (lf 68723570860061) (lf 68723570860061)) (node (lf 827459) (lf 108861583835156) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 1098981670956695612) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 9663873040) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973352517) (lf 9396019212) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 15838576696) (lf 1925227) (lf 1925227)) (lf 3162407))) (node (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 963883575726948376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158341) (lf 1044940127917113380) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 8117513229723985657876) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 13087506460) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1098986074036666436) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 127550328799280) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 1080963973643927606) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 111061680865316) (lf 1925283) (lf 1925283)) (node (lf 2105569) (lf 8117540277710028996676) (lf 2105569) (lf 2105569))) (node (node (lf 15100813457) (lf 756683907872915472) (lf 15100813457) (lf 15100813457)) (node (lf 13893197963) (lf 13556768842) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 118760409858116) (lf 68727060930661) (lf 68727060930661)) (lf 3309875))) (node (node (node (lf 9887580933094851559428) (lf 3539313) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 102265050841116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 12818251824) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1044925280483409956) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190509587) (lf 11275624488) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 990910678095855704) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 1098981670956531768) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719763613) (lf 927848738507571264) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 8265123235300205346880) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 11408900138) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 1099005860212703312) (lf 3326221) (lf 3326221))) (node (node (lf 1315106069256880132) (lf 8264925050528321617936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137682572) (lf 105012756086796) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211047) (lf 15838576720) (lf 7584211047) (lf 7584211047)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 8043744265628499492880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412305) (lf 105013293023252) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 882786895388868628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 123158389325859) (lf 5301985295) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 8265123215508996046876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973401625) (lf 105015977410616) (lf 5973401625) (lf 5973401625)) (node (lf 16577896665) (lf 103358120001584) (lf 16577896665) (lf 16577896665))) (node (node (lf 14429905047) (lf 13087801408) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 15033172052) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 118756651761676) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 1044953867785797688) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 1008923977362178134) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 1080987063388209236) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 107764085456946) (lf 16577781959) (lf 16577781959)) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 127554691580068) (lf 13825064984) (lf 127554691580068) (lf 127554691580068)) (node (lf 1089990970954113218) (lf 860280998322323492) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663525096) (lf 7969876226739257507860) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82209907429036952849072140) (lf 1335320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12013838485) (lf 8855220874082240544808) (lf 12013838485) (lf 12013838485)) (node (lf 121510733439131) (lf 1098983325056270396) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 945863679390810160) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 16912769148) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 9297996778346138517550) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 118757188632596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 8707908141265799938108) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 4362346525) (lf 4362346525)) (node (lf 1477229061658427460) (lf 12819152934) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16040960235) (lf 111063291478076) (lf 16040960235) (lf 16040960235)) (lf 3309867))) (node (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 119852807913496) (lf 1433647) (lf 1433647)) (node (lf 64327672078421) (lf 860285396771553322) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 9003001981259928535060) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 123156980039726) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057749) (lf 972888576562495562) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 1098993765584617520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 120957285662756) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 9003056050843736145988) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 14093639762) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868458) (lf 13288210502) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211577))) (node (node (node (lf 1206980094371930116) (lf 3309941) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 107758515421232) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 91263223595046) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 878301994170105896) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 1044956066809110620) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 972885277557686328) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730829) (lf 113262784577614) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 981897974504915022) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 107763548586026) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 9003002015344788996178) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 819734302656217104) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 882810539720867852) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 134154512400466) (lf 7449731119) (lf 7449731119)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 8265006115321614434320) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717199) (lf 945860934504169484) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 134155183489116) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 3219847) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446959) (lf 9297942725255005323292) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 127556167467056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 91264834273318) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 11677319203) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 119859653066816) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 81373255860236) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 1044943972181000248) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 1008919579315667022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543813) (lf 8855401038958056620110) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041038983332) (lf 13153894448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 9298167898639304491024) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192721) (lf 909832138022010900) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225344864161882050265136) (lf 1098959680723877908) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11745222795) (lf 878297594512916496) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 102265856147496) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 120959097602104) (lf 15101272279) (lf 15101272279)) (node (lf 17248887001) (lf 127550328602672) (lf 17248887001) (lf 17248887001))) (node (node (lf 10330573015638421454868) (lf 688195) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 91269397528596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105567) (lf 1099008059235991608) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 9298167937122211463254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 13288128568) (lf 16175145191) (lf 16175145191)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 16107044888) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133264076883) (lf 882810541331480612) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 7969885233938512265236) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731948684) (lf 13086916632) (lf 9731948684) (lf 9731948684)) (node (lf 16443220117) (lf 8265069178910537269288) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 972885284470063172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 108857020432432) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 927848737299611694) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 9297996782744185028662) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 91270471270436) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 9002902928456405270596) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 8264843985735028801552) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 1564728) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 127555966140476) (lf 16040943787) (lf 16040943787)) (lf 3506479))) (node (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1008926169741606936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045637) (lf 972870984376451114) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675407238955417684) (lf 90165322580004) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 113261912113206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406669852) (lf 972892981051457618) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245757) (lf 1099008059235991600) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 864793393975787578) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268019740704) (lf 7896134310629814681664) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 11140464678) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8560262136579375169606) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 117657408552976) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 15570821224) (lf 15906611397) (lf 15906611397)) (node (lf 16980484331) (lf 134153707094086) (lf 16980484331) (lf 16980484331)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 8265069165716397735952) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998050958) (lf 1044912086343999500) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 76971183046668) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 927827290783072284) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798001593970114710) (lf 860290894866645042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 93463857463338) (lf 2023607) (lf 2023607))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 13825114190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 9395699724) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 118753162035256) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 117660831105108) (lf 778273) (lf 778273)) (node (lf 6912860231) (lf 8855446074954330406990) (lf 6912860231) (lf 6912860231)) (node (lf 6912794663) (lf 14093533232) (lf 6912794663) (lf 6912794663)) (lf 3473689))) (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 1008892084880637976) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438002440724053245970) (lf 972882532805312532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 972858889278521364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 117659019165736) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 882810542942093372) (lf 67626072694859) (lf 67626072694859)) (node (lf 135256306680024) (lf 972880879511109680) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1269787) (lf 14631067738) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 9932570644) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 990895278289190972) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 5973352519) (lf 107764958093380) (lf 5973352519) (lf 5973352519)) (node (lf 15638241449) (lf 14496235576) (lf 15638241449) (lf 15638241449)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 100061195714584) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 945860936114782244) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 945837291111841812) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 756694358065217564) (lf 1204243) (lf 1204243)) (node (lf 134153036513428) (lf 100067235512366) (lf 134153036513428) (lf 134153036513428)) (node (lf 1810525) (lf 1044942872669577284) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 115454224498736) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 7896134305132256542774) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 103365099356196) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 7969939303522319876164) (lf 17249050849) (lf 17249050849))) (node (node (lf 12953329821) (lf 6715371526736136437776) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 13289119814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 111063828348996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162419))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 1062954526829281322) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 7748515306650433257508) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890977949) (lf 1044950569250971730) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 945859281344233528) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 1008908582051905594) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441922720) (lf 963875879145603136) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564517) (lf 108862791794726) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 1044953867785797712) (lf 3244301) (lf 3244301))) (node (node (lf 1315106069458231330) (lf 138548129792016) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 129757137682628) (lf 860268902083624972) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980484325) (lf 14496235600) (lf 16980484325) (lf 16980484325)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 1008885487811330064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965263) (lf 860280997248581652) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913457) (lf 7969732111551181389844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 11216124835161333628944) (lf 8855364982673246896156) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 48934106603545) (lf 990896933328093234) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 97860293378096) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 12885426211) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 131955220676686) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537232) (lf 111060070252556) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007735) (lf 972892974139195448) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 138551552344148) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 1008923970718318676) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 15838576688) (lf 15638257831) (lf 15638257831)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 11342758052) (lf 12214255640) (lf 11342758052) (lf 11342758052)) (node (lf 120410953375891) (lf 1044940126843371540) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124990184) (lf 8707709960891962720276) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035244966473436872716) (lf 1080971122617221136) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12685041829) (lf 138549740404776) (lf 12685041829) (lf 12685041829)) (node (lf 104576584825608357357895706) (lf 990896933999181884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 1098981670956531760) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 16107462768) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 819750795330633774) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 111060607123476) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8707809062073997606972) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 864770297587499024) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 12819005460) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 16375513144) (lf 7315742795) (lf 7315742795)) (lf 3211559))) (node (node (node (lf 5033271307) (lf 3228003) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 981897974504865816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 1062954526426628132) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 9002956945263654748180) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 5570256915) (lf 5570256915)) (node (lf 31339772796967) (lf 11677630510) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 972886377539240006) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 129749620490288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 878304194132918326) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 8265123229802647207990) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 11006509092) (lf 1990851) (lf 1990851)) (node (lf 2105537) (lf 8560262135479863541828) (lf 2105537) (lf 2105537))) (node (node (lf 15101075617) (lf 8264898028930557345808) (lf 15101075617) (lf 15101075617)) (node (lf 15772377291) (lf 1564752) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 127556503011396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567))) (node (node (node (lf 1206973497100812292) (lf 3178869) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 105563585773596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 6375800880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072821) (lf 9002956954059747770404) (lf 2072821) (lf 2072821))) (node (node (lf 15944596496389) (lf 11274838056) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558569) (lf 113262180548666) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 1044953867785855064) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 891820483057057848) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 8855446067257749012544) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 97867943788586) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 1099008059235991632) (lf 3375377) (lf 3375377))) (node (node (lf 11342749829) (lf 8855220860888101011472) (lf 11342749829) (lf 11342749829)) (node (lf 1062970471896088716) (lf 860285394758287372) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584211023) (lf 16375513168) (lf 7584211023) (lf 7584211023)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8265105194513416765456) (lf 1384489) (lf 1384489)) (node (lf 62127843434513) (lf 860290892853379092) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 81369229557780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 8855446047466539712540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 107764957872184) (lf 6510288981) (lf 6510288981)) (node (lf 16577798361) (lf 107756703383600) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870385950048390) (lf 13825761358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 16107044948) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471083827036192) (lf 120955675049996) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 115457138689183988937637950) (lf 1098997064119550008) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 8265123247394833252438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781927) (lf 108863597101106) (lf 16577781927) (lf 16577781927)) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (node (lf 15570641062) (lf 688152) (lf 15570641062) (lf 15570641062)) (node (lf 981902380672499858) (lf 105014366699556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1990771) (lf 8117450179329202356244) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090458612408334) (lf 548888) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16443138213) (lf 7084369471799921393704) (lf 16443138213) (lf 16443138213)) (node (lf 138003542139083) (lf 891820484734795844) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 972885277557686320) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 8855301942174068244526) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 120956211920916) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 9003074060844199149628) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 85771570872336) (lf 6509830173) (lf 6509830173)) (node (lf 1477237858288320580) (lf 11140849702) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16846266603) (lf 12617121852) (lf 16846266603) (lf 16846266603)) (lf 3326251))) (node (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 123151745450008) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133264076821) (lf 105014769418282) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415253) (lf 6936723459416915230756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 131953073193006) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332555767837) (lf 990902981514461258) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 990910671452045360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222010417) (lf 8265069188806141919290) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 945864778902536262) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 14497079384) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441399517284) (lf 115462009143366) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277113))) (node (node (node (lf 86321394720907) (lf 3342709) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622121) (lf 119857237147676) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415315) (lf 111063492804656) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 846767993437683750) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981044251920580612) (lf 864783498371137576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405158271937331240) (lf 138550948364346) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1135030266232520860) (lf 1062970471157170268) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 990899676335603768) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6936696433977169445004) (lf 963883580894396494) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 1008919572671791182) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 11409162282) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 9003002018643323879512) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 8264961079325340647440) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 882782499154460684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 120960775323736) (lf 16175194347) (lf 16175194347)) (lf 3293509))))) (node (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 8855301925681393827856) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532684431) (lf 972882532268441612) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 129757942218856) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 3375485) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688721) (lf 8264979100320919928860) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191327264458147414166) (lf 129755190755376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023667) (lf 990883183661285414) (lf 2023667) (lf 2023667))) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 123158187999296) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 90169349013516) (lf 778319) (lf 778319)) (node (lf 9445872513899808129212) (lf 1062958370958917688) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615890572) (lf 1080977171206242382) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357547602052) (lf 9298122896727891165262) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 13288128560) (lf 1892455) (lf 1892455)) (lf 3375385))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 9298239956233342550032) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 105013293219860) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 882786895388934164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 105564391079976) (lf 12550824083) (lf 12550824083)) (node (lf 15034163414) (lf 120952655151160) (lf 15034163414) (lf 15034163414)) (node (lf 1153056760913527000) (lf 129749620293680) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 84628054252200188107210772) (lf 1597524) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 93468420816916) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105535) (lf 882808886426894396) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 1269903) (lf 1269903)) (node (lf 5436399685) (lf 8855446081551400173658) (lf 5436399685) (lf 5436399685)) (node (lf 132506789404841) (lf 13556596792) (lf 132506789404841) (lf 132506789404841)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 16912449560) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369477) (lf 891817740586237988) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 8117459186528457113620) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 117658683621400) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443023509) (lf 8855364989270316662824) (lf 16443023509) (lf 16443023509)) (node (lf 9224371956933029675162) (lf 972885278027612228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1044943972181000240) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 107214061338670) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 864791189650931766) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 11006246948) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 972885277557784644) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830161) (lf 9297861653864642740240) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 12819333180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 129754989428796) (lf 16846250187) (lf 16846250187)) (lf 3522863))) (node (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1080983764853276696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995510293) (lf 990896932791222314) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675403390463279188) (lf 1044925280483147812) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 12214501430) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441811996) (lf 972892974609006674) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 882803388063350834) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 102265520816186) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304800) (lf 8043708263219759530048) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693637) (lf 11140530214) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9003056051943247773766) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 119856431841296) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 15570108511) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 120959835799626) (lf 139104396091621) (lf 139104396091621)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 8855364976076177129488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1062954524816015372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 1044912086343614476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 3359103) (lf 1140973579) (lf 1140973579)) (node (lf 62126769446929) (lf 7896134290838605381660) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 882810542271004722) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 846770192461004842) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 13087719478) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 117661569302606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 103363488743436) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 127550328799288) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 119859854393428) (lf 221207) (lf 221207)) (node (lf 5302181895) (lf 9298167932724164952142) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 14496235568) (lf 16040927463) (lf 16040927463)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 11274616856) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 972858889748545556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 1062930883168108564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 107212048072720) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 119858042454056) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961290) (lf 882808887433527356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753999036632) (lf 990895278289027120) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1946378259) (lf 14631329882) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 138553498501216) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 103364025614356) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 1044938474622943292) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 702640708586242064) (lf 1564823) (lf 1564823)) (node (lf 7047094343) (lf 115461539487826) (lf 7047094343) (lf 7047094343)) (node (lf 16175145129) (lf 14764703800) (lf 16175145129) (lf 16175145129)) (lf 3309861))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 1008911876090232856) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045651) (lf 972882533879054372) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 1098959680724140052) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 10469269532) (lf 1812111379) (lf 1812111379)) (node (lf 134152365310100) (lf 102266258800686) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555817045) (lf 1062957277017636932) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 118753162035248) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 1080971124630487086) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 8265069186607118663734) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 107763145932836) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 8117513256112264724548) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813469) (lf 7084306408210998558736) (lf 15100813469) (lf 15100813469)) (node (lf 14698537163) (lf 13288333382) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 13153992772) (lf 1941613) (lf 1941613)) (lf 3195187))) (node (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632852) (lf 1098983323848310826) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007283) (lf 9002893903664964468772) (lf 2007283) (lf 2007283))) (node (node (lf 15944596496403) (lf 1135014318951071772) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161174) (lf 131953610063926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 1062964968028889170) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 990895278289027128) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682645) (lf 1080966176089964602) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 1080969471202066496) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 118758396592166) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 1062970465587003472) (lf 3260685) (lf 3260685))) (node (node (lf 10773348921001831055364) (lf 6715398548333900709904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120959836651660) (lf 860277698176778252) (lf 120959836651660) (lf 120959836651660)) (node (lf 1135039063399416036) (lf 14764703824) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1080943082922999824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 105013292957716) (lf 5436465169) (lf 5436465169)) (node (lf 70926084186217) (lf 9002749779680795328532) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 1080949679992766492) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1044932977064927282) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 846774590507466800) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 138552290541646) (lf 138001394393267) (lf 138001394393267)) (node (lf 106389051217826615441096736) (lf 9395896332) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007727) (lf 990907372917112888) (lf 1007727) (lf 1007727))) (node (node (lf 516119) (lf 981902379597906006) (lf 516119) (lf 516119)) (node (lf 127008023109831) (lf 1008926169741606996) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 16375513136) (lf 16040911047) (lf 16040911047)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580068) (lf 12482723864) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605092909203) (lf 1044916484390510612) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 7305793440084505690132) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389081661512728588) (lf 1135014318145765392) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685041813) (lf 6715398561528040243240) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439179) (lf 1044940129527726140) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 891820483057057840) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 16107044931) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 8264961095818015064110) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 9932767252) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 9002983988851651575868) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 79170474541072) (lf 2214830105) (lf 2214830105)) (node (lf 7047159877) (lf 9932890132) (lf 7047159877) (lf 7047159877)) (node (lf 7315742763) (lf 107764756545596) (lf 7315742763) (lf 7315742763)) (lf 3162411))) (node (node (node (lf 5033385995) (lf 3260771) (lf 5033385995) (lf 5033385995)) (node (lf 1053944578863022218) (lf 1008919572671741976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158293) (lf 1098983323445657636) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 8117540251321749930004) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796951) (lf 117659421818926) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398294557) (lf 990900776048754758) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 134148203872304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 864791194952532022) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 8855419040162426601526) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 115459727441956) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 9002983993249698086980) (lf 17248952545) (lf 17248952545))) (node (node (lf 1008911880453062800) (lf 8855193839290336739344) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 778320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 129755526299716) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506487))) (node (node (node (lf 1206980094371930122) (lf 3228021) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 113260167282716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 105015977410608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 9002983975657512042532) (lf 2007269) (lf 2007269))) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 12482936890) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 1098997064119550015) (lf 15101304989) (lf 15101304989)) (node (lf 141304224522429) (lf 107757508788280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572181645) (lf 1080971125838446656) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 11408965674) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 8117540285406610391122) (lf 3440913) (lf 3440913))) (node (node (lf 15369314469) (lf 9297942718657935556624) (lf 15369314469) (lf 15369314469)) (node (lf 129757137633420) (lf 105012756152332) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584210991) (lf 118761349382226) (lf 7584210991) (lf 7584210991)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3293523) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 8265123208911926280208) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 882810540257738772) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 945837291111579668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 878294295977984016) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 9298167905236374257692) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287332377) (lf 12818448440) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248985321) (lf 5369167920) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759301653) (lf 13826023502) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260109995) (lf 16912449620) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345474265) (lf 127552744914956) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105595) (lf 1062970465587003448) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1008926174237950042) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 8855419057754612645974) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15503777959) (lf 134152364916786) (lf 15503777959) (lf 15503777959)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (node (lf 15570641060) (lf 14362001432) (lf 15570641060) (lf 15570641060)) (node (lf 1089988771729391762) (lf 860285396368900132) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255348851) (lf 9002893894868871446548) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389090458612408332) (lf 1597464) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16443138197) (lf 8264961092519480180776) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 107764957970500) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 990899676335603760) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 878301994572759086) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 8265069182209072152622) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 891820483728162884) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797329) (lf 7084252365015470014480) (lf 2214797329) (lf 2214797329)) (node (lf 1477237858288402502) (lf 12819185706) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 15906726091) (lf 115461338054716) (lf 15906726091) (lf 15906726091)) (lf 3359023))) (node (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060971) (lf 131948912214040) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327403610181) (lf 860290894329774122) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300565) (lf 747687703466000420) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161191059) (lf 89620667334684) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 138550143057966) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 1044946171204460618) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 1098997064119550000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 1008913531129298998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241712) (lf 8855446063959214129210) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 129753378816036) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 972886377069412422) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 14496292952) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441600868452) (lf 118760544075846) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359035))) (node (node (node (lf 9731940491) (lf 3252619) (lf 9731940491) (lf 9731940491)) (node (lf 26941189333009) (lf 123155772080156) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804250415303) (lf 12818448432) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 91264834207782) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981046450943836164) (lf 927848736896958504) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405154423445192728) (lf 113262583201856) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1826911) (lf 1098999268176199772) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 1044942872669356088) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117288054694580748428) (lf 963883583041880142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1080977167783460942) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 11945787440) (lf 16443547845) (lf 16443547845)) (lf 3178773)) (node (node (lf 56628540137479) (lf 8855256889685120040976) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644900102929432590) (lf 891817738975625228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 127557845188696) (lf 16175194343) (lf 16175194343)) (lf 3342661))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 927820693713305616) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998051014) (lf 972854491702034444) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 134156257230956) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3391869) (lf 10537246853) (lf 10537246853)) (node (lf 35737416572945) (lf 864776895999770652) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571222) (lf 134153237332016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023655) (lf 1044926379995037734) (lf 2023655) (lf 2023655))) (node (node (lf 1677910035) (lf 11677491246) (lf 1677910035) (lf 1677910035)) (node (lf 32439015923739) (lf 131954281152576) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 9395634188) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 1098987168514752568) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270363) (lf 1080977173353726030) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 13556596784) (lf 7047274567) (lf 7047274567)) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 10469212184) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 945860935041040404) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 81369229623316) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 113260972589096) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 129755190755384) (lf 1794139) (lf 1794139)) (node (lf 140753999134952) (lf 134148203675696) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10330573028833030774806) (lf 14362632278) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9224227824150619963546) (lf 131956025983066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 9932505108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 8707746011679214305340) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 1080987068958376032) (lf 1564827) (lf 1564827)) (node (lf 5973270597) (lf 9298167939321234718810) (lf 5973270597) (lf 5973270597)) (node (lf 15638257833) (lf 655416) (lf 15638257833) (lf 15638257833)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1008901980485435416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327403610195) (lf 909832139095752740) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 8560181044298291658772) (lf 16846332147) (lf 16846332147))) (node (node (lf 10738606222) (lf 117660831105048) (lf 10738606222) (lf 10738606222)) (node (lf 103366039732372) (lf 8265123222106065813544) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029609626) (lf 990899676537126980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 111056043720752) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 8855301946572114755638) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 97867541135396) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 1044942872669454404) (lf 2105597) (lf 2105597))) (node (node (lf 6510092321) (lf 92368640737296) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 13154902084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 134153036005436) (lf 16846250155) (lf 16846250155)) (lf 3244337))) (node (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1080987063388209176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045589) (lf 1044940128319766570) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 1098968476816900132) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 990907379560972370) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180221) (lf 972875381953134642) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 963877535123947578) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750441922748) (lf 8265069192104676802624) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 103365233573926) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1098993765584617552) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 15838576735) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 134153975529546) (lf 16175177957) (lf 16175177957)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 9298086833846011674640) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1098983321835044876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (node (lf 11215908654132681310224) (lf 8043708243428550230044) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348821) (lf 945860937054306354) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 891806189405798442) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 12483584058) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 119860592590926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 129749620490296) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 123156241842260) (lf 221199) (lf 221199)) (node (lf 6912925767) (lf 9298239990318203011150) (lf 6912925767) (lf 6912925767)) (node (lf 16577798375) (lf 14764703792) (lf 16577798375) (lf 16577798375)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 1008898681950502936) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 990896931314827284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 1098959680723943444) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 26939175854093) (lf 1008895936393117712) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213598867) (lf 123156577386536) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 945860937725395004) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140753864818904) (lf 1044938474622779440) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1946378251) (lf 15033720928) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 138554572243056) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 107762072190996) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 1062952873400860732) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 756683904919994384) (lf 1564815) (lf 1564815)) (node (lf 7047159879) (lf 120959097626716) (lf 7047159879) (lf 7047159879)) (node (lf 1080992019110461608) (lf 15570108472) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326245))) (node (node (node (lf 1812045835) (lf 3539297) (lf 1812045835) (lf 1812045835)) (node (lf 837765199679471754) (lf 1080969471201902616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995624981) (lf 990896932388569124) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 7969939277134040809492) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 134153036398740) (lf 105564793733166) (lf 134153036398740) (lf 134153036398740)) (node (lf 68725987057755) (lf 1062957271447494724) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 120952453726256) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 8855364996966898057270) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 108862657576996) (lf 1925315) (lf 1925315)) (node (lf 2105585) (lf 9002956971651933814852) (lf 2105585) (lf 2105585))) (node (node (lf 12953329809) (lf 7600815242275805528080) (lf 12953329809) (lf 12953329809)) (node (lf 15772278987) (lf 14966898758) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 115461874925636) (lf 68727060930667) (lf 68727060930667)) (lf 3277107))) (node (node (node (lf 15944059559941) (lf 3506545) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971407) (lf 100066027552796) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 105015306240048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549875) (lf 972867685371740196) (lf 16980549875) (lf 16980549875))) (node (node (lf 46730922074131) (lf 11274616867) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974220062870) (lf 138550679928886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 1098993770618060882) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719037) (lf 1062952873400696888) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 8043744292016778559552) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 127554489745446) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 1098999263142838352) (lf 3293453) (lf 3293453))) (node (node (lf 10773348921001831055364) (lf 7084333429808762830864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129755929673868) (lf 860280996711710732) (lf 129755929673868) (lf 129755929673868)) (node (lf 1957999) (lf 15570108496) (lf 1957999) (lf 1957999)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1134986279256752144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 860285395295158292) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 81367618945044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723143) (lf 3539327) (lf 5301723143) (lf 5301723143)) (node (lf 63225878470707) (lf 8043744272225569259548) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287348761) (lf 1098983324385181746) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896681) (lf 97861903990832) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642887) (lf 12885450816) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 14362001492) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537184) (lf 115458116829196) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007711) (lf 1098993765584617528) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 1008923975214694486) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1080983764853276756) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 11945836594) (lf 16040911015) (lf 16040911015)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580068) (lf 12885426200) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605361344659) (lf 1098983322371915796) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541480) (lf 7748515297854340235284) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389090457605750796) (lf 286744) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16443220147) (lf 7084333443002902364200) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139091) (lf 1062954528037240892) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 107757508788272) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 16107724912) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 8855256906177794457646) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 115458653700116) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 8707854098070271393852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 1008885487810838544) (lf 2214830097) (lf 2214830097)) (node (lf 7047159889) (lf 11006631972) (lf 7047159889) (lf 7047159889)) (node (lf 7181262891) (lf 108864268189756) (lf 7181262891) (lf 7181262891)) (lf 3244331))) (node (node (node (lf 5033517067) (lf 3309923) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 1080977167783411736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 105014769352746) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 9002983966861419020308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508531) (lf 119858445107246) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 1044943972181205062) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 990907372917112880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 927848737836482614) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 8855446061760190873654) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 118758262374436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 9003002007648207601732) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 95667175669776) (lf 303139) (lf 303139)) (node (lf 14832722117) (lf 1826896) (lf 14832722117) (lf 14832722117)) (node (lf 1639371844329750628) (lf 134153572876356) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178809))) (node (node (node (lf 1206980094170578948) (lf 3277173) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 10469670940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 107764957872176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 6936741474914936373286) (lf 16980549861) (lf 16980549861))) (node (node (lf 46730922074117) (lf 878297596123529256) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772715033) (lf 123157785346106) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 1044956072647655516) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 945863679390810168) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730837) (lf 1135012670153392192) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 103365502009386) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 9002984000946279481426) (lf 3457297) (lf 3457297))) (node (node (lf 1026913085091496068) (lf 7084369458605781860368) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 860290892316508172) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 120960372670546) (lf 7449927727) (lf 7449927727)) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 9298140877041540218896) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223377) (lf 882786897200971796) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 972858889278455828) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 10939924496) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 95668786282536) (lf 12550856883) (lf 12550856883)) (node (lf 5973385241) (lf 115461539381304) (lf 5973385241) (lf 5973385241)) (node (lf 17248985305) (lf 118753161838640) (lf 17248985305) (lf 17248985305))) (node (node (lf 48929945346069) (lf 688163) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260044443) (lf 119861129461846) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890961569) (lf 134149814779916) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105591) (lf 1098999263142838328) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1008926176385433690) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 9298140915524447191126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 12616958008) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 14630469656) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 105014366765092) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679251) (lf 891794095449096212) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170764) (lf 107215269134360) (lf 87970662170764) (lf 87970662170764)) (node (lf 12684927125) (lf 8265006128515753967656) (lf 12684927125) (lf 12684927125)) (node (lf 138003407855771) (lf 945863686705791044) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 1044942872669356080) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 9298167915131978907694) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 129752305074196) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 7969885260326791331908) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346521) (lf 702640712344371216) (lf 4362346521) (lf 4362346521)) (node (lf 1477237858288402500) (lf 1564720) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 15906726059) (lf 118759872987196) (lf 15906726059) (lf 15906726059)) (lf 3440943))) (node (node (node (lf 13624254603) (lf 3260781) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 138546787287064) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 882810541734133802) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 846766893926055972) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 102266795671606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 115461539381328) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 1062970465587003440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 1080971125167358006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 9298167921729048674362) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 134151425392676) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 1044943972181082182) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 113259361976336) (lf 1351843) (lf 1351843)) (node (lf 14832722061) (lf 14967046232) (lf 14832722061) (lf 14832722061)) (node (lf 139104396091627) (lf 127556637229126) (lf 139104396091627) (lf 139104396091627)) (lf 3391803))) (node (node (node (lf 10537246859) (lf 3449251) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688745) (lf 131951865233436) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 115461539381296) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 846767993437749286) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 963877533915988008) (lf 10537312403) (lf 10537312403)) (node (lf 1405158271937216536) (lf 12885590080) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 794719) (lf 1062977062656868447) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 1098986069003108408) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615939732) (lf 981897981551394894) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5704818693) (lf 8043744299713359953998) (lf 5704818693) (lf 5704818693)) (node (lf 16443547813) (lf 458800) (lf 16443547813) (lf 16443547813)) (lf 3277077)) (node (node (lf 88859811120685952419553314) (lf 8264979093723850162192) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 891789698409218060) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 129756868477016) (lf 16175194319) (lf 16175194319)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p30133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8a190c3530641085e0f0821684270784109421983c2086212ac1e304a911061bd844088770dec21d421183c208421d0c3770741122e285848a8913142c24444878a16121a174c35505d10bb61aa82ec85630794158425783c6095a1d1c37707450e7e1bb839e87370ddc1cd439d86ee0e7221fc37b087d120e2858482890b142c242436786a20d9a1b2c35106c914962838524a15317fc7c644c98a121322262c5090989130e28484c2898f142426345238a0e148a290c5070a41149e2838526a01f15ec807504983c641221a1c1cb06853f062858fc09f970d547e550a78c0218da852c0c7008608523c9c4ff0a2e21144448793069604c47df815d011601ac05f50a3824a4286423878990fe1e223cdc79b033120b6426882c8fa721fc3e9509f8cca42763fd8878a137072c1b450998f0221e284bc043211e085284ac59b0b261a9a849c5df0bca155a848c1e50d7e1ae4158508f814e028c011508d802215040fb508b8a92006410a508989fe1d1428b4e4f8e8a127426d80f520de401c8414e399c72111c230845d1c6d38e6727845508a238e2727ce4f08d23d2a278c6bd09e21c0a21ec37b0879421e1ab809f1f5d42160ef85932026002410b508383720cb4840c13102b541fe22a8f4ca0fb051404d81b0a0f706ec83cc84f02b61e5e3f98796a0cb071c8325077938e0a345585075826a1adc21384b0a0e71afc191451b89fe146a838c5fd0bf6155a837c4ff0376136c28b4153a0de41c40a981551a0541c669d814f1a3541be6968d0d02a23702819c581206541b671e8f5508923d3a835ce591eae114c7bc50698e3e1c9c37f443d8caa10f2833cec11c46114c76c443d81ce10f2832c4ff0e8a145c7fa8360895f04cc21384aea0c70de42e48556864b0d4c19250618b6a014429c824510b21eee3f287baa0bf037421f505d8562008c1248143064d416e2cd85970e6d0a6e0ee829aa0b311242298dd0a0af0dec06e843ca0ab1afc192505386f610f2460c8fd11820be44b8505186ee16441cf504f83c2164c109504d8122099a193c353064d412e1a986bf064d41262e4806704a909de1ab8276a08f0d440e58364a08b09cc821c6090c0a155a820c1db00a2091a1b5c75906d540fe6bf80b11a1540f6393871d0d5940ee0159036a073076c02b8246a06f15941c047fb90821fea7ddc0d1005a11547e18fbb01f51e064208780a06b21cc3324fe786de05447e38fe70ffa1e0e3f28782a06700f40fb4df79bee119c2278df89bef37dc22a8e02a06315142a386ca9f1f16747c7502f8ade164c801440b8a0e0284205502d8eb2149a815c423038a02443bbc84910da1ddc05d50298eb2074c1b45027813e03121a1c343204b1d341b450238e7e0d7a810c4ff0e82108c28c4f9f8ac63e7a80fc5670b6a076c0288fc9048a40767d087a4a037373430d8d82a033400c3a38736a02f07447ff45298eb214a23e5c0570489032644087ca818703240cf80c293df09fc14489ee8a53141c0e98528a02b028406042e1869a0b82809c57503ed3fc61a48ff0a02315d4807c03503ed40362858f97004604dc0d847bd911e1ef2805c1a1035e0302804c4ff0a320564803c845200b22243c950038d761ae42ab5001839e3ffe04f80c683ef077c0fb421583c208527c7c1e11f1d3ff61a8875306d53fee1a8836a9ff304cc2594ff78bea09fc3134fa58a1a02ac7d24ff58fde212e426884a9fe7073c0634ff1838e0d8a7f7c0331f4e008a7f6c6b7026a0c327f5c3530d8e17ec39b4fe98a120d4c3648736830b074c1b541838306066c0c24fe788d2033c07e41ef8ac207ba357c6010c691aae357871f0d553f9642e87a89fc7174c29b86669fc3209444787849fbf1b4c2ed4fdd8a72216c44088509fb71b4c233866683d7075c0f54fc983ae3f227ecc6171faf16cc2eb4fd5829603f27e9c5b50bad3f463fb885d90fa21727e7c6d50ccd3f3677c83b31e151d863b088770ccd3f2e34a811905d907c60eb81f09f9300a40f84fc78ad200bc23483809f8b115406880fc9f8715ac0f84fc18d2a04642434fbf8376066428b8799111e210a7dec0fd1f771eac3bfc8650efd3ee60cc883311121e6a7dbc6970d3a1cda7dac15100f13ece2ff86349f63067c0ce82770e5a0bba7d7c60104ed3eb635e84c48c73017404445dd8a0e14a22ecc69b0d461cda296c5dd0a5a1762319c6330e4218e27d5c5b30bb53ea636383229f4f036406b81b09f4b182c205427586ae09d2384c50d0c16103a383c7070e3a1c22405c50d08151ed640587b49f471c6c313888d111e219a402c88110093e8644087b49f3f1b542ed481b8ec2206a3e7c7610f9d3e76403887d10311ece3d988830f99202e440885a84e30d5c13847658eca202a3d8c8810f610e161ba83848f6f21f43db4f9b90923e6643687769f2f044c08b80229f2b0454088802286d30d441b44f9381220a0405d4f918c6a15bc31b4f8f8096085a7c6c509079a102a1b0c34906c13c8630e861b1e413e2e0ce81a303013e260f080190a9208627c3c19f034a06027c1c46308963c5a4a0c3a9076a37720f6c1d703d9229e7c18975114e0a144a04f839f06253414088b29f0b3e1430d86171d5d3e16758861d1e713e0e141828d11453e06021804703613dfe7bf8d210052340a7bfc027005a34127bec1c706bd) (ReplayFast.packedGroup 6 0x45a60d280c6a2cf1e243f58362a2cb172440550eb8d7a43aa094c1bb093a03d4094906ea1a7071c869516381ea05628b0c8331089457e21384aca2bb0d840ae87cf8f2a1fba27bc74b09ed1d7e084810705361f3c3af515b847e455e0989156a2b304dc09c8022a2af0cc418751558216049a812c1cf2049454e7cc879ea2a31684857504b8276412a8a7c51b02534284094514d8e3e1c9c382514b8ee2218a8a4c74b0d7e1c128a3c68d0e6d45162fc83faa2871b0c192864f8c9e1cda8a0c1cb0eae0da2132c5f904c944fe3f7884b0a3544f60158076a2771b1c193513982620cb40ae513786661cfc1b05135866217da899c4dd0e7a1462898c8491f320a2c830502b850a40aa187c6b5061d44be3aa8526a25b16fc128512b8afa0e12894c75520d9449e3ab8636a24b0d8436f912390ee1fa2890c8031091447e4148476a23b04f4875511ba192189288cc1c50942445e28d90a1024d41f63a0907d204144563a584f32199444e13882770c0a0952888c4a1017a443e7cd851aa21b0d7c8638126a2173e54177510981320ff2883c6c90991441624a83890d06440e08784768bef1ad4098834b09ba1cf40dd84ff108621143ee900510ee0c3c186815b02ba1b7c36e8fdb00a216d432080cf0bae216c7d080c910a2091414d86810bee2152880c423051a434a87fc24b04e50abe361813f055e0ca287ec7890249222e1ea83ee8f2f1e5c44550fb83a243e605080c6a1ef094c19450f5a0fa1462879c593042943c6086812689ef073427b8526a1df13cc293506d839a41b2865d0cb024543b609e84c68183069406050eb879a131a874c5671f923f942ed50d983764362873c08503924052034c3d100d1439605080850189438e0a386c9098d1c3e07a815a8c53048c3c788388c4718a43878622a1c306e486fc74306c1437604f8274a1b71d141b050d9a042435e803815ca1ab027c85b50d38e8a0d847fa8518a1a321ac31350cf8be60e241fe48718fe221c2866c1d10a4d432e8028786a19342f428d50c78f1a1fba862c3890779430e09990c18d6642fe21384b0a17b212c43750bb8ef602ea85cc80f0ee542de3008274a16b182c13a50b38bf2099a858cd8d1b0611746ca50af81761dec31350ad90361fe284bc6b3096141f636f907590ee21121b5c35106d541b627a85268f771eec3d15061812202ea82ec1cb1ff541363b187a0a08b066442c477b8ef621c281bc5ff0c5d40be359886c9ccf024c05d4e619cc215a4733502d8e7a137428b502388a23862804c60104e53fe63f1884e9fcf364c2b28d829fbf01ac0614fdb8dba158c36f479383761e4a7e1c1e520b93efe0ed90609f7713fc7df4fb586ae41127d8c1bb20113e4e0f090969efb38e483644af8a0212ba4f7c0271f69225e2b18fda912b158c7ef45098a1241f2449c50120e922461a7904c911f0a2c4f748898a0e40b2443c1e1205d220e1a490229103075c7dd487f86de40da43ec02f1fcd1f2e2db87ca90db14047fc484d83423ec20c2c755030921060168fc283df075c0f7429983ba0a620f4c1d703d10d8e1a4836284cb0d3c132424783b6091a122c1db04890f2e1b883ca906f070c7c9451989fe1462171c34d05c508060ec820083ff07640ff4267869e099a1e3c371078d0b7e1a682de86170d2c1854269869e09a2131c34f04c50a760ee829c8fe70d247be435f86920d7a1aec34906b90e061b7838088570dcc215442986e610a2217c373085d12ce28084b287f714141fd44ad8a0212b23cec7f30f391fc63f987f08fc71fcc3f147c58fe61f123c7c7f30f1d1dee3f9877a833321340cc4795909a1e523f2c84d106d1de642687788f1b21343c640078fca001a3d7c7e50f5d1dc63f287708ec721043b1483f908220fa3b7c8410edd2076420881c90d721b4435481390da204a401c86d10051f0643687c0904721fc411482990fe20a2400c87f100121de4448886906722244194821911220823efc8890fbd215644788548ecf223c3b34831911e20c2412c88f1049203e447880e8fbb223c3ee486590ca21da41ec86510791f6e43287da907721f441d480790fa201a3e3c87d0f8d1dae43e876a8fb3220c3ec4851910221423adc8810eb5205e44088168e37225c38d488d91221c6a42cc8950e35215e449871a90ab223438d453990aa14e2429c8530a71214642885388f47216429c47a190ae14e20ccc7a103311e7e3cf81988f3b1e8c0cc47998f3a06623b3c7990331001e3b380068ec71d8c003475f8ebe001a3aec75d000d1d6e3ad800686230d2c188430986960c22186c34b06190c3e1a5830e8963140425844758a0611d2239c50308e511de281847687fb14141fe43c586e20f121e4c37107910f0e1b883c2885b0dcc216451789fe145a289c4ff0a25145627f8514a113071c844508584624212839c35320e53eb62848fac86d7074c1b5506383c6418a82ac35320a9417e1bd905ea04307148104ff18e8a3fc281cc5b720713f1e1b78fc69f93159c7e44fed86963fb27d7c3571f5d42ae2b983849f530d4c7d4427386ae09ca13cc35704f1103e286840e849f078c127425383c6094a128c1e304a1130628484c087ab0de41ea44098a1a1022203c50d080d1036286840c85d70d5417542ef86aa0bba178c35505e110e61bd843886530d4c194432386a6)) (q (ReplayFast.packedGroup 6 0xaec6288bed18a630fc93f8c3901f61df440b842b08e20f8462380570eb601049088c4481f703ec09086a118990a3e62182bb19a107be9148bb903ce07bc932856d0ad632fc66882bd1936307410f802d199247dc3d68781176611241474bb381f60484147c6a1198507be0f78cdf051e2ecc5f1803124522ee467184691f8e1ff43fc87af10ca07b4332821d0c7e31fa671c0312452338c1c087fd0f5e4966018925903d9338e22f845319c61a846775237806248da92cd25917713f461c08fd10bad49ae22883809993032c9354cbd8ff63f1a147ccdf03de48a45dc8cc917f232fc60e802d250a0a3c14981ed0f8f087463b42938c7e1154906428f815a00b45dc8cd1056e326c655821f03da1ea43e38c77197a0d6c1498ccd051e49fc62f42938c360a4a942d28518ed3f3e22a863f1f9d4a165dc821d06ae0d4490a8c5f04b6275c54f8acf051a16b456d4cdfa4c2153415a8cdf17f24a1464d428f84b60d6c147528599ce317c655928397720d5c1a88c7724df096c1ad8ace99bf2ee40188cdf10f61ebc0f69259843a087c6384cdf80620af49148bb919be300c6078bf508a249ba673c35306ae496266fd229057a036c67380311772337c937c21f246d339e019926f00661144231925d19cd49be677844b24ba33f291bd23703d9337e930863b052a49bc3329229052a49bc612c451193d07be0f782bd0b3e2f1e39287310d4d07be5e381ef076630920f7cbc700622ee411081ef24524a0c1d98cdea5071eb43fd8453070148de91b87aca503096c63b527f86a60d5c2df9258a4fb014c25483c8a4db006c1584fe583d62f2e7f285d6977349b45dc924d17960eb45e9527b98ee0f9c642526da4da2f8a93cc64920a549b65dc924d24f249b45e3527997720d541ab92778b26086400490aaa4eb1b64923527385ea2762938c2f5159549be65482bd191149b65e583a517a549ae068835306aa48a4158864b19dd49a635082cc8f7716dc3dd9038a4cf00240fb524986a60d541ab82512492093a932d2650ac2157c6215265999215b46285263953e0a04552526186a60d5492fc0db056149760ba8102a4b72194332525980ba095a92bc05100e549561a9835724a717240338256a4a316dc1e352318aba48c2927c50501320662918c641246149361aa8357249716740258218a49315140098218a48f159c0f88fe51f554916018856d07021ff43d781f0a4871e943d687a9100a1dbc42e83c700e6106c2eb52418f9e056a91fc053245d48f630b85d6a477015c2db83c8a47305e41a352378ff60e0291ac17906a60d44919c6fb068d48c62308664a45f1eb43b780768cc31eac4328660a45b0d14539522b86622bc2914c35306aa489e07386550561489601d90aaa42b0d4c1ab9214a44700f42c08384a4430d4c1ab912ca06b19040679035243b0bd490e521f8c82033c90f90358536032481a521f85ee487607d90990cc9486e0288076a08316d482052198ed61ea290bc03b2255485602e824ea0af11e482b521388f248462c883a0a41f07c4906c665241721943d5520980760e12903c6410cc94816324905ea4070d2c35a8854a403078c0f08272a3ff10d424551fd8e9e16b4318464f8ca6193a8fdc6b50dbd47e615480e90c920b328fbc02d03d147d63aa90cca3e717d421082850c4d47c60e887550bb947be0d184c8a28b02648a251ed8e3e1cb431851a5838a024c8d2851aa3d702140e48180898b051c36484c4a3371cf48cd51e98ea21aa28a7c1c1083e453a8f3c09b013a008a877c74b21dd479609891e38d6a0c328f0c1d31111477e3a291dc829b06dc42188490ece3e640a680b4a3bb071420f851aa3b71a0c08782e2a3b3073c7fe51d789ba05728eacd7f1b5e08ac6a451d39f2a008c15082eca3a30cd48894fef80ba078c7f74a93883a104454951cf837604cc26890d7a1ae145a8e6d1cd1652134454051cd899e137453d51cb8232122a88bc1c1222d472635990f4a38f070409340e58216043457340e181ca03840d851c58b420ef28e1c1cf0eae3fea812c341204947061a08366a37f04ec19c817aa37b0d4c09d81b0a37713ac29351b982760c9a8dbc13d07a6131a8dac4d9093a41928d9c20304f14596129860322c946c604280c28273182c055840c80d304e4052806885c3043c17047df8fbe1fa28d7c05d235b16fc12951ab84a6018402e80c4a0970cf482550db838e436a05cc093036e10648998f9b0171047e0e284ff01761dcc7cc87671092047c28d51938c16464a8d4c27103560bc28d3c5c704a9461e8c3815aa34b0fec8d1c813109146860868198a33b13640e0919ca33f0464244519d893a466e28b90750db946661029112a1eb1cf487a5197a11e09da8cac37b06f2130a8c9c0ab04ed0b8634182e0a3233e9482490b4a31b0f348c6511fa23e204287ed0fd1021463e0878683208942e685c80baa31b1c7439084c72317069440551899ff61c7c3909178a30f1e543f051858f121e628c1c0330c7146063cb86dca2ff00cc044517d86961f743b3830d020a0a54176517b834a131a8bbc20304e609c43969176a2f3080c13b917783560bba8bac59d00960e8285ac0ab21691ee63b887fc8ec71d8c3dc517383f2167c11d517187ba18d28b7c571070944be0e6912ea2870d4c8a1516da0ea145a8b5c3cd07d9) (ReplayFast.packedGroup 6 0x54c1f183d71a6a34fc69985b30b0e0e3c1e383f707f20e7c698438f901a20143d7885b03da0e3c2eb45878b6616142c888531a62201c1fc83c682a700ec2998d3d1a8218fc01e8d21070600dc0128d3b089a054c69f86d30b0e164c6918d351a4e030c058861b043a27442d28a148b0f15ac32f887b10ea1ebc42e81ed0a5a0e3e10d860f0b5d054e01d8d3b089a18fc01e8d210ad6075c01b8025001600241b983d91a66014c25481530fa20f24404876510361e84214858508e20e841c78d308a6700ec6a0863f007a34842b581d7006e0094005800906e614cc69f83d907c634cc69d8053095211340a987d10792201c40c8853085216142c38471074234c23e8c63f0b6216dc692825506020c4c69480d5053a30f440e87d082a7054c5f945338076350401e803b1a4218fc2b581d706e634d430b853317ea16cc69983d71a762fe63698bf90a5914ce2b58533247a2fe643187af1f912fd67ee923c97e715ac91781f097df014c03940d386e6034c027875a97d7292c3a78736978b04f42644a4b8d1212921e3c0530b660f1a3e3c7811f891ece35f87008f6319dc38045898d2a472a29ac0291a1d14ae10e81ec853300c42b68380840315b492c41ff83de03ec5dc8201191a2fe460e9215005a033c62f82990a564a040ff45318ad619040f6829b01921e92295c7c7177107fe29887a503da14bc295829b0f6607fa298c7b1019214c214cc0fb191a2ee41698c9a840330440f780fb17720d54018856d0b122fcc5f580cf05322fbc5fa82d3043e07b43d287b101920a6c29a863b0c860804601803f00822ff45e28c0508be04845254bc586a60d5c23c83a120a6151400d825685330a646218bf48c2b44dc2eac7670fcd0a66067856d0062114c232845f08d2300c6048c05181e19245fa8bb905a6087c0f687a50f620324402829b053214dc29a81ff0402090401f804117fa11e41ce843907ee129c25a83cb180116261a98351248a162460b846508d2324c6248c968b13491460985890baa11942318457186630dc3508c2a8bab491460985890baa117c234861519fa33dc3508cf08c2b48d416645d5977230bc91a8c370baa087460a45d588ba30ac2288c270ada00c45dc81ed0c2a1e9429985850b162014610847907360e841fb80150876129c25a8c2300ae0f2a2c4c5d50b1118562b6803106de2ee40ec864103da1e9442885b707be308a2c4cbb90b1208842b6803118320b4c0f687a50f622f140ff45d5977208842b6803108ca11a40f687a50f6217540bc8bb90b12328c1698c4103fd17565dc82210ada00c40f687a910ba0cac1a9835506a20d1c3668c4d0df61be46518cfb05a616d42ea8adf15c229bc30c8615060e313e0dc915c989b0d441a983470d9a33f437e8d010b6a175430c8c86989706e43a1915c982748541a98351182611942348c6518da31260bc923298872ee41aa82d315c930f606a8c3c9883096c6404c3d8c8610b261cd24f10b1304607d82c697db001414e4bc584b630525d9c86510bd2cce1998afa83df03ec62181ef187d1f3607e877f0ff20e020f7cbed03de1f345998c4b08a6114460882c318a92cce3e68bc506a60d445998c1108ca2eca599c03302e62fda3e6cc3d17720b4c1a9835506a2310416382c90f9a312c06e8649087e31245998c38989300cc39581a724aa497426347cd97720b4c32180d505361f343ec8c3b04460d6c17d4bc5978a311e33982c8978b2f1462583450ce60b34606c03317ef03740814bc588a2112c62a86fb189d2d062da85da966730ec181835b168107be0f78bec8a6307fc29a829a83df30ec6248c3d17720b4c39a872506aa07bc62986350c362d420f7cc3d17720b4c1aa835724fe30e412d8b3281f707bc2988bed01f6315415b8c3f1882485461c828f187503ee0f78531188603ec5f68bc524c230449148c4b08a218fc5decbbd0cc92f169148c4b08a218fc2a68ce718722f146298bf71819306e3ad877c981b0fa41f08c4f188e015c2db84a9085a3e741e44bf7a452312c228863f0006427c9358c4a978b15346738c390b6a48a462584510c7e2f1460882b518821b54333887510ba3e7a5e2d2291896114431f8cbd10f2199c366835306a21b543698c41176748e4627455f997a21842ed45318a620ae407d92290566157c5d98c9b1832327c5e28c989767157c159853105760ae407d922917662fe465592152506317a5d9cbb317d6306c90a8c13051e30525d9c7250b9a1cac3808bb3181a2f145fb4c0d86a248546068c5d18ae311636a835b16113036068863f08d200bc5dc835706a22f1463a825b17c648745674be386aa0d5c5654bc59f9e2ef665e88789767300c657921518fe0a3c630455f85660aec6078cb9195248545d98c6c8a630aec0f7855f0a612ece1478c868abf157c5d98c0d194e0acc65b921518d60a3c6424bb3a4420ae41598bbd17720d5c5d98c1908d231c412d8ad297672f141478bbe8abf33349108c5f056632ac9418c9a851f2ee41ab835124dd03ee0f78bb906ae0d4407d85690ac6310c66682b3244231dc6558c9b24de317a07dc1ef24520d4c1aa828f0aca14c432582b105760af40658c4b01f63042298cbb906ae0d4462a8d010566488465c8ca9190e49bc63640fb88a600bc2af85650a5e14c45dc81d906a60d5432582b1002a))) (q (q (ReplayFast.packedGroup 6 0x4486890851aa53b0bd417b8aa4a537405c575528183a214f429d901725014a660e885dca52f0e245555295945a0a2451b529395c20a24550529180ba09c2947d0a30a354a361c48476a51728dc14689b0a5134a241418289153d4a26552827f159d4a1e27986fea50b27841468afea50706ac05f5281818e0284306527fa1123fd43f9527d8e8a44fc3f9526f839e3fea935d26b050a0a0c4ee526b959e0a344eb52659612498614689ea88830384220525d8232496e10182eea4b31c84396857f0aea1a9a03cc28b137501d603c800100e9495620c8b12a49f493c4ee8289138d493e145828d1549490e09d8324a47b2acc14589eaa4731cb439086a6a46b027c1385233909221ac30f522d85022b6a90ec26d0c19482e5528ab3065e2a8a8ffc09f23ef072406351e594da0a0c5394c1b983603f28ebc1c902f5472e3058ccca34b14f429d91a4a39303f40028076a38f072405f51bb956629a41998aa4a36f0a1c58351a584da08540098252a33f0194129509b84da09423d8c7290e421ec283bc08520ee426c5524cab884232aa40dc45510353f962b38fe48f770dc43dd5111837a44428cec55d0cc9339e2508ce69fb3159c7ec5185899e47228a7c4a1229d460e20c91a4a2bb06ec8eb51558e7a46728a9c1bd22a9446620f9118a2733ef444f4cd18b1a3342628c4d118a144de01481eca26700b40f6438180560e027d5c5651f5544961a0922ca19f104c8675101838a4402861c4d5218512be26a84ae998704546614535806214d2891c68d23fd447619891e4a21f07348dd50eb89de46da868c1b9226d42660dd9132a07713b48754fd189de44727e7c36f207522260e788888f97076c3e5418586a20612420c1d710811fce3a287f292c7258c7e7896f065a23aa7e7c32f0666235a4b1c96312ee0cc446c4fbd84fa23c27cec91504f623c27b8c00f002241c27b2c61915613d868ea8229045e356a703c0510b6a091269fc695233d34a62c6858f0e6d349611985750475348e02e805904e9340628c91a307f933de3a386bd0d5a1aa439b8571208533c61f380c299cf0bdc8e34ce38e5a1ca432b907099bf01241ce4a219bba0e946e84a0d834606740be4a0b941a282c20a84211715282e5068a0b08262882668c5b90ade155a506c41f083a10445064ccd8b2a0e7a664c0450361330e10482ee997b330c65e8dcd075a374a661ccbd1b9132fe65f83a9074a3dc265fcf6507663d8265eccbd1bde0ea46ec4cbd87660e946ef4cb98a1a02840d84cb7837e0492463c1e106ee167480148c5918a231c2ab4caf8372070c0df89ac907720ec40c4cab81261fbc3bc80ba994f180c2ab4c9f89ce0f348c685270336067c26387291015325e049841b0be60ff23acc1d30eb21492635c05d04a9318639087290dfd31563a386a4818b07440624c53807a1a9c2ba838498a304cc6244c4d8376056a624c1bb02b9310e0dc913898830a344f340978126025c3b48072987b213c3f88ff0986f190414d4c3382e6460a617c28b017530ae5be8b99083228520a9c4a902a649f2613c0090709308e0b9917e98432b242088ac4983b09d410c4c19a41607b260bc05d04a51ee63dc807698270b1415f8700982316fc12a4c0f838e1d141b18ff5211130268a980ba980b00341c24c03a30a048a600c4190126071488780ba97fb00ec5fac57907092fce2df85ec93a317541af481f89f205fa40dc63f10363f1240ec6410ccd1cbe3b087f88a0f141c28584a48e471cbc24687230d59025e04a80970eb5206e84c8666901b0bb417782a30fdb082c2ab47d1868a1c0a132c09904c91f1e2f486308f4342f4313475d8ed61d723bfd0d10fd91d9689186dc8cbf037421d45878d92051c19345858e7e1acc89245398b6615947e8453383c2077c11a447186764152215c74f0d5903060cd80c086e71d4486641538a6e10b2038c03d004a10940a980711abe0dcc6fb83e307ae37cc7038de70ace0f1e7e4838380a616cc9214373807a01c46af815301a200941c183731bcd0e0e0298071004a054c01e8d5f070614bc29b83c702a2380c1f18df30856381a1e3c053004a054c068807701fa1dfc3b6438380e20e0c6f3805302a6034401284711c06054425483c700ed11c66f38053007a357c01283e31be6381c2b385b30857490c7e443c7885a205c3b44383807a01c46af815301a200941b9c3d907ae381c70181511f7a3f22038c153007a009431f845506e60f641f1853301a2354c6a88d5900a60544254842d103e20643b88807107601c41e2841909c50dce0a984550c7e034401e8373070616142998d5d0ac611c421588191036205c4038873112e35641eb8d531aa216cc1e3853907f207646a7859d1a8511c622a863f007a009400484710cbe21cc43c88050f023f140a88d5907ae161a32fc5630cc9161e6a98d51078e0fdc1fc839d1a9d0e0e0a9803d07063574299c1d70ad614cc3d588408a67115431f925a8707158c0a9803d004a00241c185330cbe35641eb8d531aa2014c2c383c7101a20143b8885b00e610842eb465f912a217c432863f112d161e1fb83f9073e353a299c03d004a054c1c185b31aa20f5c6ac8d530da614cc296861b1a8914ce0a887c710c10e0e2b184550c7e48347e44153870600f401d802500120dcc6908d4103ae15ac31f85331a7a) (ReplayFast.packedGroup 6 0x4cc299ec49f2677128458c533186d64cc299cc4150126447a998c6010c16282c95b86090b5e37bc998822f1b4d4cc630092b70c1216bc3058a0b1bde4cc43028ab10c3237c42f6866b24714cde0f181e124694cd67cb848885c311d41708425052a195a999c33515454cc630086050c124adc996932f051624cc49b9042a65f228444f8556a65b23c447a9042a6570cd41b3532984f62b4a7accf59155d4c76287931d082209ec57e53278f7609a2983d307155d4c0e9818a68a64b10444ef532393c209f45545321826241e6208849b0376136c83c482b891220ac24152dd80c2094a235d2dd08d53dae56e8ab304f62c227a2cf6b1e8a0ea47ae531f8992068c245531d95a2104456c4ce78216339a98dd00518994c6604c911f821e447a98bc6dd0f2f1e5c0ad516da2da47ea88fc3890d06447a96ec4250b113d6656c827b16093d0e2508f0d8e7a445a72ecf0d25ba3c0265fccbf1eb20eb47a14225844a3972743ca2d04f628c2738c411154d3976738821d1d0d089611582251cb94c563f5835ea62703d40af531194620a0451b475d8eba01da83cd0790a294c3e8518514a4c7498c98789dd04f6275a987c9c724c7498c143827d159d4c3614f8fcaa6170464178530983a643ba95bc03f0b524ada8a0c33f22814c1e4f3827d15b14c164d8827d14614c0e4dd827d14d94c060878474a5ff1bf48f052fda50e444a83dd07b0a31495692a89e8a5f70ac416652f993ce0a1456c52e7883a4b9a97bd1f714fd4bd639e84d90a2d4bce2738520a23f447c1fe52f1884e11d2940c10b25014bbe0e48cb8a5db3f8409352eb89ba0ccc93f52e9882e4b9e0e092329057044c21f481382160e243418477105620bc409878f219e062409352e5818a0fa486652e3883a2b6430592e188262c427a4ccbf1e914b7e0859116a5bb0ea477a403f807e15bc2bb9238a5b70a7c23852d9831a3ec296bc1a305e14b563a0851aa5a7042c09252d18e82144a967c4e9098d4a2693589e9245b48b4583439387264a24583827b15b54b362bd856f04794b1e51b8a310506290a95fc33b0e014ad616682a5068d4ab62098b66a557020c7ca52338e8248cc28d52818e8a4ab291ec0e303614866209841d162146f636c86d51e3d3a4612d8e90a34b2c1486cc28315b100fe2a1803ea0fb0464177501f89461ab27cdc41d13cd359e01881ec9abb2bf414689de99ef0a3457e8cf7160134065718ae719ef0e2464b4c4383ce08f23f9cf9b016900fe01f8d5d03ce4ad22fbc4210826277a2accae1051a27621c9d289156100fe2fb803f0185075e014816124ad059e014807502c348640f6412f9bfe37841d38dd4825b1c84937403f8e4200fc93785f6807f17dc9408d5d007e08a403585f70a8214fc39a87330e5a059c5838b2b04f62b6c09787b1065604b43f98a7f0fde061c4258795211231442468cf7164d04be583827b15b6182c589821d04522cbc097832b0fe61fbc425808502c1059e14481d7160904b604f85410a761cd439981c900f602040b3833d0362407c09641d785124a243058afd082e4b1a0c3c4db1635058653f8411213104be3a281c7165e01ac394808514fe0ccc26e835f0fde1e54621915d15f204ac19391a51acd00fe2fb8d5d15621c8493792812512182c5538aa50e8601ac55781c7007e04bc534907d21b221148028c4315460cec3d8412fa512027c2a0853b0e6a1ccc0e4807b0102407c3d88167067a06c4096d2bf222500fe944860b154e2abc20b8aa5038e1d0c479806b03ae15042ac87290bde2acc0428a692376137484c92cb10862114016880f200a07b4628915d0f4a2ab40c7812b025a04bc68083fb0eb60f0401f839309922aac219807d2555057e0af818702c1436620b851920fb136c554501f8e6a1ccc7ca91bd0362444c09b820d004517de6ae901f04fe182c8db81d70e4227a4589836706d63fec59581cb083229fc1958935066a0d0457c8b2f0bee426280fd07d04fe182c12c91b70e420a2c4ef90d900f20d9c1b58ffb13ce06cc20b832b066a0d044ed923d02621ad426e909921ea210c42287dd200a455c80f915ca59306340ad50d9a36e1c8482e507d84fe182c8db872106ce0dac7fd81cb065609fc12c91b7066a0d045588079138e4b245578aa3247a137484c81310d6a210c86c907d0fba407c8ab52cb89ba42648038160a593271c20d8aa6a58f08a46d3524f88d2491203cc07914d109fe13f8ab113d209f456d51b7a49e2ac48db89e8a58b0e7c0538270a3974a4402591caa5870c4c16652c183ea08f2787cf211e1e186478652bf808e085a95ecdaf044a359295dc2231a8544360df910ca57313b437f52b3828e0ca2948c04b04292da65b4841116e54a1e0519290928337f44a08dd088ff012423f83a0a4b31ca439092869abb49646ae92b2a56f1c8439686750d4d4ace95992b58b5608f2959c72115624acc583836b24de2cac4f4827d15b6182c58984191aa54ace5588a4305f23522958c72125314abe0df84a1082249f2955c083004509fe955827f0516275a956c4a1222d4aae4e38285153d4aa66ab8d4d074e353a953c1c724f9357692c8d5ca54b26c41428a309abb357430d8d52a54728dc1418a308fff0e248628477104a1ffa950c7210e5a19d42d586a6a53f4a5c1448afd07122c0294bd297154d)) (q (ReplayFast.packedGroup 6 0x43428292b70c1218149a286010bde1cb42f692650e76043c3508cf70ab20d3407c868313ba4a3417a88291e0e3c14367885687e702541b592b70c1218149a2872d055a02541f992b70c12181483b836b268a19ac92c85cd0c1617dc6ae85ef0e5a128c949859f19ee156407c89dd13c61d0c17a82e110d2187a1f9d2b70c12181404a836b268a19b43969077012a4adc304860506d64d1493283f30e76182c2fb8d5d0bde33dc2ac80f913ba26ec4f18caf05ea0ccc170931487e7128c156c66d23d1043e04a836b0c0a4adc3049293268903e61468093223e2c02066c10f2519025e09d8470812b41dc95b8b0d012a2c146208a41012e127c58c40978e8618243028931019a2c8408686090c0a24c43968cf7012e2baa078c0eb059503363a1872d24ba2bac085809785ea2c640df809f0e521c848fb8a7d01ea04943c487eb06be0cac196833315ee2cb433682a7064a1c0c38083e90181025604a84a1093628ea04ac0cd04b22c349719077256e0ab43058a3707e6071c96a88471052027c302860923ee025451e9105147102560e392d5108a40144218831101e0d243a085ef266228e445b88bb144e28ec26d866d2526167c91985cd18a63c441fd8fbb20f2312404a80f101f2025a1fdc7290bde063c095813307f628fc1e0843109913c46394872106560ccc3808a4498a71ca439085ef0e5a064c082818d07fa0e1c2458425086228fc25886b30d6e291495f8a3487e718243968605266233dc51942ad819a4cdc04f8259161a4b8c83b86050c124adc0e092d5108e1e24156810b1e22477417a92a7196e0cac04f91f701d6070430286090e521c842f7872d2526167c91985cd0cda0b2c167870118060a9c1188c53246a444c02e806500ce132427d83f2a3bb4adc586825925c6033404f9077055a47748fb8a72a55f01ec81351dd83824b54423810b0f122bfc07a81229e23042c2ab891905ea32dc49280f523ee2342156c1c125aa210c40787dd108e20a499b809f0c161cb47889043055a477457192af01ca2b9c1c490cf251a11cc0c78713084a47dc394872d14de19b432b8295054e2b7c196830ca55f4cdc821860b03824774571809f0e521c842f7872d23ee29bc33692930b3e48cc57285cd1c9e03d456f82a70cae10c4574813320f20cac199934aa3bb1cb467b42ad9086203c3ee884710522bf4570820324ba48d417782eb160208fc0828295055a433c9468af1031e1c4c1884f11803a24341019113053e0baa784c37b06ee24a42c4890c819b2c3406684a125150336586928b0c16033412c8b0d25c6071c396860920ee4adc302934519ee15646ae874105ea042c957928f065603ac33682cb1e22300c7848455250933de1019348819b2c343058d5d0e8213fc12c92e320ee17bc3968913122e27740e2809323ba460c423884310921e244078f9919ee325c1c6928b016a014c92e8559069a042c3b38123019a0534013875c8ed31da403b534d840608ea9a5c70115dd4d2615182eaa68f2c0414689e2a68b4cbc1469321922a24642ab4117890e120c08b839ea3a30dec1bb84829a030fa40614c0383ca0dec32a8556961b41dc30286090c164adc39085ef0e5a46245868a4116222bac498850508260d3408591d91ffa279c0d9819d033e072c1b3809323a229f46018b210932447a601c48b091210c42468b19164a03d40998c02961b41dc8c487210c021814304860b256e17bc20e91d91ffa06cc0ce819f03960d9c8e8832b161a28e451993311362289c0498d01147a125488f4d018e82107439085ef0e5a122c24484310c92123451f86a70a36460c8e7859f108e0f040359233100217341df837d07dd2c3639083671ffa072c0d991d90e82107427f85ef0942146c42388430f1220a4407932101ca4d1c680812306820cd49a48b0d162a4d145795349869a211c41484ff220a024c0a68a78a68f277c4ec910513c54c867fe81b30e420d9c19581cb033a47642f7872d09160dec1a083350bda4d1c08593490b3e4d2c4ef89bb13c24c844ed534b883a12843a0851b108e20043c48123077e0df49a58a7501ea2c2a9a5c7410a3621247cc8093230602d41e0806b07dd4d2691c85330cda155a9a3cae314de2b9456f932181ea4c829a2c683240546268c49343840621328e8c39f002608148e85331917222f42ab491b923624742ab4931925e24c42ab532d924224942ab529585460bb283bc601256e4cc48db907725294a7e2738526a52b180458386010c1216bc5219337126e410c80b860115620be43058b130e5a2cac25084110e8a445c082810b021a2bb459193430916192491c50778c024adc30485af266246dc99b860b20ee4cb414485a112322bf48218413252a0e6c94f8f5ea65b180495b86090b5e4a4c99652958e421cb4251866d0d4941de9988601256e18242d791b7266e41dc144891920864a4e390872d0cda1a9a83bc60126624a5455792b7265a46dc554907725264d142529340a68b04649a185890caa3f2a9a1c6050c12182c39691cb073e48d41788013055a0952170c683021e1ca439688290fa60b82851c49d038203d4851906ea6831c843969340a0ef1804558860b154e105c24e9331154a06fc3a191b7013e1c8494e810b24fa4a3c19580f514d2072483b80bea68319b4354533f8d6e04d42585331a002) (ReplayFast.packedGroup 6 0x2a8413e89d8a0f30f9c31942438e521c841214fbd959609ec5504f5d83c2077c1194f079e0e155c7ce89049e0f242413d88f49e0b10c432b42438996090a716c791106221b2713c5470a9a183269fc5fd0bf601dc95b932f1a7e0a044824d3f8bfa17ec03b92b7265e41c43f0c28112110e2e3f08aa885f717ec39482a705f5049607a81bf0666137c44187eb0fde1e243ca812486ff4adc2fd85fd265e01dc1c5837e994f3334245437f8bfa17ec03b92b7265e0dfc8384c53871211ca620c19d090d2c360ce928281830d1404284f9018247aa48bc4f90bd23182489c2ed05d6045410a48bb8646467c19247e1a6522bfa17dc2fb06461f5e0a182528f4706ac0634793a52216222acc37b091511ae98889b087e71f84186438d83360da21c5c90904fa23d21bfcfbd12090bee2fd8729064a0c9c0f282a704a6007483842438bd21bfa0afc4df262d043e58d8aed0216428a04ad32315a501569828a2c800f01dc00388bb2545001e04a8007222a1c8404a800707f6001c03b88bb012a43ec16c841300ee22ec0038857093e314c02a815f0946329c2f782d9021e41e417a911f01322b3a0afc721012a4a64003410f80ee22ec16c885723ca03d40da8095000e183c1c9872d1986090c66681ab0232057c0878ca680ab01dc45d885723ca03d495b860f20ee0154713861b1c59015604a800703a243e403b88bb10ae479407a81b5012a001c24f872d02be022c0d5809d199a0b6402a8ca70946122216ccf5d15f9090e1768295053e3104586415f83a20fcc01980c4820f128c69f4055821a43f4867400780ee22ec8d284a102be1ca439080070ce61562003c15f012a07248728077117646940e0815f083a1d0428d885718a63c1417d80f701de03ac08384d9108a21dc421880f0f7a02540e484ff0bde0dfc83c834d05ea2b3c489891715fa026488491450ece0e341c580550256001c7838b0d0d6a480c33e82d904d20c141218fdb0f450dfe03b88bb0c1e0e4c0af809506231cb466191f70356026c3c9824085f7041c03b88bb234a070420e8741016a146a120c7350e521ccc390872d1e220bbc8e9905b0213153c30641079e0a01dc45d91a510ae314c26c860f072607040af841d0e82146c42187dd108e208c27f821b256e1cd439487330e421cb40c98105031a042c08681070212047483c8ca719863c447a182ed05de2c3414a82a320b61ad4188917d03b60d6c5678919122e0bec12085570fae180c3ad8ccd06fe11aa782c0771176469420e87411e0a4b7c83c4f078e520ce48dc8f0702f53c1603b88bb0c1e0e4c0af80950e6a1ca439987210e5a330c78890e723ee06ac04d82ef20b618342a791d30f270204061415f80ee22ec8f291a50e82215c24e80f509b641bc422900502be01dc45d87290e4217bc39686730d4e167c97385cd0e020cac19d8c4d02622c320afc077117646948f28857093a1d048378845200a136c07a809518a649540af80771176215c8ee849d0e8241bc42187dd09b622ec04a80770e521cb478290a1020a068c1928b0d06621e4a92ac077117646948f2925518a5057e1958fdf02bd495603b88bb10ae12743a0906f0e5a210c3ee819d2142477603b88bb10ae41e424e874120de211c3c480f5038244160858122a1433c141764ad795ae0a0c581507995960a0c57050778b7217b27aec28315a13d0e09d8339053e0c92788c1e103ca0baa783c5c3182d3c1614a829f223a2c32092d2c9024935763948721068a1c02446c50321861acc419888c994f2b541418b0098a72c241418adc9883137c4f14b0d95e20a0c56649e3a23a0cc40989186917704b404a48b7850629b242bcad305062bfa3e8c607194d025603b872124d64a9404a8ffd06d606cc0e5836725f20cac3a0849d0fa2136c07a906f108e21143c49005189a063409147d194da0a144dd40f9850a276a04acad3050a278203bd077012a01dc95b90170c02290c30091d9160e2cac3a28b1b0fa22c8c04f8933126e410c390872d021a215c57682f501f1215e10182eb0c96129435447d18c0247645838b1b013e1cb492e8a4315da042c17a87d109464ac23e8d1d9160e290c595874501f3428c97b40778c0202544f48077012a180439680f9256e24cc49b82ad20851f2615383248d9f29fc1998b2e81f3182c30080951626024c95b8933126e410c83b85ef0e5a12342518b23082a447c07c40778c02025452186cf012a18043058b2b24aa2c6c5898609093a01dc591838907363d7203bc0950c022cac58d849d20ee27a4305925500ed1b3e04a8601148612942469077012a18044f48b2b0c16495458d80778e5a497457680950c020714085829114fe4adc49989372086182c58990770436096439487210bde01dc597866b0ab313e43e8429189b603d428a80b5a142048a03bc10b069a071404985050e7a3d0c8c1851b05ea211c421884905221e243b38f990f92048c02a80b50ede03d407b807681f333dc5764095812a1c8407c848d2532156230fca3b092228f22acc09506d64a2c04a836b01f2127c94240f9812a405c07c452585ea2bba1fdc4f521990fce39a87331f4e040a087c3891c7d03e604a836b2516182c2fb809506d64adc3048605268a1ca439083f3039a13d429284a3073603e433587d081f341dc04a836b0c16357425193470712)))) (q (q (q (ReplayFast.packedGroup 6 0xf841f4807d010606cc263810f0b3e19cc3548095091a0cac19d9113040a08c409688bf000e23a245fc971117e25d4974897291d347744d388e913421344832412d8e521cb48218023025a195c06e91f8821f043c1bb8cbc821f182c821810f0676444c6668cbc85c303040618f0703be17a408483e907c201ac2f5872124de16e42e687350e521cb456887a3098e203456a860d0aae02842048cb923d619bc08781b30b3e0cac15986a90cae123423c8a4f222a17bc89f8a47000e436c3f587450bde47741708a7ea27f001c6bf42e1a39e0b82523ca4723ba2d5a783c5e9010601f41f085b91e0e183405084090466078485150238e860d8a312c7430c493ad68118e1c966b0eb41d98eb4948f291c5ab82f5166942f696890bd0c452d5e5ab82f514cd3fc689f8ff0a45b036c0814a4f8b3e173439085ef0e5a19cc354848d245a428491e8a4f24671074919523d8bde12342cf85cd25ce2c1a916d1151609446e3a0911aa2c706d48b1520b838e1d1428d8ff521b52d7e5af8a7c8c431d0c31051eb8e421cb45aac6730d4d299633986a885c32e745aa8a6505ea0b828f2c3cd081147763a18621237321c486f5073865a2be25afc32d15ed2a765fb8656950b01f4955480d9e2220323f6cf11023241f494a87ec8faf41cc3eb9054945742840df81b914551e5e3cb832f06662a123cbcb5f065a2a7236fc7970dbd46ae84c8ff922ad27de27983f48e1f137c38749ed93ee27b24dec1bf036a26f28d4c103058d2d1e0e3851a966f21dc36d49f793ee0a3459b47338e66008a3f9c7f30a312cc6073843e93ef2cc45a3482f853e20bc19249ed93ee27b44fe4b31850a2cc28d2c19b0a4d2cde1408b3693db0a0c4f651a3839a17728cfc19d05dd4666394872d263d45f620e841314a945b626e916c966b0a0c59a47338e6a1ccc06f923ca243074480a4b758e860d7a5acd121077904261bb810895132a245ac833116e90b7e08582dea2d33cbc30c8f2ca28b451430e86191be145166f7861b1c0904261bc8109222f028420450a386ee1cb41198fe1009639c26eecdeb1bfa0eb46ee50a1838e06ec0e08a289fc3330c8e94fbd9b860ed46da4fbb944237aa7c4c59507353a3629d8e8c999b012c6664a4794ce29341418a469ee3474499a47a3833a1e8a7acca4d036a2a22783c58d0b2e08da747c1bb25953a3629e860c9cff39fc12d8e8c821315240844e718e6a1ca439987211ce1016e02d80590361273e4e98411139d3a1e022839e9d03170c1294e71a0b60862382c6ff05821c1269fc2b306512b562c6859704752b460cd916892370a7c238882f83460bb23c9c01b02051e3e2f492588717127426d930e85e30414178437f89a204cc7dd43118b860942184c013014e444a17dc1bb02624b547fc8308848300d431c412d8aaa154c15482a72332008a087c66f012b1ca4390870107d21c0a03cc339054e490a03bc1e303c207948d4405580f229fa003d2b7000e01542d687210e5a01dc04a85330d5a4a4c2fe85ff0bf64cb49988f711262246c2ab91f509460dec1bb802112520e2489484e711a2040c49680f5084e3902066c415037a0ee203bd2b700ee001c02a85fb0bfe17f428785ad0e5a1c8435684a5019a14cc94985571f1208ea066c72d19863f2c08c8ccd1806122a04ad2b7000e015404a85ad2526001c2fe85fb256e34fc99040958b5a17f42fd872106ce0cac2998ffd03960dac8ec9293265a24c4998932f0aae43f4468405580aa01dc390810f012a015400385fd0bfe17ec03b87210e5a49bc1c58f59093e47c40e884a3214a46ac56a839b025a0904066929d05f22b82066c0cd04f62bf4570838903f63a02120caa5153e2a8494b82f51d02096c747412d83a21e8c17740cd821a2b3c5688acb037e1a0c0938fe10199025602a80770e420254087ce8724de28da04ac50f00aa001c2fe85fb00ee4adc390872d24de0254120810f253a3ef4570410f80ee001c2fe8213256e17ec04a85ff1ce20e2c250866d021e3a0c09681fb04f62b82120c9131806192c35484a50f2641f2096cacf25022b2a087c1c1154a2a8493e810b0656043c17d89172415043e5528a690e8a428a04acf072641015603b8055260e0dac931405580ee0154087809500ee428408581c124c6001c2ff8721093a3d24148905d2605043e03b800706fe17f439682a31225001e0038a430e4245140968b0704820c4408790fb1655043e57682f50e8a043c8738a7e86232bb417a810b1636127c589831116564a642518b230d060334417878f07f632dc07a8a7e86232c4c57682f502162c6c24f87450822445a120c007228a04b4583807707264adc1888b2b03a243e412043b98712043424f910910221e24400882902460ee42298472848301dc096839303a21cb466180c3018e06ac04d808304810c4658d8a43093e06fc49b893315b61c842f7872d0a1e1d141888b23094a1ab42c690e51626180c9a08556a1cb10441c490e50a350c4649b89330e6a1ca439987210e5a046483e905b0622180c94a855686233f2c58d8311053e29fc7278af8a28b001c58d8a4300ee1c844f4922d1ffa0dac0e58b2b06ce29fc19590fd89b603d424e81bd083e14541488845031a4c6a872d1a322113d2620f93249ce34c747384ad596022aac13d8ad4997f32fc7a450a19596) (ReplayFast.packedGroup 6 0x4c6e025931aa6530d1438353238b52168c2ab53218d121a9a98fc7550bfe149c0cf840ca63b4adc7c84f819f02086298dc59d073d407680e81f0a61f0c648d34faf8c023ebc9878272a62f0e9c6c2520f8ad6483a8c3c131230e455a98ac0130146085c7d7464d8ca2193439b53118d1a1cdc328848aa61f028c12a4e87a0a21644743804b1f5d4c1e2c98216a60b191c32287368db71acc26986daa6070a1c0e1841501754bee07f8101211d4bde3a786aea16702648594ff18e86071c20e8ff0a5d31a1c34285568ef710843a188370ef647ca8a9c1c305ea459c8a952e78ea64172849c74f21261a1433586a6a5c70e1c23b4f1b9e263c6c2288ef8a15f070c04987430be6106c85752d1851a408a864c7550c6d3fde8648ff6a59f06f409352cb8e9a2d52964c741038a108c28d40758a5a452c03a4481890201241d052bf8d121222958c03721552b062a2854d15814ab6080808703052b0621f8015073d2ae69568d8c9393272455c89d505022b0276ecedd1dc2115c76052ad9b220ed46c152ab8b7a0f52952c5990e6d2ade1f88bf507d9272655b828d0506272255bcab7050a2732951d17504ee182c7c4529d83c209e294ac1c306c14a4602283a0a50b278457f828d16354a0e2a38e869c47388c75e8ee108d23882940c2cf058e192c158527d8a7615142f652658be64ce292ec3a1008a202a92ac5bb0bd949467c28ea8a47b1c743938b54a46b1ca438e8634a45b16a42d19002a43b1d442ee4f3d8b5a3c0e3a786369dfb16442d74a8986ee3cf23cbc797151139762d0862292eb39744ba8efd074a3c0a870c5c321c130360ba8c0c937b06f44de51f98d7a4b3a8e0c74d238147ae347929499ef1a3c67b51cb8d164972884c5f92211426e2e1909aa2a3159c89b40798d8601e283ec69520f9448e2ce9290a1d7044c89150678d8a43aa1c7c567071d3d7e21091508ebf042c3af4f598e521c847a386730e01269e4d392d48b2f165c8e54f478c563d6279ec5950aad02d60e080b49d6b4cec51d4225844a3cf41d78f46844b0ed41d38f5e84430894110431b80ca0c6c07181489c2b0e9c1da83b11ebd38467be8e3908be11147294cb99c2232e470a4e1188a211a4708412d825a3ad48334ed1a3d63aba73ec57b03ed388e73e8e2308c6386273ec46708ca3b02110ce631da2088473e51eb9cbe088473d4fcd8b2e084a310c62120453c667e68f18a1c3165c90e50a38b1a15d42d7461f8c3e126424f8b169f7b042c1c5c1bb01ea0e2a5afcb5f160921c67de8dbe8c4321c431046258c4a437a610cc2108261074561462590e21892850c05724a125c64b88b06a0e72bfc826ca77065a2bd201fc03f01853f9e020904c9e0f389471784511c513a36167922d059139ce1f286fe9cd739ac6ad8d43044e3522735ce6b045a087c6b74e6b9cd636ba736c597042939ae1108d649cc339842b5856d1d8137e66fc846908a63c5a6fcceff08aa3bda6aecd5d1a5e34dc2288d409abb357423484531bf135766eb84551b9d32e62298e7295ab185c6c947b19b2208b46a2412da0ce11542348eb8821f18fc33341099cd6383c22a8e6c807f001c7f3803f0bfe183c78381090e521c8404280832026043c1c286730dfe0f7c096860d9b0636241d28d84825b414400a81031b06364c6a28d951b0e349c01684690a71043e7f385a9007f3f9c2c68f07204a01ac08487290e421cb42d786730a7a14fc2ba87b10ae600fc37f833b18d6445427683df0f4632e40cf810f0c1618340968a6ba06a3eea096c12d0949043e2c685af0f620cac39087290ce61bfc6ae803f0ae615d429f8e8d0812472c2658673206a043c56a8a6b1897358c6a28b31843e35fa535cb31083a2b1c5358abf0266312a81acd890762360a7f3c0071e0e1ca43908ec3006e0f941c286770dfd3c1e2f481091e0e3d662c6856f0b5d3c1e1f38ec5800e3b0e6c48ebf9b220ecc6c1460d8b2a472c3064cb98f462b4439a80c71972027c7464e518f462b440638cb91d0d183691a860c9c774cf430f4b698cee19bc8384b319592419456048e9894610f2399cdc31b6a0ecc6dd470584da3a02084c1090e421cb453246fb888a11746fc455983ca1cca084c109018504b6245810fa0be2cc437d410980fa043c3948721025a042404f867323d61c0411888e8821304b40878b690e0a0f7c1f281f503be1c8493791150e5247ac2d6867302121c041598e3b222e156271dc72d0e52129423c86570fa215660038fe71b2a35f46938d7f1b0636240178469206a0b82096c08300fa44543968e3b0c164cdc04f91eb04660814828867325422b443d1812d0ab2129271dc08300fa021408787290e421cb48f5823303c2428c2d686730e021bfc19d83df0212445c7f08e271ce2005408192fa999b19545984c13805a34ba5b4c7290e42304a37dc2c70df60b3259ac5ad23d5160e33b858295ab3adc76a8e631d96293e2289244948f291c59a8ebf074a3b12523ceb71d860ea47684a2b88f212924b9ca2b12e51c1639487210e09269e3a087a08eff1d0c3bf90e09343077c0f9802292eb39741d983ad1de525ce8508f5881c3038421d4971a0e629fa474c33b222522fe72884511c750b865b4841d2559043e170809f266e182c2f585e9222a1c8493785cd0e5217bc39691f70186031c56887a307ce)) (q (ReplayFast.packedGroup 6 0x195c07a89e296b710a41dd8b4b097213fc1bd84a508f210c420391170bfe1f4445784211349286e20391170bfe286c2108ba0967b263c5158a55880e1024394917a931f13042618729231512e65a583bb09c610a45f485050a0613fc5c0898113061a2425c8bad131e1304261855d03461644245498f97d210a4271850309fe14145a58b810ab2263c5c684b9175a29541dd848d08622cf45bf846717c12cf628284ff21c62d6c4c1898113222a4487686c52646282c04283ec9323137c4c844b98a0a13fc5a58503170215644c78b8d14aa1a244c1898107761234271842909fa064438884cb18f211e425c8431096e32842778a9113222d6c1a98beb1716282c5a986a31a523fa42ab8cd12086170c8ec83ef167a0c9c5b3806b06560a0c6274beba0e22faa4c8c0f51321328628284ff1696156452a84e308520e1401d84ef152203d45bf8c3498f3132c28284ff169615644c78b8d14aa0eec24684ef152203d45d8899116b52ec60a39106932306440c581970662432c0ad498f96960eec271842917d213b435e84c1098e069c28184ff0a0a2e04218847b0d7a260c4c084fd175a1a8c37f8cd10e6d15665a5850109fe2e545a5850509fe2dec21483bb16962ec427f8559080e0ddc4c78baa8ab317fc394872d08520eec5a58bb109fe263c4c88b990fa210842188a132332132432b80a1072e066c0a285591863020c80a4bfb88621f425d8c50309fe2c845a5c3bb0a0a140c2518bb117f62d2c64f8b7697f72ebc2828503193e2e125a5c7511762443c25183bb091a14142818bfb033606740cf851f03a6131c26187270e5210f440582ed14a22a345b18b4b05ea04925fdcbb10ea24a7a5d8c4a3163f14042818b1e975f1d2c27491a523f1278e14a89e29757101c4058479072a06942ae84c8972f46642034879942210845cb455d8d821b142ab451d8ad6113436b810e877714745f0850309fe14141dd83cd10f22e044bd851d06f21d441b98b77221e2824546842109be2e0c5c2878f0ab921e62518bb107760f341e9851d08522fa428284fd09fe26043518b7b17562ebc43c8bb599d2114422a8cc7244a30c243cc37910f12eae28284ff07760f345bd8bb10d4626041e9837908522fa427e8463089a119c5bf8bab198221e625e843110f12ec61dd83cd0a3a138c2148be909462eb628284ff10122dea5b8c7490e6d2d4e66b83a519952b1e050840c877714741dd837909c610a45f485050a0213f427f84a314c626745c38b95079e20243518bad16e20d445d885ff0b5a4c8c563864d0c9e3f2c5a982f7194211346524bb189fe14045d2842123b228725d6cbe90852138c28e83bb0a0213fc2518b95101214145c383cf14c61a241bc8bb1194a0be417a8bad158d2ec65f4846308ce2f245bfd2251769202667c846308ce200e6659209186915763a785e90dfe48b431743bb891a138c5f485050a0213f40c581970a0613fc5bf8b9b0aba2e74897931f0bfe1d5454b83870a4e06845308b9101ea048c3c58803077611442318ce90c9a10e22aec50109fe140c5cd83730842286228ec5050a02140c27f855d07be0f744048b7f173614745d88b9d0842448450c4bb18a02140c2828fb316fd2026282850309fe139c1e68b808abb0f5c40483dd199e157428084ff17f6128c5d84bfb90120f5c1ef855d17f632b40038c78995b14748b84bfb8a0213fc5fd8c790162030c50e4bb1a67a2e925d6c7ed16a520264048479074a2f32404c55d17d220242288bd89013140427f84a3172915762ae84e308522fa45d884bb096a0de428284fd09fe0f7427384ed079a26045bd8b8d08d211446758ced175a30a440486d50d4632c469482b50cae155a5d8c4bb096a15741bc84e308522fa428284fd09fe0f5c1ee84e709da0f346658bab1982333c4c08b7b171a115436a8809183e32b415a86a30cae21e669485569077003c00f81028f27002c3c948098b1e1a342ab455d87a6141428084ff079e128c5c344e397f220242718be90aba10a41f2838507ae009401d803d17622f445da8bb707062102404cbf917c210a45f4880917d2157427186170da620ec41e883f10be21e47f14fd9806a022266ac3ad1975138e1d984e317912fe61d98bc889c72f9c1f383e307b210a42718be917c220262338bf889c710a45d884e3078a2f42271c809107a2f8428084ff09c605445fcd2091769160601b838489c31d4429043cb8a0a140402b85b7079510a65f484e10af22f9c2b98be5085216045db8bd12676201442d8fd888530edc1d683db085214ec2c08bb70a7e0f5c30b8bf917fe0f349a04bff87362f7423c8bd897f32ffc5fc8cd4a6832f745ec8479087110a621483d717c142b600a810289c313845f443c58a0a14041e2483b8a0213fc9a044e1a15a2f241d98be488531404281863f089a138441d842889c3140427f86d3089a1382856d0ad17914cf630d8c78a15b0ec41d2933d17ba15d429f853b176e2f3401890ad17b211e41d09345802a414a856c5010a06114431f90ad10fd4d0636984e0a67b15bc5f350ada15a10a202fc05900be202a99dc5050a0216cc1e143c580a60f12321c7550a410a6e321829aa6731d341b343c98b660f22295c56d0a55440626e833322014cd63a08518a65f0d54345873685c719e439682e303f209da996c6011e79) (ReplayFast.packedGroup 6 0x65c3a8838e878b0744291438f8a0213fc0d68a630a0213fc50c8b94835b065c34f8024832f06b40cb84ff163106b61c784a3193e0f2c2ee819d015a065c012850109fa21e42ff81ad07890f2e0cb850109464a6464f8a10871f065c2808503193e2e420cbc197071e140c27f8b20871f327c1c743bb86660eea1c7cb1f032f065c0cf81ab035e02841c783cb094617721e5c0250a0213f427f899f133a28743448421174a17fc9828737078a1a8431785770b76155c1ca83cb07b2101a1e2c689004a121c21f800d2256265a1cbc5770ae218ba1c7c38f079a101c1ca8377032e069481d81af09fa009498287170322062c38884ff0d123fa439b86c5085e265c1ca8377193e0f3432c8479131e13bc21483c4871f065c0d580250e5a181c30184050912122c1bd86490d4210bc1e54197872e3e341cb8729032e10c48f2847907fe2ec44c78bc50c16180c1bb8401004a196438b819103161c4427f84ed08520e3c336842e885326a446488e5085225aa1c7c0250d420e3a242cb5716e50e3e2428a8917f20e3a242d2b71d7d10c664f83968777137c1dd442989be0cc41ddd1810e1d0e5e0cb83970776202c20484a3085110be2be8385001e155a214c5ff0c06009428084ff133a2e9454484210afa15fc2bb8571143a0fbc1f580850b0613ea200c607072a10321ddc197072e0eea1e5cb53076633521ddc379004a140427f84a3133a0eec2068395079e0f1633a8556877726741bc86750fa10e5e3368024871f0094324864b0c7614042818cdd192a33ac06a842f1032201c99d83cb078a33fc63491af1815065e01285010a0613fc0cb838f0e5a180c30583970c76192c3248485090e0ffc0ce85dd14c6127c66c8ce5192203542178819100e0f2c1e28c63182e301a1cbc72d0c06009441589970afa0e140078a88871f009427e880b081a06b41ca899706f215f41c2800f0775065e0cb8f8c835b4c143248645035a121a0cbc397004a0e3c324872d23a2180c30381970aad0e5e012857d0ae20e5c66283b719950e5e1d983b119e50e3e39684b90909065e27f8c9f125d00960128751072e00949798196828305040114025872e00945ee83ab1799009601284e313fd009627f8505004a140c5c08397071e045e3448116871f0e7c0048429084a0e144018bfe804b10040cb8a1b08620dec1cb8429004a0e3c1c283cd001e1f44203438f871e33141d28cd2871f0eac1d88cba804b065c1e68a1b072a10040cb843106f6138c2148a55070a003c012803d0fa215742ab880b0b62069426383e30a0a14045e88be5176e2f9c1c783c294ab200c1cb8bdc94370e5c4cb8197079a295428184ff14352956271842913fe309c1d049ff8b222f92200c197079a10024cbcbdd10070ec45e44401832e0e5c20084c9034a202c3e7c72d13fd10060cb850309fe10044cb899909c610a45f487290aba101c2c88803172510060cb8397090a100439684b98e520ffc8f784868803065c20081ab1f1910061cb8485032e121c3938f8d034a10042644485890a120c0d5872d0819065e5f48429072e12e40cb87ce93ff1c8435447cf8a0213fc5ca8a63093e33942288455198a48246164197872e14040c8818b032e140c29489ff0f9e2dbc5cf921d039a298454b8b91093e03d419990cb0e1d28ae90e868918811f3e34483970972121c0ce921c86bf1f3c1af49ff872e26463a584f30a41156690e819d257d12e625c83970ab220263a892988ab312e42ac83970852141428084fd101217740d089ff1322294c5bc8a19893e2f724c8c5ff132127fe25c83970a02140c4ff89e3173927fe1cb85010a06108450c89e38d1247a24c8c37b0c9a10344058439087e0e541e7801f0aad20263a884b88ab30e5c0cf921c897313fc2808b2487770f3c2ab43978a0a140428184ff07762d2c1cb8b9b170e12e423c8407222e17fc50e8421174912e61dd8b4b0a0a140427f8397170e26742818b9b133e1564271842917d213f425c847d072a264440581a5033e06bc0508a1d08422e9440189e31012400c5b849e38a0a140427f8b8713c627fc1c2803702fa0f8c3a78fb293ff27fc6608469185127fe22889fe93c748945ec84511791200e675845108aa200a4c8c4ff072e2d2c2808505170e17fc5d28421143a26448738a989323140427f8b4b072e14145c385ff174a108450e855909c610a45f4814b007e202628084ff15322e9c27d84df176a202225cc40708121cb40d5848a872f12e45a583bb0852140c27f8991072e0dec4f18a2b174626a45fd4a2b89720eec51584ed14a928ae5a58a2b072d278e28184ff1016101c0d2847920762e8a1cbc99109722d2c1dd842909fe278c5cb8377072e202c5d581a513521af4264439787761ca426484b9169626444f18b97072e263c27f8b3d084213b451189a916b92cf61dd84b90bfe2d2c4c8898f09fe13b45d449ff88aa307a4f1c98f0a0613fc2768ba293232d2c25283bb16b62ec42148b4b0ab212e459e848d09fe2e5c1bb89e3175625ac464899109de23924f1c4291696156425c83bb167a132c5ad8bb1172e0ddc23e8729178a278c2648397091a13fc21089ff16ba25ac472899111912d760a0814503360ddc618802293c717fc394818b09fe26945ae8a9b0fa2278c53349ff8e52062c27f88af138627fc3e889b713c7))) (q (q (ReplayFast.packedGroup 6 0x30c634586a892cf259c5d8899482b706e4099815a985f1acc39f86dc8fbf1f7c88e41a983521cda616c56d1acd30a66b384512419307e34582ea98333d141d283b31ec5302e2b69236980f228449b828d050a04a44844bff86ea0ddc7dd4bfb8462085a544c29f05d60ba43938a8890331a2c40c4beb8e4e1c743544a658e8e29925dbce5708a63dda546c7270e01247648e8099121123b62468e10891f13740dd873d091e430c8b08516825304a480089188c4b180431248e391c62fac476493b894a292c2454931807e4372094c91902524b9c468492d837a30ba492c28b012617cc7af412992322edc5fd88a1036e2f742a985410a9e152448e893b0a0a024c0949189121a0dac49884192132213c4928a8d117924961bc837b026604c44968bb1122104a6450893b0996154c2a0854f0a92301c0948bff17ba247404981b708321ddc84c4129914223d48468bdd123a154c2a0854f0a9202c41b589310e7a426442387892662302c11481291249302e1bb8d4f0712339c7844c0797ba2474049893b036e154c2a0854f0a920dac49884190e7a1fca5ffc36b12612fee8e0891897f30cd43ab4bb792324b9c5db4beb97d626aa5f6c5af19792fae26889a291c7238c26b84dd133d238e47384cf11c52fa634491d097cf0a7c1644bb7803a0dd4008837901120fb2275c4eb176d2f9634484a323a12f8619891fa97bb182c1bb83790156103a5ecc1a3033a05fa5e8c37706f217fc2074bcd8b5a1a9a5e4cf751ea211447bd4bc58bfe101a5dbc13d23291f863f088a0976b1c84293470981561c2225cc56909712eb634582ed033a3ff2388c53b0a8e168c3884bab8d160bac84a8912826f04dc07f817e974f3e3c8c94ba5a5860b3a5d1ca73050e26ea25ec737097a2e6a5d0c6f10dca1cda5cfc29f100d2e7633a86aa9737193421f4b978376134483d4b959c9a114c7b34b93865e47ea5c8c4dd037643d218cc5c70632095a2eac5d516e92e2e25b86ca971316e42dd8736970f001c5ae496b89f625aa5c2d0430aae16fc13a4b838e3a195a5c0c4b509f52dfe2dc85bf21b92df6341810d25da440a291c5230a42067c39082748b971d448d1411382262d8a031c649087d018603080630b952de639687210d592dde33586710aad2dce3a98a188f673e148b4474d8e9a1eca5b8cef7088e3bfa5b7c253049e171c1924b638d12121a59dc5bf16c527ce0589256911f223c4f9827d04f628124f9c9f3050e2cea14ec64105392da63a4863696cf2d9c5b48e57057e3cd25b4c2c5058238c25b3ce751cd20b0c7094b6584b2448a123c30317da091a5b1cc1104a2018413b4b5d813e09da5adc5e90c692d4e2df8c6a9643107496a884710022c825a5c75109464a6259ec5a10e8210742508ff6964310748e24b1f8d2a4c2a587c4b519992b2e15d8fca953316a49744a97842e413c0218274951f080c13b47b58bb61ed481c485182620cc40ae438188c60e020fec0c903b2190406788510eb607f461b46818c82427a285c50b228d19f632782b08c4b027c062875523ea0fa431a4189851a106c31240bd8fba137435a813122ae0cc490191fb1fb6457433e86811f7d02de05b818901792a361a6810b0f392a260d183249043145c23788211089298e39f813309ae313a530c1c3051a024c85c8c9694ab14648b084b294a71d4c1b347578eae0d9a3e4c6c30f9129467e6904f0c6d287627c9328943719cc3554a198d161ab2504c4a10a351e8614285f50e824b2421187a093ff12dc21c43c78ace0f1a4d4cdf91e0d26766668588853706fc8b340d581aa0a6a2bfc27b0afd265e2d68632931f104c2f9911e92f7169c2d5855692d70fb495583f491cb333490282c891933be478984531c550f1e01483c690f3078c94e48198b5a10aa403c68b05d9200e15082e88e2f1ca41924711a0e218c2376c7170e6a1c94388863518ee326c376835505061e5e57682f514851bb65dc835306aa0d5c1a88acf15c21bb41698251049e32342a6926c8e2f31dc91086ed0e230d541ab8351159e2b2c64d82f514611bb65dc825b18bd19160df81c3136d160e2fc93188aff0bcc0fd8e788a1b00e480944fd83b23f9a274c50b0a1a1002271c41d162512e62288381213a043a244c56b1832043a241c0d108aa18fc2164431a24602ac98d442f89ba06ec8cd4429a5923fd4968440589a6224a1ddc19d1ff50e3e3448482835b1c34385842708ea12c40c8c833104d057e0dd90d6804b14040af8505161e06b41c784a30049062e2108b7c804b06b427391e1071e057c01286590e2e14140c8818b0e22140c4be897b16ee2d8c3a883730d4241b45288a09151a10841dd8b83170a2da43e344018b220e6a1c7c1ad071e139c270438f804a06b40af87170a0a14040c8818b0e220e3c5bc852916ca196427984f517122a3c1dd8a52871f13840d6414589d23eb20a0c145028106b60af850509fe2c420cbc2c105760c920afc19708020e3c39287210e3a009427e84ff231a0f347e886ed10161d3c0d280a10ea63edc0d6815f1752108451141ad97321084509415f89fe10040cb84290e3a009432c87170322062c38881ad01d60af4161815f064a1e5a0d6c4ff080210a40d6840488532a6c21089c2835b06b407a8c2d076e30d2202ca67084226da200cc9f071d0f2e0e78364871f) (ReplayFast.packedGroup 6 0xdee00c837b23b2228c48c437b89222ffc1bb837b07f71624252437f8e9e2f321bcc7a319890db62fa88f684af1d1c5aa412985ea0be447c40578ea60d9c1598bac803b2cc46b140198a82152400c801d2116423447a82f905ee246402b85af1cd5015e1ba83770e9e3fec0ce8cc5114a24f413e860c803b00641bb8bdd02520d6417a82f9118223fc44e84150712376200cc011003204a417a890d003a080c66281ab2225006600c837f003a00442a7825709222ffc35085ad0436015c603837506f6362c6c18d951a8a398431f8c2880af12445ff86a10b5a0db41ba837706f20dec1188cc5183e067415c8ffd114e35c46c28d8b1b06361c6ca8d631a4e18fc2b4802f00ae16dc2c580d109f90dfe00c868b06ea0ddc523823d06fe1f84353875312310dfe2488bff0d3e0b043f08c38860b1f643d342638e521c0a010c30521bd00664508909037a00441318919121a042c00c8549043200842a982b10ea600742a78257127e0dfc82e891101220dd41bb88d102620fec5dd8d6b1ad21d9c1d283a90ee635bc05d85ad050a24da1fdc09106ea0ddc12d82d31b3636645e083a518110dfe6b982d31ac1098e008893f06ea0ddc17a8953114a24f46638263106e108465e85ad12bd098e0df84910ee63e6442491df12ba2f944ac8503021a1d9c09a813112b613ac46a401199820bd4008890c82bb1d441fd40118f7e1a2c1318cc105f206fc17a834906f60de45d88377173e0a7c48d8105034606ac60f88f5040600440ae8b710cf6103c45a837e8cf72e7c0d1829f003a153c4a6437f892225fc4c1837f11b5057633d8c6902ba25e233dcb9f03560ddc1bc8c5e82bb1a2c3a88b9f020a246c1bd837917620ddc2c48995069231a44bf897d13120fec46d90c302663ee2008c7bf0d16246c5cf8cc105f2098c47a867b06ee0dec2c480110f460a7c60f82031166226a008c10506f60de45d88995037e0d2400881330ece1e643c888290f36135c199815d0e1e22b23cdc4911336264c2138c5282bb06fc1a4810502661d9c3c881ab0666057403580c480230084008814b02060dec1bc8bb1060212441ba837712ce263407a83891c8638d47208c9b1c7e1a841d98e468cf70a7c60f82030d16246c1bb837b0b1206fc1bc8bb1060212445b8867b1292267c63c89668cf71a2c48d8b71053e307c10181f9173e068c082837b06f22ec41bb8589132a06fc1a48301103226644a58899135617e435988b511ce238c09983330ece1e6c3cf8be9110a20cc3e0867b0cfe3f6c993902e916b00742a788c490331a2c48d8b71173e04141a4849106fe0a7c60f8203173e068c00e854f04a60c8419c88d08f7f330417c87bf053e307c10188f48f7f20641bd837917620ddc2c489950d16098c66081bf05ea0c045cf891b020a1efc4a3896713360a0430a88df11670ce445a47bf86f60de45d883770f7e25244a284270712376a3dfc68b053e307c0fc8b9f0346041448d837b06f22ec400e854f050242cc3df87bd10521f9c47e9295065622ca47ec4910e1a1cfc23a89a3084e264a47bc1f904cd20661318cc105f2206400e837706f22e7c14f81a30356307c47b8ccb081d23de14f8b9f03460414345891b06f60de45d883770b1226540df801d0a9e250c4bf89890502185446d88c5867222ca30ac3490266185245ac29f173e068c00e854f1167094c190481997ba22ca131ccc105f206fc17a826317ba20640498957116723f4101829f183d206640c8cc111470bd4486481999820bd40df82f904c62e7c14f8c1f04061e8c44e4263998e1a2c40c891b04c52066045801d0a9e0ddc1bc80910126250c5cf829f129d098e663837706f616240c7808b06f22ec445a826317a2228c459850f118a026447e84a5103123162488949128e133c8448843106243044a248b38e9e022c459894b11ee4b944cb48b381162f441ba8377013223f4455c5ad1e7a001c52348a3914602644554263998e022c00e854f06ee0de446288a3116632945cf829f04c6253e0d1840f129b1ca487b48c5998e0dec1bc8bb106ee31a461a8263128625244a3894d128a104c1c484271eb5098e39f818f06f60de45d8809912fe25f44c38b9f053e0a0c0d18c1f12f207e42698427212e20d441c87c10fe2098c1b0823f06560c8245ac01d129e22d404c8b9f053e26240d18c1f118a332e39487050651331e49e8091013222946348956998b1a2c17741578ece1e440ab45178e7a145a660c91919770cd4529496786f20dec4b34be9869e2fa2658c7270e05328601f863497272e4c83a9088986b328461a8942880b32b40c88404995b109c9804ca58be617d44558bdd114532862f985f91299326e1ba83771c92114471a4c97807e2d7261ecc3d168d32560e0928e918b0ddc1bc88c4927f0d2c1a7893e9923043465b4c8d813e2a3a63cc5f921c931de85d91f2932b140c280899498d30ddc1bc911698c70cc4840497d86ee0dec4ab858912f9317e20488aa928f0ddc1bd893d0b12251a61cc367123123fe1bb837b11fe162447c4be98bf230e259bcb37108906262f9818896e31d1439f89aa93172dc422e84451e2d2316050840e8923124424685530a82153c2a48be9118a262a627c3b71e8131061c4910891871d0c14186268923126424888c2918b127c4624c37a4824a5261ac5f5130d)) (q (ReplayFast.packedGroup 6 0x164c5fd491b810a4a2248cc5930b5d2446014920e921f0eac5eb481d8ad62072486c6670a6e3e7a485c009215923ee47d8b7a921313642668b28851707e4145490591f21aa2480c73d22311e663419300871b0e3441782ed0e3a1e6247fc5e10bce155a47ec5e30bd6231247dc41908362e6247cc6750cda155a44fcf3d0b5a4a4c451472f8c82158c36a85b50cce21cc7d080c9048d09f62b484630da61cbc43f4221802e088444f827d03be078462548f7874232f247ac6bd257123b634486a891d71d444058407033e177425183a091cf15bc2f6404980923322471c0670b92094a470c0a90045237e04291d691bb04cc0dd8a54898b13141ef8bb08b2b164c0f085710d3a3edc98285c70aad00862ca92a4803f007c010401180222e1246dc01116ed1c46008871091b300448cb48d780222a6246ac01112f51576008855c828300440a048d380224562468c0112459232e0089092918b004497448c380224bea460c011221522f6008932291730044542480d802220323f6c0110fd922d600889a0916700447f047d180221f42458c01119c522be0088cd0915b00448f348ab8022474a454c0111fdd229e0089042914b00447c948a3802241c2450c0111f8522760088fb4910f0044443489b8022406244cc0112019224e0089002911f00447ca477180223e5a011c0110045155e00885568a73186c29c452d8da614b23b6c9ef0da61db43b8886510c6199c29b8894911b1904907488589ce222216ec2dd07dd21e639486368353069c0d448198e7e2e4a40ac1e510270784174454b8376152a148c49d0521097e0e1825e86ef0a341bb44058e7e10122a0c4590a81200e2fa88c28fe7106c53047e1838228223ecc21d16611f160e08b3c8853071c214452b806214aa3e0c28d215d1efe04993028f771d145a347a78ca227fa1c0c569070119160e386448f37070c968475f8222200a387c4a314551b4602e930e8c4300945ea45858022096400b908e877317e41dc457f837641ea2a8c1c50fe5152e39e916c852306d414845438932204a0eec1dd0ebd13f60da870e892b125463c435d83b61eea183c41f22210bc62f489f6855b1a1415642dd87ea13bc1ea42618142202a12fc28106c507ee0f281fb03be311a0adc4d502b507ee12f89390e7e07ec00b834f03ca0784299859f117206fc60f85ad121624cc17a85f50506408c13086211cf231cc74987e70da20b7442a4261802e07840f18e7f1d31097e2a8891483f707ec27e835d0aa2245449c88cf121e0cbc0f0801711e23e740ef85430a9644a42d78ed083f70d742a880171f3a245449c88f1121e24bc39f832f09fe071c86d87ef0fce005c1a781e503c2078c73d8e891d2a07ec130825f060e242c90181990cf20bc227ec9390aa20d740a58963002e3e7448a890f0372434409887ef0fce1f748ab88f1002e3e740f08e7b002e0d3c0f281e103f6097c4858b1f124e22e428191a086bb0d74480879b12c2005c2a8897703c215fa1aec1e503c60c8409d879b0aa2005c0f0835d09fa16143d3857f11b11e9e2a8835d066624522c2c9550666234a27ec8fb0666232a1aec01709fa0d740fd88f089fb1e6c485435d83c2077c72d81e503c639dc190813b06461ac427e83010aa2005c7ce891511e224ac46782f309ae06e4531835d0b0a00a42b5901d20811e7e0f281e1183d1e6e0f281e103c60c8c190872725ad15461e581df0aa207841194799833a0da22a8d029125e24e439e80172272005c2aa85430aa2152c44f8091038a107c05d8f9910922824998443f8a86152c2d7428b8b3e08e200bc01704433d7447841919d2e0c0c7454017920a07840f19009120a064499b8017044210fc4588419130908862a1854b0436077c0f085af0441005e4829337002e2694457828b1b1210fe00b890503221e6421f88ae8f33005c48281910846106c4c0443f882e22a21bbc1c306ed06260e18188880b0cbc94a41918156182c43c4017920a07840f1920104e2005c27a8077833e2ed200bc90524021c840f181e104e2067c00b8526803f06444494017920a48040f0919303c64024138819f0e5a01dc0f281a50e520ca40d587210bde155400f80170bba123487784e7087e1e64493879b11a6235c47088dd080a23aa3cdc79b12d225444b2896d12de0d34341873b11191e6e495893912162484202c68308091e663968ca68f23107c86944fd828e13f21c6c7270e3e0cd41c683248ecb0e24407882507fa1c64946469988f245d233dc3250642171c60b4625892e32422dbc6990d3e1cda2c5c72d0e421a922a9ce391efa23b45db435d8e7e1d941ae45499f7615241d883a71bb1153e00886c30d8e4c8a2a4cdc9075637322a0c45d088e3d32221c45908ae110c7a744fd83ca078c364832889d7223c4e44491824236321ddcdb50752370a1bbccab25a10dd60fd8d64802300441ba83771b4209961328da286f71d1461e4265874a369a094c3bb198900863418cac80331d1c59a8630802322f4008854106ea15241bb8bed00220dec00c87510c4a49bc845891906f204a2008c011092224da008c01906f607447ff801923b22464634837506ee00444a182830c19004600c837b18d200448ec891917ca14140df83491222242448e89290506043486788150f8a1fc43ce802104c912461ba83771155) (q (ReplayFast.packedGroup 6 0x78452890d50c024bdc5bf90a71f2233b46604d6984f63dac53692eb15b1359e17c82f31465358675a849b093e2902599c32d166534fe522832f14692bde1978af69a5303fc080802299ff29141998a2699f3123425091f1155d33ce5528a2d05ea2a8255fc3b107563bca465c8cb0d0e095a55ec5fb0bfa29524a1cbb912852a462698b2494bf18b42b790870b262a4207ec44f01f9296e14f867a8aa710f42a94a5991722e7a267ca5914b6133c52f4a2f945e2afc17a8abc927324e408147b18f624752627c3a3197922e645c8b0c98331a5408c8f1123d6155a112c225189e306479f83ad1ea5313e70a83ab189d33b6462815299d707ec46d870099d3369c6d083b31b5d339e1d68d5a99cb354c6ab83ab1a9d24f60f185a90b461a6c2ec893d0b8e0942671c3550aae1a4c327891299bb171c39b4cd98e9e1c448f686310d4e17ec47c4cd78a76499a66ac7490e01194e32982c8913f16b4299889f247132863a48ca0938706f44e14cd38f26308a668c64f1179333e34982ec96db2db46854ccb87361522664cd3f068d331e3a990131ff60cd402b800b033e42148894cc184aa3ebc2c99314995b0ad45d6488b89ce222a655c35704ee09cc2ec80a3261d1c8e1668723068d329e63c8232994b15bc6294c9b8b46054c44d834686530ca43618b809923154c51d4c798b26252a639c29f068d31a6136823297bf1b0c36388d4927b0d4c39b893d17bd317e3618328913f19d444f4c5392aa17b2623c6c92565050e1598329028604fc45a4c3d8bd6178c3494c399f9645d261ac64d20a530a61e8880a90f31c7443c495b8ea6256a60ec0490741305e4b282108dd3492c65e451f8dd2147a606d249033e4b742a2894a98131a4c39b4c078e4e0c541764bff8086085a5fdc8f90b152fbe345825697db1d1c4a44be991f21a9a4d7c9af05ea272a5f2c943042d280623288be93f322fc234906a936b28044da82f513f12f7e36185568d23142c348855697bb4c842524bd78c02096400b83570bca29825eac1c113652f4646d923897031b1c2ab4a13940e105c5094b6d9a06048468c46f58aba3c1228fc6f50e6d05c60b8851f03a92d465c083ee94bb2db452e82f516a10ea669e8d2f075234c25e7c33b179b2d4c06146938d261a3c2ab45c58b8a1cda05ac0b50fc12f063a88526977b23e41664bbb8b92412447c92c296772cec1394bb78b7e155a18bc31700ca30421f6c53f17e60fb419d90488de71b9c3798736976b36ec6db83a51b692e860fd889316212e6e30288a700f209525ccc3b11b7d2e5e01f9076972706840d780c6971325542f6803f16512e1606381af1ca12dee7028dd50752378254cc3e707c2098454c4b77918a1a9a5b8d04916a90eee1dd8db696ab202c54c4a05864e1b1c49549fd93fa0bd45024b4fa47a2c425a4c6bf16212d1e02e867b049d2cf691c91fc966b07ec0d2819f118605ea598c57b17e52ca653085ec963f07e45dc864f05ce25542ab4b118ce62b263a38700958b092c495c1fb03ea24aa0bfc1a5033e05fa561c7270e3a1a9a54cd31b197905a60b7816903612a460fd809f0022180486a8ad1128a2d4a542c19f026d298e1ab826d0b262982115c22b1b852986462889a941318ac5044a5591f248e2515c42b0d5615dc4624a0983f616942b7862d128a155a4ffc0db004527de36986d91d6527be44986fe9333228c31a4995933226524eac7710915274e01f889a933f10744cf49cf8e3e1cb431a49c9804e1e043b791c89357037c08d49a598060b324d1c02702a2014c4d0d22f03d1267e2088b4e93371b6436b8f7293333d2420a8b10932b4c944f34993800e18d24c6c56b22650586058802902c2261a4c4c61b0a59261e0148bee80fb01f40114985807e0d1a494c5fb125126061998981171e10745c64983865e29c24c0c41308222ea225fc41315210f562e283d4835312fc0d4431f863e09523dac5b50f691df61ad8b48898f1574263415386a6153c39b40fd81a2054401381530efa03f24bfc49914f125f60a1897b827e008a4bcc9cf082a107c5614225844a3d124bbce510c191eee20e87ba8b0f161c666496f92de107420989d3158e2b0a4b7cac913aa10445638ac4871b0a7c19a838c92db418c2df83ee92d315e400849678ade3bf24b2c047008606c24b1d07d087925862348e3308a2118c7998c0d1e6d257e0b181b0917f22fc4af8e5308c638da4afc44b089a38f245fc8bf1cb125767e5924a92b71a2c35349598d6a0cc421749578ad600b4903921f10f61ebc89948878ade221c92a44e99aae35240908d20809313a4024459589d21652010c4e9004116de27485b692ab13a45c444bd89d212f24a9c4e9173525462748ba08cfb13a433e40e189d203824a7c4e92621016e274805a8c9b13a4326494d89d24c124a5c4e91f012526274932e928f13a4694464f89d2193a454c4e9115125162749142928713a482d489b89d2226a49fc4e91f6d24f62748fea8bb313a42ec493989d23e9a39bc4e90e6d06c627481b08f633d843d8435f83720cb41af9082888313a43268440926f2314354490f9f4a4592391c313053e3072283c5470a7e16ba274c50717be1c8c274890f179d24be0998b9692571f242ab49298bc218d2493c01b04a9054e402881702a5248632085691779035616980d4923b) (ReplayFast.packedGroup 6 0x3584232859f1cc22a947668a250b2616bc6d58bd70ae62ac455787bb109221ac4018a9f11e228843d18b9f2321346623285d79ac2363413f91b71cd24b9c8e08ba914d22acc5578e1f1ff2366a232cd6117b6183c04c82211b1a37fc0038d5720664044809850d1ba234640068d390aca235c3a785b10bae21843fd8fcf1f8e119482c8e011bf637d449f84b712a5355e6b080991bfe08843078ba91aae235c2d88fe49cd309fc8db8cc714a5387e00391b725ce47045298ffd14d22acc19a819f1546456c13a44919d3e124470f4ba9975236aa730caaf1cb710745584a21998202646398a211e1615242c8931b1cb61002510cc731442164498d84011b56396e47c8e5a998326546f54c4ba36e35fa03ec0c3010601f200ecc4b1982007495d4e25a07e369a532ca651c4a118477f4e5b8d1241f4354875317ad337e2b781e31621166683e839b19be16641774e579b56395c6b64e599bd637f41d98dd09caf089c6fe4e539b56355c1168dfc952f164c54b4e51a4120fba726c69305d539260908d269c8f19a447c4e438ae6246271fc913209d38be0178d2a9c2315c434b869d0ce6314a588cc731c22239a532c45d08be38ba334c5c30b8e24fa331cb110e4e299213cc1a504f105260a480488a5f19a4297866299ab403c1674cb9837e408a549c68715252ea666a8d56971b36b43698db095271a1447f497b813e4b72192c7d1080d0c8e1918325049225ea1eac3f507de12ec1ea453f8a9a14fa511cba907410b7616e8a92939305444e44a0f8e7a3002084ccb9021128065008a0f1446106c5c64a0f882e108c5074af799ae12745968af7160938f658e8aff066629da5d4d03100412e3e5958411162522fe45f8ea2970f1d4452fc3e50a4d05060a084c8944b02645c38392940328945d48419171d037e06f8a5e917f185c75246158c2a22fc2338a0094331d4450c45838932160a71cc57712aa1b842f64e378e8e1a9a1b9c4e706e51716713894c8b8317042e24e35800e43741c94a57a2fa295c2088a668edb1f4456344b588ce1db221dc4b5087538ce61e8e30841f083c2c44e31800e25425f2c94917c938ae11091b704fe001c59d835121fe2ca2094c753025138a61aa868b12a938563a38b769c2323145324e05a57e38ea6f0c7470e0530261aa8c08974f2e9c09c4dc9982a31bc6e1c4691241359e85a90490e1133ce34588aa97af2f5c679496d8a8a14f44b640758db2055403a4c738a8a14f42d74c0d9d3e3a6c1d88e9c97af359c57082f7146d2d461678c7305992a6e33987068d4b1c9c38e86a495272d441fa488b91160fd23b5c1a504e915862258f7680e7481c039876b10e9059e2b08166897f2a4c25f8a9a88b33b7422c8ebb08c63b6a22cc45d08b23af229fc53f0bd92cf63e8840c92d3229c13b48dd9ae625a20a9c74f02a517e62d68b3c89a3134446e40cd8bf20332008cd730021177e2ef8bd6972f09ac606490581322e5a46cd20111b11fb634a87ec913b35cc44e4711920a2f0a10fc6c30e21087610f821c9b3706ec81648ff91fe02641104d73a66e08822f2c5e50bbe02641108556928707e44a14d6b8b361cda6b4c503231d30de0db8c369a7f0cc48c34cf9a06a3632455cf1111550a1e143837a841f3f2c1078c02889333e471284491ded33e6222845f1c5125b62a6896c999f0bb4788888e9027204c6674a01889e28047a74cd584523632668c74f03ca18ac6684ca18c5618b42c98ce291833c444604b7da692155a55fc8db0d51297e07181b0920b2ee41118bbe91af168c3a788d71209087e5dc821f044630ea528cabf1dea0e9c780421d843a2ee24fcc74f0d4d24f695e8d7e864f2b441934771854a0c82388c2a70645162e2d6858a890f1dc4243458b8e921c4431885fb11b6162a465c8d119a9185683589f920fe22fa00cc5ad0a66232c00c40999942026484386010e9e4bdc996863714be294204cc74f013218542d68593209e16a43458a5f1226078431a827b8546228a04cd1c304f6026430a85ad0b522a94516893d11e21d3c31a800711463a7417a8aa10546307a49ec6150b5a09ec5168cf9153e470c55280990e9e18ac52f8aa105ea327474e8f0b1d0624f4748461584f634fa04cc74f238609ec0128b7d1f66265c31a8aa5145a2acc54f8aa7000e06fc2088099155e47d48f884a32252139c5558a69155a043430a4b7d84f634fc13d85ad15662df452f8aa096fb16b413d8a2d19f2470c55281bf05ea35a455791f103a2128c87c8aab252e2df26b4d1c304f62a9420892eb154e439c5344cf984f633e269fc74f0c6e2af429988f08d231a4439b4cff83f22ee4568896499af34fc51b454b8662152a660c01d1a9130fe1098cd704211f663008fcc803b00743ec82291ac90876638821d187d165e4b282148103165c306407b80f60204011481599fe28da13dc74f043609ec6608a5f0c6a17ec3d1881523d622f264dc8b905dd297e2d185a923b21a2c3a783550c56255406187a3010a205464d8a5f19c533063a786370bfa09ec34583550c6625543d1881517d109ee3a7926f04362944843827b146e2b3c570837585ee0dd213dc27b194317a4650427ba362359c1ac821b14a2421c66091f1091a35fc13d8f6b14da28c40928ad29983086c52890872362359c1ac8d611ad2359c6bf4a518e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21942974e9d961249845974e9595ba27ac1428b2e9d2309dc59d81a520a90e8e33083a291f7108c47d49a180522682744d27d0a7e0042741c8d3030139fe92d81ab236539ee2de88e69cf329b41428a7e897312e476548b191623ada058c0b11a3539de7c18efe885329cc53e8a7f085226ea73ac00716764a220c4c9e116162bfc58d9073031139ae0038273251139a64f38b2b051a2c124d6c1211a69244e0e089ac84df09bc96e468f8a8e1a3c489419183223aa270fc71f1c3d1ee601587b89cb336cc6d084511b5137a6349880c80e334540388de880ef101c03b84089517202c2048607074128567d291231515281e50a8413140d38862038409008639c222aced71c4211547704e579daa3b3c2268eca98bf227413881a518bd0296052840c98533adc6058e62890f1e4c5fb84868cc3008c0528c2883d719840f54e538a76492a724d3171b05391e2318c0a9c571d44836453ba16a14ea470d2a3014e02ac1ce42af913a0abc708453b91c24c6c29d92c49c5338042288df49c4f22748758e118b0a09c26e9c8e1224532c675c8ec1089a3af25e4c02f1a412e2e0b6890a952b1d047d84a8b8812101c0548e6c91c342d498d889d250609c21dac58504e90ec672c83b111c20ed46e648e1876237ba052c0a511c12a1e021840c84c71c8413149bf8e3e32c21d8c3b1076e374a0b6c16d02ca06c2328c6e50ca22e2a2b0c8930e05150654a8a87137e062454544458e3a4692221c4a307390c861908443088a118c7084445888615847aa4321979215047ab84451ef109e60fd821f0642229c13c44398872389c5654e1f8e4e1cb439886909c2311347a545878b0e489a18fc065063d249e2e3831d124e19f26ffc55d099137f61a8835724c631c26f1c23b201d376e0098c108293288c00980150291355e44987009787136c6074bb1988e238c5d842dd8d12407a05cc0b905ba02641108abd21912df64e68a72942f128c7c44a11937e284426b8a1685bb16b405c82dd16fa168c1b5856f0c561d5404c82210bc233b459d8ce317ad2df605c82dd06d615bc3158755013208842f08ced1676498c6bf42dd81721d542d686350b52168c5e18b7d05b9346668c84511bd20e946ed4d19998237ca5bec099044224a44e78b7c897b11ec25e4cdf94a236aa66ec3a51a612f4e9228d4897870dac05cc0b9166f02641108abd1e050e561ca84a48a4b29142928b08945f07143bb87e0939b289c17a8a6e8eaf1d5c4d849afa37a3c8c36b8f1c928b251452049998e7a2cdc28b4821863a20824a2cb0505ea2baa3abd27313b9106653e89bb083229d205cc0b90e9e02641108c1f054622f471485a9133102e605c871106a216b404c8bc3145e1d5c20f8bd28eaf26bc4e6442b9d663ac43698eac817302e43ab862b0b5a0264110842b0d36054c59d9263153d1d5e3a786350b5a02e416ec007153d02e63a785ad08561a8434d8757066a470497385a91ac2026411080b90b9a18ac4aa88bd0c9a0b7466e850d19be35744a24cdf9c4a279c4f589db0a9626ea66ec5ad1ac2337a16ec757066a4704307900f19b902e604c82210c6a3ecc2fd80070172337c80982b300160b7266fc60f19bb007447740b980d6404400e80b899830e946f146538ca62862490cd3908d23802458ce1b1d2e248476a42dd85ba22c2625d21519ba31aa5f2c41f138d2f2e327894d059502e655789c7154e29a405c8ab281bf0b2c06f88b4975306dc4db49ad838a06ec4d64b73806235224c5c98b1e352db62b38bcb03e12c466d98d2b08aa36a2565c64d08712866164925f059d235e1148d528b03012c4604465a4ba10020b3c16708ca28620b3c16711ae1194639899111cd119646b8099044211942c04a9f97ae35fa232c0990442059c3aa88d70ade168c7a3836b243a067c232827524c635fc5eb8e2919c5288601c8e7c91af235c5108a1982ce0dac3a88a1917ae4a646254a218c66235e0b3836b144240cc2b988d70b5e164c00e8ab1101246dc4e38a2b8842362246bc1670eaa18d404c82210bf6235a510ca2102ce0dac40491b719f128860b387550c6a001c67c494594762aa417b8ae491e7418c4a29048860b341c0388d8a85ff0bfc18281ec892335fc72484909043171c3654599a63616622c0c5e1145513a60f18e4688cb16fc46b41f78272282a0b3c46508563584355903d173a196433981f7155e28b45588aa915661d040e084d925ea213c3f88e61144223cc0568e5906fa0e142c0882100762db407a8dfd02ce40cc2744a21955228b45b992e7154229a44a0c10b052123ce5528673156628b48db89c71d3e12442028bd705862a8c345882e83ef11943558b9d207a2de46b08bdb1ca6395c81981f700122f943a98f1917ae2b2c8ba894088571194215874f16f240f44a48dab17ae10ac307846525ce1d5c8e0833511de36ac6c6822f1bf923be4778aaf11e629a45598aa3226a366a215c4650856175e3448e3a88cb11942b78d6117b628847088cdf0f9e2a7c2eb90dd07263a7c5eb879f1621175e51085d6953f28846b08bdb08ca38443e78beb19be15bc8ec91c10ea649f44a48a971c563632510cd6117b611942b780990c5618b411085a311ae33042a685bd12aa202c1928689252111966b084651a32476451085750b5e164c5128d8c944335845d48d1923b2) (ReplayFast.packedGroup 6 0x4b8c09c424386d629cc0df810714f2026453f824314d20be41448cb906ef1fac3c48127821a1264093424386d629cc0838a79021a03145ae820303f229bc4e684990d06476c3ea882d251a0ff2083c4a3020e20244dd4107848629fc25186890ea20314210921d0a521484387819f034229cc26584250e6e0a3408386b1096e29d453d880b078212b441a88391f321fc441b8cb914da27348e58166820f1fcc1bb8387020e2732121c8cf018a128c3448751243a148438781a10e6e090c32886348487054c81e4225a00229ca062c7350e42089478d8a7d144e090c53a85ff0c0e29fc21089bb03a24a645a590cd014244541b980c5091a29e453b84cb150229ec204810d084e0e1c60e84730256209c4199096848710542098f16844b089453e850104860ff687d8a748487289c1128a7d0806128c53c848d07fa167c1218a7f000e17bc0868b450ffe200438688690c4d1406513822514fa100c2518a79021a123400389bb037a140453a85598126399c3b287728a0326ec1128a7d07fa167c1218a7f0c1629b43bd841986d629ca201c3fd0b3e289c1218a7f044a29f420189bb037a10643058a6d0ef614a45394419937629fc00385ef14ea1f047338a730ef21d64437862709e61cec5404403844a202453e43fd944e0ff43028a6d0c0629d4112840314f90ff6513822514fa0ff4304860714da29d4201c2dd16f229e4246810d18820e2453b8811019a20a44dd8473084e0dcc53d43fd919e2952121c22514fa001c2f780990bfe18044dd8a7514da024c51381bd1cce1dcc4078c4107fa29e41c384a30ab108962878a2714fa29dc2878007093a100c4dd824314fe17fc1128a75141e2a02201c09914fe1064250840288330264782440383821d0428780070e5217bc39692d5223621242e6886b0c4e167c8ec8a731dea0dec19589cd169e20bc4c18a8084871d0400392c910923e641218a6d0c16300453a424388460704830422594fa12740e08007119e02642ff85fb0bfa26ec20c8a750126236c05d8f991092090c28a40c5944e29dc1e68a7b0bfe29fc00387210e5a127c06284e123c2433429384a314e626ec0ce8a790e86454c210842714de3b2c21e82ec818b289c201860b14da17fc53f800707be13cc540873b044a167c06289bb084202440de8c76844b17fc53f84f315021cec1e68a7b0d660f5c265850107fe182c536834f0c06181c39085ef1e3208943f284a310b229e43418b9b14dd3c6653b83d709e6089454084a31e3229e278dcf05083e3c4a78cc3c1079a29ec359915e9e2f29fc789c0991375200e01980c28fbf1f7c8684283850646e44014abf8e8e23f42f18abe96af1e5c141927083d715ac0f54b4d800e2ca24cfc099160e1e5e04c879689c7026452b82e105ea267c04c8a5705ea2d345ab44118822138a4eac68913a92dae169853096c3215c77480f5116d160e57e8acf15c2160c5804b45893243124c7cb6116d6263c5a24f118ade29824b1c2310171161e4b185869e1713e40c14a87a4962a1c10c4ba3974629a2784c74b09e617ac2b04f0789f21c1a5c1c71f17052d7e20e8b5e98ab094c12785c724852b2658290d91655245648a828312651a960fd8c550d4a23f45644f05883a29fa739c3e71ce53c0602e91649df3006c1528c109deb29f49058a729de71ca436890dc9dc72b745848283165d1b3e3678b06916f22dc5394e35813238d2770c09914ad27de36b89f71dc53b7e76f86d51dc1208632788210e6d3bae9158b089dd302649634edd850629b41968acc9c6b001c57f8b1b16ba0a0c569418189f20602464c7210e521c02224c4491191373e3d992509b9300841d04447888e373a65fcdc9190d329e21e82cc96172c6c2098b0a988b026471a499d933a3f2a5bdcca7047922de45b8a7e877725d41dd8a47197e31145bd4ecd9d9a136c26c8a8090af215c58d4edb8ce617ac75e409587c202544054ed79dd63bc42288ee89da3078402580229d9b2cb426f8a7c9d7f4a4c95087d0984b30946544af395fa29d41968af29d7b07ec4498de09c3f387c245472f8e5e364a2afc5630abd3ad61d892110a913ace53592111571372e6bc90391b953ac617482ed0b36429271cc7270e3a38e25a6c413169912d62b184b497ab05442724a13a39a284a322c64517a929363228a4d037a280a752cab309ba2aba5d4c1b5175129363228bd5149935c639e851a8e5f35c46c08d950e5e35f2547c007151e4a22751c20323253a7e003928906ae1cda00fcb0115c22c0c00f8af097ab07145ea4e81825a38c430a4e2188c6112c76c4273a16e2ffc1394caf95ba29b4566854b15b128a66578a289383362446bc8d71b4d134e26989c09ad7489c1058c029ad3084c7e690311ad52ad61408ab4816337b40588d8e99db3b5c2288ee093f323144fc49fd93fa26e25f4c5a917d12e6e3cf8b9a958b078c56249698e1238823a6cd7312d101a603f80688ca316ec32842dd8ea20b7219bc3370e992e5e0d28b9684df170c13749ff83ca27fa5dbc1e3176d24ce1108099126502f639e80bc971302645c44bbb83c62eea4bbcb9312ed298e0f08a6297d31d3c67640b5894202d25cdc68b17d12b165cd8e80940b2b145024b1f83ca2c7a675c34d1ad130ae3a38cea964b0a9c1914a13965a2c9426b8a7c91f730ac47d8a128a5f)) (q (ReplayFast.packedGroup 6 0x2c9c39f81c30216141417a813513a1041e1a4828d1362277c4ec89e50eae276c08581bf0a0a04d42ea40d3946e2c245788afd160e27745818ae1037a1ad42f9841b026a1cec8c28ceb0d562c142518b00818b180483b405592620f9c1f4900f0af635cc02a8007114e19bc13183451fb24a1c1188ec280ab00d46918275076a3f640cf8345026d013e51380d314fe013c53e801915021cf40e0841d0fc2213c3f88055018a29a43e280cd044a29b2062c05523b2047c08380d3018a29cc45b89cd02531a2c8bc411f820e01540278a7d00322a0439e80d314fe10743f0884f0fe2211c3e984a103820314467811f14e622dc5ba8b5d21ba0cac19781f9040e080c5388a6f0496042c16f88f9192a0a540784107809e29f400c8a810e7a034c53f841d0fc2213c3f8811f14e6041c65c411fa3b20152083c04f14fa006454080d314fe107425088cf14e63bd44e6832b065e1a2c5388a89105e1b1c105871d17be2e6a02ac055009e29f40e089bb01a629fc20e801915021cf43f088491f32074c42187dd108e200425084ff018a041c1468a732312294c3a98ffd14de0cac0cf834d25be09d411f833514e21ad418582d710aa17cc3098a75077a0e1c0a4410780aa013c53e81c11376034c53f841d00322a0439e87e110923e640e988430fba128408f8c01017629d40c78ea3216a273411f8a730ea64cac1b38a7106560c3a02ac9bb009e29f400c8a810e7a034c53f841d0fc221244358f99108e20042508a6900aa16840c2892d0c460c1c1df8fcf011a1ee2069c04f14fa0064540873d013226ec083825f01a612843f0811f25be210c5d18a6f0fba04a208fc73d1202453c0c9818d032a047a12fc28714f21a243a7804f020e29f400c8a810e7a070406284a10fc2211443b825f06fe196453b8ecd23fa17344cc86db0d6a29ec7f48a7084bf013c53e801915021cf408387e110861f7404c89bb094229a4121825e850f013c0838099137629f400c8a810e7a070408684970a36210c3ee80d314d2090c786825f94e60bdc5378129871a29c4062874f129229a44678a5300ae04a45d6832b0f62164c14a85a90aba3fb453d41499d46359c4e6932b14e5034e0628f3c8033013c53e80c5119e29dc24e80d3137605248e08a73048629a400c8429139a03de07b8bec84870be414341d394da39e483041859376086c0278a7d093a070453f80550e824b245909131124a16844218849070e29b453a89a710623e643848715125a0f041e6818f14f613342594149809e041e78d8a7c81a729dc0278a7d1e3640940278a7d013229fc3a087e1109e1fc442387d3093a070406288cf14e60334534874701a63fc44e6894901ef1ae435d88d517dd034e04c80c5119e22dc1ab809f16ba080c1038a6f06ea042c171889b0b56095a066c28905f20d8a027c36b048629b40838a79021a031453981d31376013c06680d3259e1e143c488250fd611dc946825f070e29d439f840d1502067c87740d3820e25fa066c04f048629b40838a7903a626ec386825f0fd61e24059c10d09324b3a027c10714f205240c281d313761d440df824314da031446689cd05f20d544a48a69129a19cc53b8a81019a29d405987ef0fce013c3bc87bd0e3220dc448842103f229fc60f85ad206e327c14f903111fd02ce39f80c51292233c1b08405065629c45448bdf0d8e082c5cd404f893202440df834f021a140c3f587ef0f1220a43bc8199024611d423b80b301ee0e4402780d30ed1074e04c8a7f0e8606fc0c2810714f2074c53482f906ee0d8a0e9c149013229fc0838a790ce629dc1218a6d018a074c4e6868b19860a0453a8413037e0ee2140c75112920d5420590cd158e12ec8ba8a2315120c5460f41d3820e29e424c809914fe1d0c0df818503a60d8a0c2c24314da0dac53988b705023c4a0a4c243029226ec04c818523b222da0c2c1491376026453f8751020e29e406281851586252453783750a8629d40e89121170e33a20c2c1491376041c53c8a7709260614345869b1b560dd68ec8b7c830b05244dd80990ea229dc1218107018a06145348c730a0e1c4439b8375175610f41fe82f914e60e3481283730d950ff658892251cb10dd65348a6d14de413c1ba4185813229fc53c8a770926476453981bf030a273465c81d3a18e43c20c2ca730b4e16ac53b8a79018a233c1aa894911362f7c2ae8a8114e20d1c53d8acb065e109c6de4149848606145368091037a02b43a8810714f229dc249810d018a033453a8149259e1e2c7cc80bb084229fc64f840314f616b42138dfd159636a20a4ca77048629b40838a79019a29d43a880c5119e0ff42108a7f193e100c2d685a90b4629a40b382f905ee1c442ec869b14e629bc449854f03a6338c0a485c1080d100e3538a930c5d0ff653b824314da041c53c80cd14ea061404881bd0ea2124c08680c501761dd43c4880102460ff41df859f158625244e6841887fb29dc062846908a6327c6708acb1ecd06165368e7905020614539424387fa0dac5398357018a233c12189cd04061a2c3a88cf7183e1cdc73f85c711aa1a9c15d82388487041c53c849907fa090c4dd836b14e6043406292cf0f121fac3cd8f3d14fd0ff612189bb06d629cc0df810714f204345348ba305f2126496787850f161e244128f990fd61efc1b18a750e1a) (ReplayFast.packedGroup 6 0x2940ba82c501aa4ca407d9223053211641848b1c8533411c05c928881ab015406a40fb8066058c07f816b0442032c07d40d581aa00cc80780ff02d6058c11080cb047603ee4b280fa81ab0afc8238163057219ec80783e7014a08c41fe8e7519f102960b1817505720afc1628221019602942ba850d046248944b180d50532140c2d38ebc81ab03fc0b58163019600cc46180d51152384214cc963208e2d1c9448298861310ac4fb8ede8533363c3978d9508c6360a052c0cb02c605ac019822101fe01fc01189651bc6032c0b1816b0066088407f807f004625940ba829907b62f04052429987d608ec819428f822a0ba2052c0cb02c605ac019822101fe01fc0118965017207bc16292e72512012491c80a5048b282c6c44201840239dc78f420184023c542288efa84033e0c2268ef683df08840b580cb02c603fc15c82bf0066035407dc07f004503564b283090e2e2362065c62300d618a406581ef172609141ef82bf242a03ec376860706ae0d441f4928918ea321c6378c57190a31ec2b483030daa1ed2065c0cb03ce0a3a065c1e7043a01ac31480fb0dda08043d687fb0f4a03240b9860700660a645dc8bf70206309406585311b3a0354677453180622ee42288b6b191d14ae643845118fd0a3e314806b0c5d091603586290dda181c388828f03de09146438e47190109160358629051e07bc3768607006619340b982450a56118c2258bf719dd14ae0358629051e07bc3888c0b0dd9091690a8bb90c521bb429587a51f4200c4388806b01f6181c67e8c9318ca096c3e58cdb07c233ec2da8ca3048a0b4c00285308c9b18a4035828f0c5f181c07d82c8851f18bc90a806b0c5203ec3038bb90e560d4c3928357057e1c0c1478c711952326462d8c890dae096c1818b38851f48545dc835306aa0a3c6438c6f18ae31d416983030dae2d0a147d21517720d541a8828f05a62f8c12d8c6d18ba1b5c3be428f99160a3c62c462fa42a319464082bf19460a3c6594629972618bc311835706a218a4275860707b6321c1be872b0e6a06bc3928e7307ca49ec63e880b19021b4c500462f8e4a068452f4629977207e4912823a8c471cd439286370c272ee40fc92250171181e162860706aa0d445eb8607177207e41ab835106c631c2303cbb903f208ca2fec9af1de23bb43698eee8bab24245488b2c8b4b127c0924543805e1f322a0c7350e421cb43158ca48a5f238409c451b806a0b3a204c40704de1022282d2230479140e351869b194914062b48666899b3b744b844bb8b6a3f747e944b9836a06e451b4349869a0d2457044b793560b32259c2a30d1d11de2e3847f11361574410881288e71d4c618442983f619cc465441b85c62d3a20cc10d036a135406280f50c51102e8ba8139150d10160058ab687fb16b40b343eda60e376c54b43b9875636121c8cfc70a5e1fe21bfc23112310dde08c8e5286eb08bc7b24363944a498a191c007064609fc8db836304ea067c7fe4363864646dc13f800706c632ec59d43638a7e49f45db85790b7e239c19191b704fe001c1358cbb16e10c8e00380c307c20f9c19185bf235e239c04f8b5516b90c8e061900f17262b4493e8c4506c600741914363800e311486e81cf0b2d0c8e003808507c20fa4027826123c23a946108dec863b1ad41988b90861f014c7d5914b22790b8e0fd87470b4e16ac6ab42af8e3e2a32143c813042e02e213cc6ff044a1aec35c88d484bf32c47108cec844b2b0c37f41d3805248fc89b41958052341a0c2ca1905920a9418e88a0829308f40b34143805e15a440d413780fe223a069c4a10f75031609990be814f029c59d86010af603146b988a70cde1ca439080d30e0613e41f186091e12001c396919300aa0d5c09b803905722a7209bc6cd0cde0b2c32a8e8111f6047e75b8ed50972382a069c57b014e2cec0628d73114e19bc00387290e421cb4184805505661bf432b80d304e2067c051811f206622d42938435094a1f3a08fc2bf0af635cc15986fd068a0d0419588a70cde388c08f8137092228ea09bc57b1ae616e4726860123261734246923920a2428c91c859f04e2022c30085ef232607cc7138541136a29740db91dd131d047e7508e171c123a6c749887d1d4d034e2bd8d73014e2cec45380c50c02015491186fd07d9029e2bd80a7007a034c159833b01722cc462f40d3814e00f401c857b1ae602e4069827905962fcc33788a71d21034e053803d017200e42bd80d305760a9c44e8bf3063a3782069cd7306ae034c15388a7113a2fcc47e895081a709e416586f717e5029e2bd8d7306ae0abc05387210e52229c062826f0cde0a9c19d870308e20c8c0d18b8b0595029e2bd82af049239f48c9805506ae236413b813f1df206ac2388b31014e0afc19c80e901a623fc21b864d0eaa488c4b540d391b215ec1578ef9027e39f42388b310b4a08ea053c57b055e16fc46c813f08e22cc4504823a80ab15ec6b9900f006a029c02a8b530b7e017435f833b020e325c7ec83e9158a034a083c205040e2c942ab40a7a01e4cb405340d39676236413b83391509029e2bd80c51a4600d48078d730b9a17b492a927d1d1214fc5f983e70b7a2dfc7d283e9011606940cf8585014e22747ec84c7026e050c118820325ce0cac16080d31d860d240838b2f13d2290c5898af915da))) (q (q (ReplayFast.packedGroup 6 0x19441b985610d462b2a045c08b02ae08ec8ec8a25153d055e045809f0dd1022e15981df006a22b404e80a1013e06ac0cf875f1d62082c7e58c4e804b0afc0ef8035115a03fc0cf8365058a037406d80eb013e026c0d2809900d62dbc33d80250116091c04c8971009e13345788eeb02621c1c88a84cb152a2b22045cea91e523cc442b8451089a3c941f28f2a804b067c1b281df006a22b407f804f0972027c0d280db0cf60b1406e80eb0142022c04c806b004a05ec0c08ee910ae06840d3861b15b62be41a7813102ad069e79d8f3312c211343dd41a1821604340d0861b1b8906865918fcb15d906060cf80a106ca077c01a88ad01fe027c0d280db0cf636040bdc09915e6104c4b8414f84624042087c29b196d034637f89bd1451032e5df81af03420d5c1a8810f0196031c27540cb977207e406880cb0469043e29880d181a202640bd8bbe81a3032c5df8bb903f206bc0d0835706a2031c11984ea8197488c06586ed01a20ecc63e40cb81a2167c39587250e620d4406585311d3d032e04c87cd00d6032c0ff921501a2167c5dc8357021e316c12d8c9d0c3a2b6a087c35106ae3ba45dc8355021e2d5c5e38acf0576096c62c40d18e560d4c39a87250e620d5c1a8814f01a206046339215225a18c48058e9e83032e4c0bdc357177207e41a881d706c503460a780d10dda2ee41a9835506ae31d462b925318f644b490a8251049e32145f8854d00360ac4637817b05a631c20bdc35306aa0d4456f8ae1065a0cbc187414f977e06040688bb906a606840d3835706a2096c0a78acd159e0cb4197804f103e2b720a7c14f01a214ac65a414f830203445dc81f906a606840d3835706a207fc035817b009e053c12d8363159a2b3c1968cb52016075e2d6928883030344376835306a2032c181821d0302320c63a8c3b17e2184c2b68c2d03ae01443d6876f227a052c4b8842118f906060658bb906a606840d3835706a2096c5668acf0a860cb4197804f03022b722a1c0cb06ae0d4465a900b0c264a22181c0cb01a20ae41818543196a322c80585691931150e5dc80d10606096c065872b06a61c941ab8351058a2b342a18acf0e0613e43ba430385722ee41a9835518ea31bc181866718e1150e0688bb906a60d5c1a8825b159e2b3456e832f0a85053e0a78c148ccf0b4c56f45438cce32d2068c7f101a2150c3e54667a016199a3e5c1ff00d6402c5dc81f90e6a1c941ab835106c61c349444667977207e41ab835106c6258c944456997720d541ab835104460b4c4f6896315762ad44e545438f960344295cbb903f21cac392873106ae0d441b1896317263a7a087c35106ae3ba45dc835505a62d5c57040d18fe230543e586670dda0d4c1a89229056e31fc2958c8701a215a47e387f910ca150c087814b0d9a0d1a333cc150dda1fcc61d924f248a321c35086668fe71bb41608cbe8fe32efc06587cda0161cac392873106a23a7c5dc81f901711f2e3e58bb903f20d5c1a88c83046a0d8a3e5c2c1178d1f1632490568883069409e84408f83164c71f468f83c2228c300868f0fb11efe1f381828d0311a43408fce8f773c9c1f28f368f7337041eb8db8848f3a5c7458ed3048e3b523dac6d50ac62432333c6ed08be2f6a2afc6670a6e157a0a7c14f18e91e6e04c8b608c8f191c69a478b99ba34d2333c5630cce42747e742478daa158c2da8b4110b63e840648641048d1e1650889c509aa287a317c62f1aa5099e2fa82668efb3b6c54d4775865a013a001c00303e11c467ff90a48aab1e7c38840cd837e0332062c4d50189142e2aa850a8e3f1c7438f477183a22e1a3b4c0cb1151145e26c8516827f04fc3b84645949a143c322476583762ea2346c0990d191d66019808909ff05ac065895e81bf037c16740bd89fe02f2397c1e11941121e41d8486897b12f461a472183f63a0a37dc6fb1c51142e2a3850a88cb1644232471f8e52249a107c20f20f91c5e1aa8e32879b0f3413046df89ba1d0409986b3125e186c36f47118d1622ca386c5ad0c6d145e0e0849d0a2d1b5e33986d68dff06d40db81b913651bd66a98ce71a9d1b5e3a584f30dea1b5c38146f589e61afc20246db889a34da36bc33b080b2d4c824840518211b2e4a38abe8d1b1b5c36585bf0d1a059c4bd80c703361b6c5f98c97040e2edc3e48bcc8db71b5c5e78bf28daf1a342df85790af617ac36b8cf88d1b1b6c0618b530d7e1b2c04f868d000e09dc1ab85d915311b6e34685bf16621b5e473823d06451a7e98782c88d1b1b5c2f586cb0dae030c02a83e70db60fa434f868d0a0e3b0a34fc1e30b7e23145a986bf0d960d5c34f826d0de6378236dc5bf047a08cc2b78a628daf2fcc2bc85bf11ce3b0a365d1af01851a7e2bb867317e51a3604f874c8d074bfc81446558fa20982328d219171d104620892e10ca1104604c84108ca30264595464d809e3b3458e84dd163108b674c8eaf045a397a323cd3d076634ba317c02d1a6918a68c9859d0271188e1668ba5244d0dfe2ba837e8793129c1e446078bb2059a2b0c4a3257d14c639287350c6d142e34686f488b306940cf817c8857060c02743a18aee012c2ce83a108fa0e7c92681e10d3e25542ab86470c96142c305895c853306ac1768bfe83df16b435185a70ac2140a07dd0510a91029605280d58f2645fa052c2bf03de) (ReplayFast.packedGroup 6 0x16b448b87c682d31d1c13c40118af6004202ac4f9068a4ca4131816900aa3e1c0c182750572025c2024169810e13e41a28263137e45e40b482ce82af055c20f84211655146e76a8e631c163b1c2b581d289e3178c2c88666826f12e410b4087810e0304110844f1439021e0438345026e3c2c3a483450a1a489416480b90b2610a431582b10bc904de1a28f070ade021c060822102ce141c639896709f20d1427b84a50e8e13c43024087810e0d140608137014a05d40b4c0ff059242446f04137868a0b3c8078f06810f0d140608221026e06940cf8087103e01641a281751a5226fc02188c0826f0d1409b80330a3504de06082210e9a234c09b834502d206c4994816b19a91d361a280c1002604540b49329201e1d641674737891a381239ac915002d104687384108e632abc595828916091cae5168aaf1f7a2a821c5c74125b20e2a392c00707fa449a38fc6a107f91bfe1f386ff1d8a3c0a37fc74f013208842d685a307fa18ac1f3869b02a60d8c5a9854301720a6413a87c0861f15c418785568de730e47294675915e15c433a85568ddb15dc37585e30042155a2c4d31b0b1119d62dd825a852715ac14946098946278a302c1831f16417c70f44558b8e0d4a227c8fd04ad089e277899d0949049e0c9824e81bf235481e40cd889e037c554809916361d0c51d80cd0fde212c3f58789037e0be409380d3162e2d2c58c40df889e005c56980df044e001c86e83591c6a026458d820304da1a341388f0e844f35fc1138455204d089e33686750ce605bc1134455a68609c206fc0c3002e113c56991ff06b2405c4b980df013218141018b1b14762c64138845516e918167ff8359013e464c5ae8e3525fa08ec69286cb109a1cb4394874d006a0a9c32b8bf7256222c42718d7e84e32b9417a8a3a81bf0d6419580df16ba09c430486051c7a1bb409d892b0d951bb61ac8e3d0392027c97e902681bf0cac04f8207040a1bb40e492af039234a406f46ed86560d6471e904d0d7e24c4346824b185509c604f8b5d04e21a3446446e997a2133a365c09f16ba31a413844558fde212c069444fa3b22bfa03bc67300ed0896119816680ef08949048076888311542208e1d089a350203bc4f30d96113c03b46db800e09d494446cb844a1b2c1ec8baf199a488c90482cc8d970894279874b11ea3184602835680ef01dc27986db0a4341a412b40778d961d2c27986e9222a13dc98482250a4248942519223070a0b341678009001a0cec908835124b217341ec807703111ba65f7874b09e6149c0ce82250dd2445411086ed0bc637a47218cc48ddb41a44f7859305dd1ba688a822109e61d2c2f486e920d227bc2938593233d1ba63c78b688db708941c280090d9613cc984874b222a0f6494285210a4e128c0cf8a8b013a3622365c74b0f1e2d6a04ec09d140d113e6fb8d410db634ea112c5eb09e61d2c2be85730449110622a844f08ce3b62065c0cb08811a4606586ca88ef032c23b467d81964bba33dc0cb1271140e065850283df032c0f7466981962d32333c0cb1e21193e0658dc88873032c21c463981962dea2cbc0cb0b2d184e0658d688c0f032c5c5416d819605b225ec0cb097917660658aca82d3032c0b445d581961c7a06fc0cb01bd17260658bca8b8b032c61a44e9819613a22e0c0cb0cd116de0658e388b2b032c718456d8196274a2b4c0cb0b81157e06585c48a87032c668453181961bca295c0cb0d21147e065851e8a13032c63c44eb8196305a267c0cb14c113360658b288973032c4b2445f81962e22024c0cb0091102606585948043032c0104365819616da1b1c0cb12a90d5e065895286ab032c4a84353819617621a8c0cb0cf9038606580e08633032c4a7405b8196016a187c0cb12990c0e065894a85d3032c4a342b18196193a155c0cb0a110a6e065889a84b7032c49f425381961cda0d8c0cb0361078e1468423241505be12d823d0196096c15d805d006a155416282c103c608ec5298705172e094c2a285c70b9216dc14d85bf19b2315412582050556172c833816f07ca243c1589285141617547b48af71e550ac62488cd71a5a3ab4755845b099d05be065805d006a078c12d82b102de226447b42b195724a146b085d51bf50aae0f188d311bd0a6e02e82c1057600d431c829b15a22dba14dc0cb04b6017411d870504a6171c2db82c114a6092c123922310e1094e0f18253040e23e212dc0cb0536078c12d429b8d42059a136c0cb04da165212dc6690cda23520a0c4fb07be0502078c2950cb203c2128c4dd037642648038850849f06f405d4247809e08d65998eea845f26b46f54227914e4372111c0cb0c0d08760da92d283ff00341558cce83af418c31488e2835f117422f8d40834f1b542af41a18342069c6b782231279069e0d0822f127906866b18d91044e24f20c5c0cb0ade1a7434b85a712aa236c62941819b7e36dc1d38db482f704e4471840882af3e6c4f440fb83f61a2c5448be7105e082c33a866d1701027620a818a81370a34868408b915e48e2012d223033e3ff4045809d014203ec0d582b30116404411882e90aea077c01a88ad004a069407482c1013a028490981571b4e032c04f860d1dd2001c04d8b570d36169c2ec8df31be22b3c4e9831917be2c246bd83470da6096c0bc8e8482af032c30680070132)) (q (ReplayFast.packedGroup 6 0x9fc4e3819f03960a54195831504ea108c0278aa3047e0bea13dc085042628b40858085042647045299333069602141098ab3145a070412a87410a1e09cc9738ffd009e073c6cd81311d4a0cc44e3884302be02bc0bf4273891a059a12ac08506d609541398085156245040b3848d17f223ba139d1c101090956109808584aa02645128c4504e60e4c135825902ce1234177827b0e6202145838ab105f20a1c57c91f7009e393c0664287850e47fc027428781324bac597833b1691021612a8099072609640668255013209ec398841d010a0c3c1448255013209ec39882ef144a0e4c622826b238e2c340278e4f15462e7c5eb872a810b0bbc12a809904f61cc418780d3108a401420e806b010a013c14384db06b64c4a187c25501320e4c187901716090c3e0b3825504e6311400380c30f460c3c5eb8b9f228a1a2c3518c4a861f09540618aa5083a0c3c80889c0864702640cd81c90d9e4b6c4b8430f84aa09cc78742ef84aa026451b8a2d0512290a143c0f509b60e2a13dc2550132405c1c9425584aa46dc9318735000e1d3c78185a325ee177c1fe83530a9e16ec59d919107da150c7438995100e41b40ce8347048e149c1f18bb484ab46dc12a92f724c5095613d8255236d09ee8db80071e0509ce3468c4484ab15bc39a8007013217842f492630b4623145f4854316760fb414c8813216e044412a8da70016032c80983472351085620e92d48427086c1098215034209cc3d88f8f0ea630fc9958d6684e708544ad8bad05763d8210ac21304361d4c10a8221000e3fec0cf827304f616a42d18fb30bd224a48548ce317d2184c113427b8436085413f8273800e084c10d87531ff606741b38ba71292301c8c8424d8d2e15a41874215842602847f94213842a084c3a98992844f086c05c903300390856109821b0ea649bc1b5836704fe282c6f888d71b4e0dd46638dee8427084c10d91c10645084e04c821b0ea6001c392931d0c6e0dac7fd869b0b4626540ce836311ae150c809903300120a1a107ccc11bad08360e181bd146d06a63bc824e8307032c59b41159eda1b547b740cb8b5a060c05c8593013208840b3869b035216a42d681830172026411080cb114603fe151868e819716b404c81670d4204542d4874f01fe45040c180b90b2608844a4855d041a085489192630b2e00244ce80cb202604b4202420d830602e42c985a90e9e252410685ad0132059c34d822102a61d3c4a480ff030602e42c98807053209d42e38c6b044d083658f9234822b16b40c180b90b26026411081670d3604540d4c2130fb22a5c98a822302a6469a08ac5ad02ce07340ce81830172201c25282a30b521d3c2c985ad0132088445188bd129215742e38dd3133903fe2d681830172164c07f82130fb22a5c98a84e90a1a088c2ea869e81ff04042d681830172164c07f874f0b520264110868b02ce0454300820d076a094c1268477041e09ca08ac5ad0132060c05c868b02ce1a8428681010b2603fc452874f20ba16a410a87c124c6045430381a904be1012139d1290949060e2b992090b5a059c34d874f20ba060c2d185ad04e60f941778bd684e74ac40c185ad0e9e41745068cc517ad060e2d1874f0b5a4ac413d82130fb21abc139931507fa0f8c9128353261e060a13dd2250d161d3c2b985ad0132088413d874f0b5a40cc2e2427ba5ee18d413d87c08c430434978460584120a3a20ac10d037a105219cd1bf0672296a2f2cbdf207902a640580a911d515664688352882b10542ac451d8bd6178c374442d8d1a4372001c56b0c7e1474254887310f6205c3d78003085917161fe871f0d360b341b1854288ab115446a4283960a0a0c56c42ef844e0bba2c0c0130b01161e28f8168844f283423f84f5044d0e3e1c786491055146e14c90b689af1bfc319420d841a33ca25ec7270d12193a244ca131ed1120e8ba8232874f0e9c69c427d8a6e09f20d4c0990442039c60185fb035111ee3d585370ec10d5e0168482835312f42e28357098e11ec0d44483931a1eb43c087a5102e122424184d71f890a4e149898c89e3039c16643a79a5e0e9c69844059a8a49146c142e785ce08ca1a2c3cf06490d0e6c18c0b1a890cf604c82211145005e12c8017114d09e6310904484c718847d1414d8c4205320ccc62124050646310819882ff18843b341438c421e72060c6210e3502563108854810f1bbc371825280ab19cc02a40698cde19dc3e8405589f201a402a8345059d0156994806900aa0d143df4055868a01a404382631c4601540c880c109ee1b340a5818302fe0b2c91385e9012a23ec70d8ed51d6e050c765426380aa03041a185e925110646825833d235e060a043d3290af601a40438345137e2f642f1880c80d301a4994409793fe333a034c34504c6015404b912d0322021c0608221080a13c4202806904f11016206840707c23e1a13cc23d007203fc768823a812f064402a80870182088404b904b067a0ae48d788e304c63e1c20784f1047906460608055068609e49448087043613dc0a58191012e412c15c91af235a01345058e631342382a0c8c0c100aa0d0c13c9289010e13dc0a5912d0bc617ac1a2810117ea282c20282b91d6e3b54767819108c62bd2202c21b0592101428d8a0b1cad146e6b58586880b23ec61483d907ce146a13cc0870e92) (q (ReplayFast.packedGroup 6 0x25cc06990850e8e102417185ab0b0e224c1a986790bae12f46d5899f128a1d0410a884304e64aa4700812f03d6184431e809481a7027c12b8a4b1435027e04f90171482291412c80cd09b202148ec8a37038e0264521873b0032001c86e823f16ba08146b98ad10f4647fc061804f102a01ac69180830046034c51e8e3b091e42240af8a3f108e04c44148a350f32109426240d394820264521841d009e4cd48d58e8f108a28d40759005054a03a46288433147d02fe10991a706a5027e042800716ba081486e809f01a603940e480be81cb001c0428c8d23b20964066804f1ae6027c86e8b5d040a034c05f81d101ca066c061803302de2fdc0df9085244a3a341a38ef30426050419041bf809e02140038b5d040e10b411e82bf140a08d46e740bf8ed202fa072c09916562c1c597899f093a4baa069d01704b2033424f808523b2001c5ae8207040a437404f91f7009e193407a80d324460214003824881a7027c8fb90dd16ba35cc069931b07520e9c69d835308aa1b0427d40d3813e47dc6b983cd2322191c27d82131ca900660428007191a476400c80d3202e2512069c007010a32348ec8ae1146610b48ff804f01a60e4c19d8adf1c9e2b92069d1ff009e001c0428c8d23b22b8400c835b146602645768743037e437411f8b5d040e35cc57784dd062603ac36f8d3f15d22b7c0a3824b01a623e411e85ab11aa0a9c285841d01ca02d2189c007010a47fc8ec8b5d040e081486e809f1ffe066c0698249847a102439182ce81a7001c0428c8d15de47fc02791d915c200641ad809915da437411f8b5d040e08142168d730462034c56f83471f0a46aa069c1f504b209241258a05116a23e42ab8b7706262e0c21a843715ce2ba424780cc8033001c0428c8d01322bb48ec8ae10e8628cc2168d7301a6015400c83930ce60cec0b48adf09960ddc1af40d3800e02146468aef1466476457081bf01322bb419988830fde212c069929a872719cc20d4333810a001c5ae8207040a437404f8c8d085a0cac1c983dd009e0ccc5778ba1169e19c417143dd86b607248e387691a550e4e0038085191a027c1c991f7009d0e4e519837781ea2b921b4cae1051a2bb2192d1231f9a103218ac0eb099605442154303810a3622022d0570a8e11fc90980450c0d0ba623c860c84df164423f422f845e369a08fce2320be097a034c6eb0dc217ac2f18221027201a4944866f0aae0c9417483d9148d01a637c86eb04420da40cf8069081903861148d8080cb17ac2f186e50dfa07ec378806518121bdc0708f471c2903862f585e300ca1fb436686f70dfa34042f484ed09e60f741f483e300ca07ec38b85eb0bc61b943788c0901c230f4661811f151606ac6f4411f941610e408f40e19d46472c8bb9343141609bc070811e831b2d7c4b840658dfa4ce40c686fd03f61bc437286910bc617ac37e81fb0de21b9417485570b3e340427c84f30bd2085c26585cd091a0d4c334830306ee1214032897120ca0c52032c5e31a021bf437b821f0f920a9c03287d705921c1405343778b3e42f44a2430389e617a41818485083e27f2181c421083a27ec50182f5136d0a4e2fa8ace842f063410b862b09e600fc0ab8da6842f0f8c37886e505d215bc37e81fb06aa0d4c26786891b5616f42328a50831b1bf40fd86f711fa38da08ec1fb11fa165422785a70ef9046e0c6811d1899045e1628d2a81cf045c0738015003600340f086a10d2e09b47b884451b55045e07385711809039e073800d2155039e00a891d1a920054983821b022e34ac0738c0b1dfd039e00a930704362474017829318163bdc073888d1dc9045e08b80150ae2164c10c800d008e078408d88a722de1a8413684490d3a096c95f855d0bb1046e2b8800d0c920e143508448822f005448e800d215634ac2788df8808f046c02381ab0b26045c2d690f3042e0b9418183770b5a404c0058601216e1a84165930f06a50dde1818593008e045c2d6821705ca046c934430387fa045e08d804706060e4c202811706ee12da08bc3030726046c0d587cf0346067408c850904ea10142c982cf0c462eec7d28116880b08c40b343938356067434e8ffb018e10146bf430386fe164c23f830302f64384350811b059a0b942ea835286071a8418181ab227e09d2181c11b033a068c2c9830306ef0b94166411b823607de0428d7e823706740d580c71afe06740d5804701ae16b4118859306ee11fc7fe81f7151e046a0fbc19d03460464251863903ee369a1bbcdab06ee489452883931b650dde1bb8daa888b48445284377808e035c118922503c20ddc01180331a1619642c98a510902262c6d4863f122235221bbd225008e06ac0ce84450ed2337c1bb9174888b08c410d8d0b009a35244d0814b0f25101600384090db50e4e0238593242212047e0826c8717128c2e5437580622f22017c02f005a3532107c20f1be50c1e3a2830686cf10f483e9226862b2c1c51b84a12179098e1a785f504c509b6925826d1ca505f6694817c861f130c22284c085f7009406342ef805a49d2144ca110f0a137c269428784f609fe04285750b5e1644819860c84f740cc05c4273a562030a12acf2f0da63caa109cbdf06a5072e1308650810b021410981cb06d62aba0e5c273010a084c3a982550c1e001c13d8aa123b23ff45d68a531292) (ReplayFast.packedGroup 6 0xe242cc8b1b165e1d444a4804f0f361b3c26f80b31a5a39141a387a7053e0ce472040b38f26003c2aa40238046290a051c04f165e137c583873f0d9e06e457c83470d6a318c88e80f10db9008e051804f00f62cac1b58b0715da24cc17a8b1b01ea127c695821d024a1e4c485800f17ee27fc3c38b2f0046401406c814508e22c9c4b8815a8147028c03d815d1655028e4f48aed00f62cac521810b06d62c1c17a8055165e1cfc4998b1b014607e405f82dd1646476c3ea878d016502fe03d8b2b06d62c1c04280071266127c6d5910d04260cda051d289010a001c11d82331cd609dc2d384e92446028c46180bf037d01ee58d807b14a64764973832b13d2290c87e804e80f72c1c16f835b038e1d140428b1b0346001c4998a4305ea127457690890d16330c4238843108a45e441487bd0fba20c48028adb251203dc59783210cb619740828af91c9e1ad440c804f047e0a5415091e3061601ec12e8199027a04ac2128b0d198a19f42c48b13092a2c8a09ec0850d1624cc66182a100f6072499f8b27027a076c08c82ab09de05f20edc935164619fc0ed423f8d16330c17681ab022201ec8e3410595b61a2c1808b9f261a0a7c0828b2305d607e4191833908ea1c6433f835d164e1b246238f43047e013c134818f09f90d7625884ad031e0d741344339884a109c5d88b2686471c4c3598475164e10945d843219266001c0428b0705be0bd457680f7165e2c6c0d1868b22f24a2424e9089108e208c1ad915506421ac435a842515f211b47a1879a86431274844884510ee455461786b5164e2be414f8bb085bf0b2c58d81a389b613640d1804e85970b2c2508a4285970d644998c0f211249fc042884706560cdc3c482cb15da4c3414f8a8916461814101928906420c8c31280eb058e07cc4be92db06721b3a165ca430a1e303c93f9089108e1e246d587d3066e0cac04280071266042c65b80eb042608f411d81f905be0a54165922306ca25d4363931b06bf0e5447c433786b225c457c8055065e2cba0d1c055165d022e4b886cf06562c1c04581a314860bce17a8b9f15d9022e35f8b0712664b6c3e48aed05e62ac41c9867301160502196c8c50d5905660ac8aaf17ca2abc148c0991cb505660ac8aaf010a132c1488aa521a613b48dd429182b213b45548aaf145a013c5599099108a40140dd84cb01ea318c551838d12822a820acc04f09962ab40ac89c7145a2aa4557809915621d04099849d20de21148028fdf22c505662658aaf009e05645588423204221247cc8aa9010a28b4127819305210316062871306bd056627d8aaf010a132c2f48159154a1e44552804f06560cb45a48aa282b32abc20f804f09f62aa41d385e9155a04cc55781bb0996056419b8a2d093a14544218845106240140628c4d15560cac344842925950cde1d381bb0e161adc25585191546211c19b88230cb20ea42364159874e17a43a48133037623c40ac806b077a1464268857f108e210c35887150656208c4188701095e19645558a2d093a460c2378aa706fa17fc1cb83ef079e14aa1dec1bb0e1621b441888430a2a0ea624e8a2c82b304cc0dd8fb102b21c2c71643a781ea28b212ac2551e610e7e35790f284e71bec13943918076059a074d23901d10dde011820511b10db61bb836d1e050dde1b690791d8a0db62d69010812b0c8404a431580d60c521b4c32108d50d5e226835686bf124c3104333893210520ffc0090b0100c60188c128037006c0ff432180323ba2178c07705e10c4e2af855683df15bc0f7410783c2041a0edc1db09750b8e397904e854b00645ab428b88d20e42100c4930831033630a80cc83133d1c281869b0a6106162a285691bfd04fe2b585671ee5047608e8185166204fa0c2c007030a16dc12d814986ca05220c2c11d0a7e4a240428007001e0b2406d83b50b0a236454782050309047608e8084827f001c16280390b9a029414582a525121b6c85a83b5166a037409f818905c6085c911820085c7013c74e824709be3b5c1f18eec854b15ec16281fb054a2882145c007144215ec16281fb051616f417192891cd617b410384ce85c716f42bd81fb0b5a27e2145ca210af60b140fd828b054b16b42f089f88517029400382c5007207ec04a92890db639ac85a820522ee0ed459a81a5014608c4103809f01ba04fc02782f515861aac57f84c9091a0e7c58189d509aa007a139cdd1088e375a133c0910f424b242cf88430f7a0db411c42498bea1dcc3bc87bd10de099c1458626846b30e460f41eb8ce6182201dc5ad0479003e4018235007615240428039047a16ac11a85ad03d64a141248e690936055c11992890406164c2cf8007001e0e1c13691750d1223b414d87391d3a1364289884710020ef2124c235010a00e411e85ad046607ac01d80330012030c94482031d6a15241368608846b00cc0618039010a08f411985ad03d6001c01d8033001e002c94480bf06a642d444383d483d707ac6568a5283d700e4042823d0466164c003803b0066003c0058009043216ac3a98ffd033e09d420480bf12da24da0dfca651b5505be1e7840e82831d1c47e825281d31d3c20140e58afa192c19e40d384a640f427486a8813f0da44ec4095a516290a00cc09f222a027c02a86cd00320d34042800716ba081c10290dd191a10b46b9821b204a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c6928233198a08246d58d6d045e0a9415c81eb15c1082604c801b0e82013c39a8007010a1a6c1a982130ada157412391cf15ad017e04c801b23b2082c2c88b8503a22b2420e808506d2001c98d924b041245d402f8695044608741174223801e025a10ec20b0d42492c0a791d90b222e140e48085000e03dc5a8420b800e0214105823b2636028440583e1013208468a2801a8417026400d8cbd07ce45120c7c551031e31220d7c1af1bae34bc2308dd0840302dc10741af835e248207bc79f01ed07b6344838e83b3001c6c44115933604520e9cdcd01fb488c91280fc835b163c2c6853124f9069e02887631c0d05865688fff0c7103f66c4823d010902ee23481a68163026400c8ee280a702ec175404187c60f641f381ad17fa3dfc02080fd0ad607b43d681611efe15ac0f687ad0ede074c4c380b102a2014a0b0cde51a66119c4e440fd87c60f647018d411346379a029cd3502c2349a020c3e717fa3dfc0d683e307b215e46a88d211abe3564029815101fa119c6aa82011ab642ac00492131a9e01042c986a30d360d8c4d240419aa20dc46a181d90082306c0678d47199a438c1b342018b3e1bd45fa8479001a03ea0d6c57924122fd41f38d1f1a0a15ac6858f7f03da1eac43287a5100a0f8c68d81ad1a06119c1ec8d131a2a002400682011a3a484c68883f90ad6255c3328d090a6e333425383c2840315ac0f687ab10ca467431d9053075a11e468841f5859e0b3419a9226838f1d1c0e341eb85a63b9a0ccc9a724160a4a017c02f1c1d064e0fb8d7f033236c42d681930045076e30d80228333056c0fb41938c36369a065c3a51cb236ac0228da2817b0afc69540818b5a021405e8099044216a446882230c0239b461385ad0101011e0658046817b026411083fd0ab20ff405e862b0d4231841f280b8817b17a417885ad0172488c3a48fb3013200744bc89931b1102ee02382ec816f11a43c5406f86d62c6405e801b14760dac97389e1010a108c0cc8aa91ac24b2442388490f1220047cc886b017602dc0c9808d011e048c027891f124601bc076875b0b4239743fa8fcf077d02f64f0801b08460dac973804f03b62b4c52991890179076e6b0902b259102f61958341066a2bd405e8b1c838f1f3c3548beb028241a205ec6b5026242645c882512356210c422891f12462b942e785d11c0e1f748028877017a1edc8f185f1052e214a0dfc5ab173902ce0e2841f0fc202cc05a41b980ca1c0a0dad2a1002d06b66818d171a3e0d5c682408b88f2022a0d1c2e1130212fa0ccc7651226270a0c5c6bb0d7223545614187894613820bed04f0e9e12cc19e894880870844021832482bb05740b3417382e6334a0aed2cd1eba14a48ec875325ce3ff40ae819b033a067c2a285bd0b72178c2f083630d1205f41f1880b098e282c1cd8737091105f63a98ffb033e4b347ae815d0a8a16f42dc836310161a24665415d82fa056c0ae417d8ea60cb20aec753126d056e2d6813d827a3d7493e81458cda19d209ec5ad0df207ec0c54133810a3632095cad51b2104961388afe823317dc00d40f980364a248e092e7066a0dac74a804f195e4be418e80f8821f171c18f410d821a107c2108a66821b26e420e89b6820b059c06fc6c10d8a037a07dd279194d03c609886b504f103663a99320818b186401140bf8c46394a051c57b24aa3322045c39b073a151c9a2407b937e340415740798c821b54280401b80f22cbc8e0801a80f301e4027801b00f62c8c52180a31656125c39e8d9b09ba210c42287dd200a21dc045813106621ad488e89590a96455c27e8fdb0c8219945d98fd281171d4c9958af880f34b9c00dc08b160e028c5958a4300f624cc062832b017e0b2c02a82f905ea2cbc5588aed065e1a2c57c8cc300f20bcc07d882f1512006c0d5823103ea07cc38e87290d8e082c10183a315862cf418940bf8116028c05f8b2a818b2c1c03d8b231486028c59584970046419404580bf80aa2cbc26c8b1a8117028c595804f030e2c1c03d8b231486125c011906501160b2a051c07b1646290c0868023093238ac02780a3222a1d2c279930913d22c1c1998b13193e149c5938b1b033a04cc07a84d5035a043c61b82f312e1028e5978a4300f62c8c011804f01462c1c36780c5164e327c1b980be818b1cfc0118a43036a0d843f787e50fd620a403d8b23018a2c6a051c0d9164e028c58d40d9948601ec5918023110a327c05fc9e906662c4a051ca4300f62c8c359820080f7290c03d80a3165602fc9738b070046036402a8797165e04641798af9065e46d458d40d996561284011841106f502fe0518b2b094201ec4f48157017e2ac412192e7160d02fe051815713d22cac25081c100f6008c02a8b2f0e7a35c44248f9925ce093c583809122a62bb48e58ada81470e2c03dc04f00f62cbc05f8b0701462bb417a85a51635028e03d8b2f009e008c05f8b0721a21fa443b87e70fba1fbc3ca8b1b261a028a05fc36b16562c6c027807b165e13740da8517093a03d442388450f1240146318af9009e03d40da838d220a2bb203dc04f00f6470458340b383261dda03dc1eb16562c6c011849d1786393c17a8af9261a2bb2011c02300f62cac042800706d61a2c8bc928902ba01ec595808500461a2c1b5800722f24a245a58b23198624cc07b82811626) (ReplayFast.packedGroup 6 0x22ea051c1fb007e1ca41ff86030c164a8445d82a70ca901ae01f83cb048e07ec0358ac702f6087c950876c80d700641e580b10132068a01fd1d900d6059c04c843f016200640c18651025a15cc87381f70d36028c3508bd71172326c4038b9f03920ad41a38985007e2d9405641c9813202c400c81830ca2059c035869b087e07dc5eb8c9b142a0f4445c8807054204b42b986a1010a0b3c06180331da218320c1c1f700d6006404c80250aea294c8518efd0159058663585c31895028e0358019016202642b7843f025a1942035c06b00322abc058829100d746c400c80b1013205840d0801b03063e3c0358ee105ee028a0c1c1a103c247645f78183009a29641234183804a1ec20b0c7b1206633a2056c0b1013202b45638a56825b02642838efd0ed902b60588099015a25bc56382f905c1006600c922302590066061812d003207440b090110b4e25da0b0c0191d8504b60c1812d0b3a07445c2412d839e0724096869b047904b60e780c303a200643b88b4b0392060c0588099047a1e8c0b090fb19fe1a8402d8807161610f40968033012d073e1e280c307ca15220e4c18303a21c442cd8ad11ffe13ac67f81d101861e8c02d80831155060e1bc823300320dac54f41118d420892053d2231979013602680a71b0202142d6802281c3273c97b87c0809b01340708dc4809b013459b81ce814f36ec0888dbb1b02186c0538dc482a73bf45da4111809a18746c040e19b76360400c81110e65029e0708d4b1b0200640428a530462002c01180a724d503866cf81531b6a060c6dd80e11b8e1a845cc40e181c2054c6da818318161174231845108d22ed46df8dc11b7a011469641539b7607240a98dc5018604420a9c18303ce36ec0ef81531b8d077e3508d810722076a0a9c1c91a1a36ec2b3802903be34b4420838302a61ee20efd225030507261f38dc51b76360430d856703060f6c6dc8fd710c61ebc6cf80e1244a44cc6964183966e01346dd81830e6607246e281cf818a36020e5cb3715610726346811083071ccc6dd81831b8a065e6788110830701346bb85b51b76185c7f281e7045608b20a9c3151a1905260408b36822b002c7d940cd801617e2063c3d71b49010e09c80431d7e2b1a04ec1151afd0096061809d0582026415f82b30292084404e80cd028a0b0401287a3057e0acc0a480c703a2201c05892391d860f6c13084e282934ac400c8d951b06349c6e18d7c828b00646bf41159e42008a066c09d039e0bec06140a395d6105c571409d8146033404e40a39a0246c404c80cd0d1a222456880a2819b15ec0ef86e7120a050204ec0b1013215ec83b85ed0b7a072a01fc74711ea445401f82cf059a027434d851f199a033204ec74717b90226339807b1c6d01360268b371e5a022479c809d0e650446005809c811317340448eae820f2c3c1f740898f662cdc00d404d80323aba002c005009a3f5404440fd972a11442348e4a81d3024c57e40e5822a095205bc0fd166d02c600c8d8880a7002c31a4041a326091201dc99700170524005803b197a179c904800b0082141481980b701ca48e2020c00b008200ec1ec8bc5013243244ca400b8bc216b431586a106a6002c81985430289002e39385ad0c5a18ac2f085e70132088405c82e30b26150c45e81530532041c1f6827500a62eb44098c11030603a4088800b2351010601d83030b5a065c6ee8cbd043602c491180408163488c05841979bb20ebc6f7418f8dc2250a07ec5ad060500ee0a4803b26360264113818f010a03f46c48979142e43220c7c5ad047503f631581c88077063c2d6823b031e00ec2bd9175009616742d685ff013208840cb887903e6178447f86610fda0aa492580fd2321065e01d818f0af605248ba847d0d3216742d685e111fe21e460c924b1ca60acc8c88317032e195a01dc03b031f17fc0c781c9829215bc1a985bb0a8608d47c780b904f6482405b418f8bfe3c0a0a4c16707fa08f491183b081d317842f48149068e1b0c04c8221117a03a20a4c7290e3a1c9c2f085e70132088443c870d0172150c0a9804710260fb2083c2b10b5a026411090130a1a421400585c90d263024987851a81fb041c45d40a981fa368a04ec09d00ee055a04ec1570af22ff491180b707c605241ec91e120ee49540e4809d061e438c5a89226813b0f8c2bc907724fa2ff491180b702920f6466680a920ee49540e4818f23c207ac9448441013907ae5f985230a0608f40428d8e83930d94270418f85120536210801a82930f8c2bc907707ce0f645fe8459101638ac505414597fa02de05b82cc81fb0fe46d240b7816e0e4405b86a1166d02de67882210af20b1c37c85b724fa41dc0a281488163056c11e40af850e0072035c1390085017e28c8845200a211c3c484a10236063c09180af0299006600c80c30132001c00d91d906d2017c56382d9082601ac2a480fd045d01ae10580850b56017c10586a12562083c03585930132006c8ec8007158e0b6420980850e6a1a6c1a982130ada221c0588df10daa246c1a38bb480d7026400d91d9000e017c56382d90826021410587a30e6a0da46928cc500d61a849588da71b9a083c15285830b4e1a6c1a986a309160c642ae8aff20be02da035d2b10a91017e042820b0f4647641b48099003601ac2c88b8503a2072456484a1083a)) (q (ReplayFast.packedGroup 6 0x19cc2508087010a017c0f180cd0045021e28784a100d2363202fc01d224a02142878011083e128402a8111003a0cac33986cd00d207ec6d5808702d21aac265859f0a2a211c40083bf00be1d04011405f883e128402f828b19e9021e2878011003a0cac33981690996145442388450f12401408d812280d3123400e80a300d2292c0434069810a01a424680a3047e2da2051c055003a0d044b9833b00220cac3398c61000e05040ac80a30bfe047e0e78d888147001c00d8157023e091485a80a28283007400385ef0e5a0154027834112e60cac44f82570036055c2cf89a70efe2c1208fd09b00820c42051c5a103320a0a00ec01d0ce61d1c20d818b0371007600e8673158648e40a08b4e803b06ec33987470d36294c7ac82530d7e1af408f8707003a15d432982c909e6333434d805507f609bc0ff8cc521e610c4051853a803b19cc042821f023e1c1c48c84f31b12398413f801c823f3d643a381bb0d36094c35e86bf043e141c5298055010a19cc008835500ee047c839804c837719cc3a3822d043e31cc0dd8662845b19cc35241bb8ade0942043c087037508960058502843f002c21441fb801607ea0d6c00b0359062629e818884031a0c00841ef80162fca0eac00b0c61074e005853e83a3002c59841c78ac61a020ddc531045900de01b8304831f1b5c0084003889a000a0c6c00b03a10476005811c830b14f40c241898a9a09820aec69d0485054e2b38fc908f643a209ec8e11acd03660dd81b7011103460378afe815701dc008406586d6004200cc25f1c46197c06a916a8023002c0ab8d890032002c00888e70b7e140c0ae819b02ae42d429d8137045e0252008c00b003214fc93e806501a2021411d931b22ea04f406c819b0156004411e413da636002c2bb83a117e6057407cd0b5033501960328019001603e40ab8cbd06fa0f9c2bc83e303a62fcc22c92e7044d03e66c481971979019600581571b12006429f927d01f232f446e83d90af20f8c03240f9801617340cd8a5302ba123407c40d1801601a60ab8d8880cb06940f58a131bd900660348747003208ec2f585e30472063c10f401980d2002c09e818b0b3e01542e68065003205040f7848d0bde001c19582450c16054c068801b02ae48cc141415380d2002c09e806500320d040f7406980aa002c04282450bd6019410c80691c6e00640c48f4706a6294c35f800b0606065c0c6815280d3002c33586e1044a01a20d8c2011b99028e051831b036105be85883428287182c73841378ca2074c1be854881ff03f46e640978bf60752023c06b018605ba018c34f0122050a017d22501721a6c351802f006200cc2c985ad02d6058c023813700b612e404b40318b5a242c1cf402f8b521a8c34d85ad244a02e41f78569028a18d407f87d8802b0dd4018802e800b0054002410d802a0432020c015008105ce00a817280df005403740198032071a0c5c0190315037e00c80de820b0064082427580320dda07cc01501f1046600a8118823b005408e4271802a4be2134c0151cd1061600c8184848b005412241418032050204fc015013d098600c834484bb005474e425580321792128c019126d084e00c8212849b00547354069802a01a2121c0190499035600a80d484830054619423f8032156211cc0190a3908b600c85868457006422a40d1802a0342113c0150db5089600c86ec844700642274169803205a20abc01502ad088600c8d28814b005405241ef803207ba10fc0191c29087600c86668433006447e4211802a1912107c0151d3d082e00c8660841300543ab41fb8032162a0f9c019157905c600a817083d7006426341e5802a26d20f0c0151845077e00a8fd883af005412041d580322fea0e8c0190999073e00a8994839300544bc41a3803223e20cdc0152511060e00c88d482f700642ae4145803222f2096c0152509044600a89bc81ef006445940c380321f42058c01524d502b600c829a814700540ea40a1802a278204cc01513d5022600a89e6810700544d8407d802a277203dc01513b501ae00c8556808700544eb403f802a27d2012c01513e10066110801580f600fc8ec806b004a051400c80b109c6439c00a81e103ca14cc088883b0599005601f91d9016201ec00c814509c601ac01280150e5a1a24342868704c2102c1e788d50471005601f91d9016201ec00c814509c6439c0358025002a010c85a81390c16238411e80c30da20d4c0418486808701ac01f91d9016201ec00c814509c6005415a90e70142009402185ab0b4e15b404c834700fa2b44194407d91c63c047284015a1ce01ec01f91d900d6009403e80150112010c2d585a7043215b408892b48113009485a862917763e9203ec06b004a00fc03e8089040a1b2a044c07d0026439c03d803f23b201ac01280430b56169c2b68347011215341538bbc81131f44543803f0eda19541e7812c808700fc11c924b008501ee00c80b108221e7c45c806b007e47645cf8347130a03da035d1b100d6022401f81fb0ce60e4c3a385ab0b4e01ec22f406b80d6013204cc0991cf61504130406b879600640588099034601ac01f83cb048e07ec00c80a30e4e1c7436385e517be0d7c35340a3807e028c2d592c081470f2c12380ad00d6028c13081d7064d04b646a855704720e6445a40ad8a9a1f24153819b1ffe) (ReplayFast.packedGroup 6 0x632015c2bf003a0892014d2250c1a002c2b780111dfa120c23c870e804300cc0f380d500fe05ac0b180291b1203540b1816b02e60b243508021117e01d2014c9ff00921832010d04704420b2425c828f0d4208dc5eb40138026365490b86a11d85004e0108d891b26158c0ca81f10f52217400983d70052185c2968d8e8053004c9128d9080433624009922503ce364c03a86171c1a00a476440139b06004c010817501a900860098d93248a114468380291b1600846c34029878e3622010c0dd05d210ea009d24508c6363a005c74f001607540f9800b802600ac01d800b016e072430087290b5205f405740138e9e0452005c755022a2cdc0178013001200843aa802900161a6c85583ef0ad2222a017c021225205243aa800b08862cdc350802f06d600f402282cd125205141538346808b00ec00592230566038405c403d801600bc350803b010a0b3c911860c804300ec099848d016e1d541db83ab007a21e40ea8ddf0042025a01ec03b010a02dc246803d08020ee201ec7550bba067432184e70052002c2b0870f20a22b0400480132156222a016c09900f60cbc03e402b8e9e014a014c74f00a6135c2d4803b0e5218040be92b10171000e0bb81710cf500066d380051b42065c6d880291b5e185c03a80051b42065c6d880291b5e185c2ad8003000200ac6d682bf05660b046958d971b6619040678b8d112e21cc43a80c910ba0a742e983010b66021a014c0051b42065c6d880291a9200f48098d7f0b5a076a014c0051b42064c0148d0b244a00146d08197005636cc5c68dad1b6234ac2338152805300146d081970056064c6d98b8d1b62000c000824107b634ac6d2802d248d000e0028da10052342c95880051b42065c0018db11b5e00d630b80748053000c6a480051b42065c6d88d750b6a00ac01481931b662e3487440298006352401480051b42065c6d88d750b6a36bc30b8b6c800735d400080bd000200ac0028da1032e000c5c68044800700ac6d680051b42000c6d2803510c21dbc03c83db1a1501e60a88027243500d601a8000800700040018035806a01161608db2806b00146d081971b6200ac6d689891afd000e1e08001005636b40028da110b6218442f8805107e2194850923b07ee02a42548da9011636ac288845b17aa342c16092b1056636cc6d792311b2d000602280791b6600146d081971b6200d46d285b3005636b402686d91a920bbc7cf8d2b0006491c42d8da9000220141e488e4808b00146d0819700f20204695804506da4ac404e4081806a00ac0028da1032e02941f84079800a36840cb8193166e027203ac23d0f62072a01ac04d005636b40028da1032e36c401a8d2b07b6342c03c8daf0c2e01d203cc005244a368201ac0051b4200d46d7819307b601166d980051b42065c6d8802b1b5a342c71284b4806b01340158dad000a36840cb8db10c2e0f6c03a8d0a805700146d083e50056352468580051b42065c6d883c7018d00ae00292231b41001601a8d49248a00146d880110056085c27381d3014236cc1be84691cb2417c6954035806a369c00280451b6100d60028db10056085c0328034805700146d88da7005601160058118805700ac0508db31b5a118c0028db1002247845e980358016074407c8d7e805702846d98dad08c600146d880110a1e1b340158d0b07021fe4432883d09ca2f540aa8d2b009a0afc6a4881d056a365a015c0051b62004427b800b0056075c0ef91e100b2089c6bf402b9a9202846d98dad08c64912002c00500f200d40228dad08c60204685802b008a36b443f87f710ba09f444a4087a0923692040c005014a01e66a49245000a01146d6837d08c6115c2258db31b5636a40c987c512e901160028081008a02945e9404580f20df4043804480f30df42e680a3014236cc685800501023f3c08387f91b2e219403c804d057e2f4a051c005014a0f7c6d28da7023602066d3837d000a028c1d9865908ba032c6d74035858a36ca002c37d019a00146bf8085046233a2002c0b9000a36cc0c98110800b03346958da1006a01340028d0b038e020201acd2b1b4202ec6858005819a36847178d2b018a02e46b28117032636cc2348fc70fea1ff43fc87f70f06219442e80050f6a0132002c1931b6611a46bf80350aca0dbc01182b31b2e001432081fd0b9e1402062c0cd029e0db46d780c51afd03366958d491b4203349278db282372dcc29c8d7e822f02e4088cdaf1afe068411d8f64819b064c67440a39b6602860c98daf0766369a022cd0b1a9207dc6d0821b22a2302c3d687fb19d2064c6d98e591f8e0e0422e8d2b1b5a36ac0228264810f021c71280a0810f36846d48e5908a6045a03ace2500e902061598d9680db09241274069893e048a018c4dd2042211443b900510861f7442784230e7a0d2c5f0911d0262214435a91ab00da1b7432081dd0062028c0bf405f8ce6017c355805f010e01a202fc1110236128c02a813d1216484402f8081012a0334306413d822213cc02f8081012a03343398e231475046e4c8811180be020404a8110819b017c0668081012a01dc088c10d1b11033650d807700d1028e04781a680bf052402f814d1b11021e339822309e6148202fc149010a017c00e867304d2001c011819b02520a3404f833b0c122c0409e849924ca2bf202fc01d0656))) (q (q (ReplayFast.packedGroup 6 0x540198001006e07a404187ab0fb600fc00d8067050a3244010918903e900060008dd1024234ba005c00b0022006404a400b8016086c01b400b8062002c01a80430026011c1b5803d00c9011e00380850b2616ac34d8213015a0d1c0bc804680cb302c07e86990361011e003802f0406084c91386150051010e00d8dcd002600f430d836b013a027a005c1e7001500ce6c18229000100c601980310022079c01b8beb0f9e1d4430489490aa6120c66f8065024900fe0f380370466124474d8e191d823aec44082fd1c923ae416880be806700cc0188011248a23a46ae40338066086c0428d82806700c40f3801503d21eb43b78032806b079c031403383ce00546878d830022006403a8dcd0ade27cc0f78d78806300cc922803107e900ce6ea901b003500c61f78b0f1ab9009e210824e804b108c964884b008900860108acf00620cd40108a53159d0086012802106b2006c01789071206010c0138a30804b008400d83590086013c02f910115b9008656c8e2b0086006c012804f01361fbc3bc87eb0f1228c41468421004100961ac80330032017c01240338066006c1ac803f006a2cfc0e190df08421fac3f78a490f121de47158021150500ce195801d15b900c6518803123822b72018d2e7009e2b341b5801b15b20cc448389030062010a013c14b0e82108c0598307145e009c046808f0eba03bc5694023839a13d49568720804301a4569400d838a07040414009a4460024005c233006d00262b9800922ea012c00586a1242600842518385007a01c2005c00b001245d498d8573006609b411a8fc10c96030c66680df04b5002e0049175244a23b43048753007a002c1178066801745d43048086801315cc019803b0b26489401186a10d460b34004801b00163624003821306a605ec1c2800d06a2080c4ce80b106d61292004c5730046489401d86a1059a1a6c35185930012362400382b1012e101a004c5730066008c912803b0d420b343518189007a060c00c836b215638ac158800916a2050a011c593244a011c01180a102ba101c0058d89045e15cc019820306d2294c15b8bac8143001c00940238046028400581d8814315cc6138142804715cc01980470b26096c0ae800104aa25a433992250036002c6c4822f00ce020c5198a39148a28d47fe92e714a617cc049873b0366013c1958022808f15cc019821b0076489400080470272002c6c4862f045e019c672835900ca04fc17f40478ae600cc93b87cf08e604a401780128057164c1e780470e1206940cf81ab100e142200fc01f15fd000e0098085000608f4009802b0026021411880a1057e004c0758a53007a021400d8079005e019c3a0934d00a6042c05a40a1857e0b14009801906d6028c042811d0462488c05083ba8147004c015c085005608ea050c4a30ea20284836890a814345d4908823b006d01de27f816d00ed027e0178d92813b002c251852e812f15a4035407780220fd2034c0f5037a049c034403182621cec21184dd0061017697380d4806300c4076857e808b0a142fa87c310de22448b98626806340844229005038a00c40798c6280471ad4098834b00460b6c16b819107e5008e35a834b0182008c3f182d52239008e0db80f08033008c10090ef033e00646c4818f0089006687781b3004619cc2f184f3040202ac2e6874b09ee006c0058187003a088c10c832b0dce167c0d6821d007217bc00c91dd15fd008e03b84f307d60fd4011874b20920cec04b4023a61243bc0cf80450025008601080231b11016602e80590089008e1f392b10045008601e83db07ca4784010802f1f4a002a04bd14d2292058204ac22500e9008695880208117004c1b580550091008e8a2802280eb018c00980a70af6004403a874b010a08ec8ba88c708fa001c129407580220dac0e8853b005d018e11e8037810a004e0098d891d86065c095922300e9004e6c4803719f2004c90e84e1033a42ac2738009001a018c90883b91b19018e304806316c5004e01b8cf91b12489400940378d42000c6c480011b2a349c04580371b0611a4043836b012a49146a2409584de00ec66281e50842006a045c60d006f021c91186a10006128c855800d01f600da009c4910025021e01e8d888017002c08c4081801604da03fc00b01a10106005804080df002c03740238016008a00dc00b003501e6005826880cf002c04a40538016027a024c00b04b901160058226807b002c0ab403b80160dfa01cc00b041d00d60058ee28067002c48c402f8016066a014c00b025900866c8800b0042079c3d8823d156236240cb8ad48043488c6c48021032e00d46c94021a4463992009c00b0219000e014802b0026000c91280211a89004e01480030056004c6a24003801600ac01486a1010a008c001817301aa08cc02a8175208e09740cd80e50bfa080c21082088007002c042800f005600a491286a107ea0fbc0178177056a08cc5fb810301ae000c379893b06d6066c09690b5023234646e6400391c641241358335000500be005922507de001c042800f14a6066c01780db076a019c13a402f8d420b22015c00b0052489405280390aea0dfc80982bf14a61a8c34d85a700560fbc1268007041e043c479402b801636240a6800b057e0ae4529837f183e08246bf40298ade00ac01480850d461a6c2d38363000e) (ReplayFast.packedGroup 5 0xa3439d810b15e22c0c09a802b00f218242ec80ff005100ae00d8421042a2d64421838702fe011c07440239456082200fc03d0422006c2fa89a7160a1dec04440118022007c16e8033014e08f2008c03d0022006c8a28d88803f006c00f823b00460b748ba823d2446291a011c01b003e021a010c02b0046008202dc12900410106020802080b3096413840559d460082026d25b0041012e29d80208003000408440479ace0082021ccab004100fe3848020806b00045b3402f84b200ba019c8e1004100c68c98020805733dc010401f84b202c200ed0b50041005e13b8020802b0004709400f80023512005ce6f000300dc0f3823d0466164c00b800b0002003c16382c9009a01742b880150cda068c33985c100563ea404085cb048d003e0f38233047a000400782cd002a0072007c1e7047a002400b800b0586078402e8059003d002e0078c43002e056c2b780110ea209442de81e706d6002429a821b03d21e947d0801900020b240f785cb003e002c1a383011b95003e0f38233003a012c6218017001214d40008015263645d416482cd003e3f2c1fa800f028605dc0058d991bae1904907827301ba082a005c1e700020b34007821b0015007e10d81e702dd007662180090a92005e00081e7000649a200ac00122ea3f2c136400b98162fdc37d4001806e00040048c42800300dc01a80150002079c1198207040a080c00582bd0c9615c40ad806b002e4a0491380e301ce294c0f38031003a1a7434b811304da14940c28181025e1b64759861f06b6007a005c0350002079c00a8233040e002c2d58016801700540f382330406489c0008a19006a079c01882ad1ac2002c6e8403180061a841674017854e01ac00b824b0ed644ea011c1b50d1608ac73f4015806e005400081e700aa411c01882bd005e00cc04581cd004618e409d81651432074c1844023802a00cc0e68001006204040f3823305ce330c07b82e500b6008a019c0150002411c018802f0006079c1198033249629aa019c0150062040415e81e7046608f415182e701ee0b94008800317d61f3c0c1806100ed00c60f3823303f208f42cf80150002411c02a8021059e1a8400d802f0bea12440418a37148a224439f87bd10ce47ca00ac0370002294c01881e7047a1a841198015249600ca00ac21b03ce00c415e801503d21ea442e823d0466164c325857100d616c4350815b052a0a7c027802f013e12442b38a37146a1f7c2ed40318002294c01881e70466492c00082cf000600ce0178a6a806300040f38be700020074123802f1b01002e7008a4f1be9000615a82b7001600040b3821b035e302a000c00b03ce)) (q (ReplayFast.packedGroup 4 0xcd400080030cb20b0c0378d61002a03d452089591469000e002875311da00f471d800a800300043508062800300147fe819d0006123400781f5006e0044001823d0012000403f400f8d16004c042800e8027006c01e804d004a0164048801b00da004a00cc0f50069004e00d808304ce2902008c359000b00dc002801300ce00446d5849f005100460098007005e016c029801100ce169c00281bf04120bd400c82ad0ea2007434486090072034c082804b03d9007600d8033160212649328afd003a418c01f40198036004c003802f00b6082402f805300ce0bd4584873b0842042c0028079016a03ac1174013802200140048c0d000a06fc008801b00260ab400c8023001e08c415d8c1e8033060c3a880190b4e00242cf87cf17d618248f489490cf20824292801f006629aa00fc01b0e7610841318091008a1acc35a8779004e28fc51a84e707a6051c0f540138022167c009811f00820154842800e8027358400f4005802600443508003091a00242d385ab0d361a8c0028067005e001c01c8021042602b40bd8053021600ac30480290bb226a2015c04900ce01e401e890100fa00b49534005800a3a6a009c0110d42000c24680090b3e006c2d385ab0d361a8c0098067005e001c01c8021042602b40bd8349041214940298421041a) (q (ReplayFast.packedGroup 3 0x4c404187411b36057c2178843108a1f74802830d22ae318c27e805101e601ca000c00500360004973804f01b247045298057066a0afc160803700062cb45228aef15f6108c1a6810b026208bc002801b165a1d043a9848d25920094421817f01262c54018823117b9000e0028001006e3ff40cf8a5305821d4c00386ab0d521f3c01d85d70006005a003c005091a000401b8a530006002401d8041000e010a004c00514a60b043a98bdc8007006c39d80251482006c01e873b050a011404881a880030014529801b000a0d040048b2d0e82291419f804f06560004001865900de358400c40098036001439d833f009e) (ReplayFast.packedGroup 1 0x836b000900060028a5306564b9c02787530002022499591c100f6026435a8d61085e152c2b1801b0002022400686b509ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30133 : (runProg 6 (evenMask 217) (s30133,get4 s30133 0) p30133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h4 h22 h36 h68 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30133 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R Z4852 u106 106),Z941,Z941⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R (R Z6877 u4 4) u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1190,(R (R Z5087 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2230,(R Z6386 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3036 63),(R Z7334 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4250,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1447,(R (R Z5367 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6710,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3225,(R (R Z7653 u92 92) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z721,Z4634,Z721,Z721⟩,⟨(R Z1737 u38 38),Z5824,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2577 113),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z4898,Z974,Z974⟩,⟨(R u36 Z2049 36),Z6134,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2881,(R Z7091 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3988 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R (R Z5195 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2260 36),(R Z6471 u92 92),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u124 Z3111 124),(R (R Z7508 u88 88) u92 92),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z581,(R (R (R Z4286 u22 22) u86 86) u106 106),Z581,Z581⟩,⟨Z1494,(R (R Z5404 u22 22) u86 86),Z1494,Z1494⟩,⟨(R Z2501 u104 104),(R (R Z6731 u4 4) u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3250 127),(R Z7685 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4700,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),(R (R (R Z6819 u4 4) u68 68) u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1037,Z1037⟩,⟨Z2135,Z6190,Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z7139,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4092 u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1332 90),Z5265,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2342,Z6547,Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7530 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4328,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),Z5587,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),(R (R Z6747 u4 4) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7738,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4763,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z5979 u4 4) u68 68),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R Z6835 u4 4) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z5042 u76 76),Z1142,Z1142⟩,⟨Z2152,Z6326,Z2152,Z2152⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7205 u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5341 u22 22) u86 86),Z1364,Z1364⟩,⟨(R Z2369 u38 38),(R Z6650 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3208,(R Z7563 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z697,Z4466,Z697,Z697⟩,⟨Z1630,(R Z5725 u106 106),Z1630,Z1630⟩,⟨(R u49 Z2545 49),(R (R Z6764 u4 4) u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7781 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1960 102),(R (R Z6015 u4 4) u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2782 102),(R (R Z6854 u4 4) u68 68),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z951,Z4877,Z951,Z951⟩,⟨(R Z2025 u104 104),Z6086,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6947 u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3875,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1200,Z5144,Z1200,Z1200⟩,⟨Z2240,(R Z6402 u92 92),Z2240,Z2240⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7400 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4256 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1468,(R (R Z5372 u22 22) u86 86),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6718 u4 4) u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3229,(R (R Z7667 u92 92) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1770 36),Z5831,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z6799 u4 4) u68 68) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,(R Z4910 u76 76),Z981,Z981⟩,⟨Z2104,Z6147,Z2104,Z2104⟩,⟨Z2885,(R Z7112 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R (R (R Z5201 u22 22) u86 86) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2300,(R Z6490 u92 92),Z2300,Z2300⟩,⟨(R u124 (R Z3120 u92 92) 124),(R (R Z7515 u88 88) u104 104),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨(R Z591 u4 4),(R (R Z4292 u22 22) u86 86),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1499,(R (R Z5411 u22 22) u86 86),Z1499,Z1499⟩,⟨(R Z2505 u104 104),(R (R Z6735 u4 4) u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3254 127),(R Z7712 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4718,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1821 36),Z5870,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u124 Z2684 124),(R (R (R Z6823 u4 4) u68 68) u92 92),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R Z4965 u76 76),Z1063,Z1063⟩,⟨Z2140,(R Z6206 u104 104),Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4106 u76 76),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5307,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2347,Z6558,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z7543 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4352,Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R (R (R Z6752 u4 4) u68 68) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7753 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4769,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R Z5991 u4 4) u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6839 u4 4) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3550⟩⟩,⟨⟨⟨Z244,Z3828,Z244,Z244⟩,⟨Z1155,(R (R Z5057 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2156,Z6339,Z2156,Z2156⟩,⟨(R (R Z2991 u26 26) u60 60),Z7243,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z455,Z4180,Z455,Z455⟩,⟨(R Z1388 u92 92),(R (R Z5347 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2377,Z6659,Z2377,Z2377⟩,⟨Z3213,(R Z7633 u92 92),Z3213,Z3213⟩⟩,⟨⟨Z706,Z4494,Z706,Z706⟩,⟨(R Z1656 u88 88),Z5729,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),(R (R Z6769 u4 4) u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z7823 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z4796 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1970 102),(R (R Z6027 u4 4) u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2793 102),(R (R (R Z6863 u4 4) u68 68) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R Z4884 u106 106),Z964,Z964⟩,⟨(R u36 Z2035 36),Z6102,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2863,Z7047,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1204 u22 22),Z5168,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u36 Z2244 36),Z6431,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3061 127),(R (R Z7427 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4268 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1473,(R (R Z5393 u22 22) u86 86),Z1473,Z1473⟩,⟨Z2465,(R (R Z6722 u4 4) u68 68),Z2465,Z2465⟩,⟨(R u63 Z3235 63),(R (R Z7672 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4660 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1774 36),(R Z5838 u106 106),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2623 113),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1000,Z1000⟩,⟨Z2121,Z6155,Z2121,Z2121⟩,⟨(R Z2907 u88 88),Z7123,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z369,Z4038,Z369,Z369⟩,⟨Z1287,(R (R Z5205 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2318,Z6511,Z2318,Z2318⟩,⟨Z3124,(R Z7520 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4300 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5432,Z1510,Z1510⟩,⟨(R u49 Z2512 49),(R (R Z6739 u4 4) u68 68),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),(R Z7717 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1829 36),(R (R Z5955 u4 4) u68 68),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2700,(R (R (R Z6827 u4 4) u68 68) u92 92),Z2700,Z2700⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R Z5030 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2144,Z6222,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z7159,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4128 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z5319 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2352,Z6566,Z2352,Z2352⟩,⟨Z3186,(R (R Z7549 u88 88) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z689,Z4422,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6756 u4 4) u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7759,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4777 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1901 102),(R (R Z5999 u4 4) u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2764,(R (R Z6843 u4 4) u68 68),Z2764,Z2764⟩,Z3560⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3832,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z5076 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R Z6354 u88 88) u92 92),Z2189,Z2189⟩,⟨(R u124 Z3002 124),(R Z7275 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z466,(R (R Z4190 u22 22) u86 86),Z466,Z466⟩,⟨Z1393,(R (R Z5352 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2384,Z6674,Z2384,Z2384⟩,⟨Z3217,(R Z7642 u92 92),Z3217,Z3217⟩⟩,⟨⟨Z713,Z4524,Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R (R Z6779 u4 4) u68 68) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R Z7831 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4809,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6046 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2811 63),(R (R (R Z6867 u4 4) u68 68) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z4889,Z969,Z969⟩,⟨Z2039,(R Z6122 u92 92),Z2039,Z2039⟩,⟨Z2872,(R Z7085 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3958,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),Z5183,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2251 36),(R Z6450 u92 92),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u124 Z3100 124),(R (R Z7501 u88 88) u92 92),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4272 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1482,Z1482⟩,⟨Z2478,(R (R Z6726 u4 4) u68 68),Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R Z7679 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4680,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,(R Z5847 u106 106),Z1810,Z1810⟩,⟨(R u113 Z2634 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1020 u68 68) u92 92),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨(R Z2130 u106 106),Z6174,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7132,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z377,(R (R (R Z4058 u22 22) u76 76) u86 86),Z377,Z377⟩,⟨(R u90 Z1322 90),Z5219,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2328,Z6530,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z7525 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4310 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),Z5453,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2524 49),(R (R Z6743 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z7730,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 (R Z1840 u4 4) 36),(R (R Z5966 u4 4) u68 68),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u113 Z2727 113),(R (R Z6831 u4 4) u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R Z5037 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2148,Z6298,Z2148,Z2148⟩,⟨Z2965,Z7169,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R (R Z5323 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2360,Z6611,Z2360,Z2360⟩,⟨Z3197,(R Z7556 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z693,Z4448,Z693,Z693⟩,⟨Z1606,Z5659,Z1606,Z1606⟩,⟨Z2541,(R (R Z6760 u4 4) u68 68),Z2541,Z2541⟩,⟨(R u127 Z3300 127),Z7767,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4786 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z6007 u4 4) u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z6849 u4 4) u68 68) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z3848,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,(R (R Z5082 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2217,(R Z6363 u88 88),Z2217,Z2217⟩,⟨Z3018,(R (R Z7308 u88 88) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z477,Z4204,Z477,Z477⟩,⟨Z1411,(R (R Z5360 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u102 Z2394 102),Z6691,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3221,(R Z7647 u92 92),Z3221,Z3221⟩⟩,⟨⟨Z717,(R Z4624 u106 106),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z6783 u4 4) u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,Z7839,Z3397,Z3397⟩⟩,⟨⟨Z917,(R Z4831 u106 106),Z917,Z917⟩,⟨Z1978,Z6062,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R (R Z6873 u4 4) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,Z4855,Z948,Z948⟩,⟨Z2019,Z6078,Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z6880 u4 4) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3868,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1191,Z5101,Z1191,Z1191⟩,⟨Z2236,(R Z6390 u88 88),Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R (R Z7336 u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4253 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5368 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6713 u4 4) u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,(R Z7657 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z722,Z4636,Z722,Z722⟩,⟨(R u102 Z1757 102),Z5825,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2593,(R (R (R Z6796 u4 4) u68 68) u88 88),Z2593,Z2593⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z975,Z4900,Z975,Z975⟩,⟨Z2050,Z6138,Z2050,Z2050⟩,⟨Z2882,(R Z7094 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z340 79),Z3992,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R (R Z5196 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u124 Z2274 124),(R Z6478 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3114 124),(R (R Z7509 u88 88) u92 92),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R Z587 u4 4),(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1495,(R (R Z5405 u22 22) u86 86),Z1495,Z1495⟩,⟨(R Z2502 u104 104),(R (R Z6732 u4 4) u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3251 127),(R Z7687 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R u124 Z2678 124),(R (R (R Z6820 u4 4) u68 68) u92 92),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1038,Z1038⟩,⟨Z2137,Z6194,Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z7140,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4096 u76 76) u106 106),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1333 90),Z5288,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,Z6550,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4340,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z5597,Z1542,Z1542⟩,⟨(R u113 Z2529 113),(R (R Z6748 u4 4) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7740,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4764,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5982 u4 4) u68 68) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6836 u4 4) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,(R Z5047 u76 76),Z1151,Z1151⟩,⟨Z2153,Z6331,Z2153,Z2153⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z7208 u88 88) u104 104),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5344 u22 22) u86 86),Z1366,Z1366⟩,⟨(R Z2370 u38 38),Z6654,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3210,(R Z7566 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z702,Z4470,Z702,Z702⟩,⟨Z1631,Z5726,Z1631,Z1631⟩,⟨(R u49 Z2546 49),(R (R (R Z6765 u4 4) u68 68) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7788,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4793 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1967 102),(R (R Z6018 u4 4) u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2787 102),(R (R Z6855 u4 4) u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,Z4879,Z952,Z952⟩,⟨(R Z2027 u104 104),Z6091,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1201,(R Z5165 u106 106),Z1201,Z1201⟩,⟨Z2241,Z6406,Z2241,Z2241⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7404 u88 88) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4262 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1469,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6719 u4 4) u68 68) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7668 u92 92) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4652 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1771 36),Z5832,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2610 49),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z4917 u76 76),Z983,Z983⟩,⟨Z2107,Z6150,Z2107,Z2107⟩,⟨Z2886,(R Z7113 u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,(R (R Z5202 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2312,Z6494,Z2312,Z2312⟩,⟨(R u124 (R Z3121 u92 92) 124),(R Z7517 u88 88),(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨Z618,(R (R Z4294 u22 22) u86 86),Z618,Z618⟩,⟨Z1500,(R (R Z5412 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R (R Z6736 u4 4) u68 68) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7714 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1823 36),Z5915,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u124 Z2688 124),(R (R (R Z6824 u4 4) u68 68) u92 92),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R (R Z4984 u76 76) u106 106),Z1064,Z1064⟩,⟨Z2141,Z6210,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R Z7152 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5314 u22 22) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2348,Z6559,Z2348,Z2348⟩,⟨Z3175,(R (R Z7546 u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z671,Z4356,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5626,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6753 u4 4) u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z7754,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4771,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1897,(R (R Z5994 u4 4) u68 68),Z1897,Z1897⟩,⟨Z2750,(R (R Z6840 u4 4) u68 68),Z2750,Z2750⟩,Z3553⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨Z2158,Z6342,Z2158,Z2158⟩,⟨(R u124 Z2992 124),Z7251,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z459,Z4186,Z459,Z459⟩,⟨(R Z1389 u92 92),(R (R Z5348 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2378,Z6663,Z2378,Z2378⟩,⟨Z3214,(R Z7637 u92 92),Z3214,Z3214⟩⟩,⟨⟨Z708,Z4498,Z708,Z708⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5732 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2550 49),(R (R Z6770 u4 4) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R Z7824 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z4798 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6030,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2796 102),(R (R (R Z6864 u4 4) u68 68) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R Z4885 u106 106),Z965,Z965⟩,⟨(R u36 Z2036 36),Z6110,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2866,Z7048,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1208 u22 22),Z5169,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2246,Z6434,Z2246,Z2246⟩,⟨(R u127 Z3062 127),(R (R Z7489 u88 88) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4269 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R (R Z5394 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2475,(R (R Z6723 u4 4) u68 68),Z2475,Z2475⟩,⟨(R u63 Z3237 63),(R Z7673 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4672 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R Z5839 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R (R (R Z6804 u4 4) u68 68) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2122,Z6158,Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u104 104),Z7126,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u4 4),Z4040,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u90 Z1319 90),(R (R Z5207 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2319,Z6518,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z7521 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4302 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R Z5436 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R (R Z6740 u4 4) u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7721,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,(R Z4740 u76 76),Z758,Z758⟩,⟨(R u36 Z1830 36),(R (R Z5958 u4 4) u68 68),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),(R (R (R Z6828 u4 4) u68 68) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3769,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R Z5031 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,Z6226,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z7162,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1343,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1343,Z1343⟩,⟨Z2354,Z6583,Z2354,Z2354⟩,⟨Z3194,(R (R Z7550 u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z690,Z4424,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5643,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R (R Z6757 u4 4) u68 68) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7760,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4780,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1905 102),(R (R (R Z6002 u4 4) u68 68) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R (R Z6845 u4 4) u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z3842,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5077 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2211,(R (R Z6355 u88 88) u92 92),Z2211,Z2211⟩,⟨(R u124 (R u90 Z3004 90) 124),Z7282,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z470,(R (R Z4191 u22 22) u86 86),Z470,Z470⟩,⟨Z1399,(R (R Z5355 u22 22) u86 86),Z1399,Z1399⟩,⟨(R u102 Z2388 102),Z6679,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3218,(R Z7643 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z714,Z4540,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5747,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6780 u4 4) u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z7832 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u90 Z904 90),Z4810,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1975 102),Z6050,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6868 u4 4) u68 68) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4890,Z970,Z970⟩,⟨Z2040,Z6126,Z2040,Z2040⟩,⟨Z2875,(R (R Z7088 u88 88) u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),Z5187,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2253 36),(R Z6454 u92 92),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u124 Z3105 124),(R (R Z7502 u88 88) u92 92),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4282 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1490,Z1490⟩,⟨Z2479,(R (R Z6727 u4 4) u68 68),Z2479,Z2479⟩,⟨(R u63 Z3247 63),(R Z7681 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z5853,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z6809 u4 4) u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R Z2131 u106 106),(R Z6178 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2912,Z7133,Z2912,Z2912⟩⟩,⟨⟨(R Z378 u4 4),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u90 Z1323 90),Z5236,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2329,Z6535,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z7526 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4312 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),Z5461,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2525 113),(R (R Z6744 u4 4) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7732,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4752 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 (R Z1842 u4 4) 36),(R (R Z5967 u4 4) u68 68),(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u113 Z2731 113),(R (R (R Z6832 u4 4) u68 68) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,(R (R Z5038 u76 76) u106 106),Z1130,Z1130⟩,⟨Z2149,(R Z6302 u92 92),Z2149,Z2149⟩,⟨Z2971,Z7177,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,(R (R Z5324 u22 22) u86 86),Z1351,Z1351⟩,⟨Z2361,Z6614,Z2361,Z2361⟩,⟨Z3198,(R Z7557 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z694,Z4452,Z694,Z694⟩,⟨Z1617,Z5683,Z1617,Z1617⟩,⟨(R u49 Z2542 49),(R (R Z6761 u4 4) u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z7776 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4787 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),(R (R Z6010 u4 4) u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6850 u4 4) u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3585⟩⟩,⟨⟨⟨Z275,Z3849,Z275,Z275⟩,⟨Z1187,(R (R Z5083 u22 22) u86 86),Z1187,Z1187⟩,⟨Z2218,(R Z6370 u88 88),Z2218,Z2218⟩,⟨(R u63 Z3030 63),(R Z7309 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4210,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1416 u26 26) u60 60),(R (R Z5362 u22 22) u86 86),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R Z2397 u106 106),Z6694,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3222,(R Z7648 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z718,Z4626,Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),(R (R (R Z6786 u4 4) u68 68) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3399,Z7845,Z3399,Z3399⟩⟩,⟨⟨Z922,Z4834,Z922,Z922⟩,⟨Z2001,Z6063,Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R (R Z6874 u4 4) u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z949,Z4856,Z949,Z949⟩,⟨Z2022,Z6082,Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R Z6881 u4 4) u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3873,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1192,Z5134,Z1192,Z1192⟩,⟨Z2237,(R Z6394 u88 88),Z2237,Z2237⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7379 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z512,(R (R Z4254 u22 22) u86 86),Z512,Z512⟩,⟨Z1455,(R (R Z5369 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6714 u4 4) u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3227,(R Z7658 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z723,Z4638,Z723,Z723⟩,⟨(R (R Z1762 u100 100) u106 106),Z5827,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2594,(R (R (R Z6797 u4 4) u68 68) u88 88),Z2594,Z2594⟩,Z3432⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z977,Z4902,Z977,Z977⟩,⟨Z2083,(R Z6142 u104 104),Z2083,Z2083⟩,⟨Z2883,(R Z7108 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z341 79),Z4000,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R (R Z5197 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6479 u92 92),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u124 Z3118 124),(R (R Z7510 u88 88) u92 92),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z588,(R (R (R Z4288 u22 22) u86 86) u106 106),Z588,Z588⟩,⟨Z1496,(R (R Z5408 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2503,(R (R Z6733 u4 4) u68 68),Z2503,Z2503⟩,⟨(R u127 Z3252 127),(R Z7690 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4710,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1819 36),Z5863,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2680,(R (R (R Z6821 u4 4) u68 68) u92 92),Z2680,Z2680⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2138,Z6198,Z2138,Z2138⟩,⟨(R u113 Z2940 113),Z7141,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4098 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1334 90),Z5289,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2344,Z6551,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7536 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4344 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),(R Z5601 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),(R (R (R Z6750 u4 4) u68 68) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z7749 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4767,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),(R (R Z5986 u4 4) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z6837 u4 4) u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,(R Z5048 u76 76),Z1153,Z1153⟩,⟨Z2154,Z6334,Z2154,Z2154⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7212 u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1381,Z1381⟩,⟨(R Z2374 u38 38),Z6655,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3211,(R Z7568 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z704,(R Z4486 u106 106),Z704,Z704⟩,⟨(R (R Z1653 u88 88) u92 92),Z5727,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),(R (R (R Z6767 u4 4) u68 68) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4794 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1968 102),(R (R Z6019 u4 4) u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2790,(R (R Z6859 u4 4) u68 68),Z2790,Z2790⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z4880,Z960,Z960⟩,⟨(R Z2028 u104 104),Z6094,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R Z6956 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1202,Z5166,Z1202,Z1202⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R Z7423 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4264 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R (R Z5391 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6720 u4 4) u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7670 u92 92) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4656 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1772 36),Z5834,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2621 113),(R (R (R Z6801 u4 4) u68 68) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R (R Z4921 u22 22) u76 76) u86 86),Z985,Z985⟩,⟨Z2108,Z6151,Z2108,Z2108⟩,⟨Z2896,(R Z7116 u92 92),Z2896,Z2896⟩⟩,⟨⟨Z353,(R Z4024 u106 106),Z353,Z353⟩,⟨Z1274,(R (R Z5203 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2316,Z6495,Z2316,Z2316⟩,⟨(R u124 (R Z3122 u92 92) 124),(R Z7518 u88 88),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4296 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,(R (R Z5414 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R (R Z6737 u4 4) u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z7715 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4733 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1824 36),Z5931,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u124 Z2691 124),(R (R (R Z6825 u4 4) u68 68) u92 92),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3495⟩⟩,⟨⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z1065,(R Z5008 u76 76),Z1065,Z1065⟩,⟨Z2142,Z6214,Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z7157 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4125 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5315 u22 22) u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2349,Z6562,Z2349,Z2349⟩,⟨Z3177,(R (R Z7547 u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z676,Z4360,Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5628,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6754 u4 4) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7755,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4773,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),(R (R Z5995 u4 4) u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,(R (R (R Z6841 u4 4) u68 68) u104 104),Z2753,Z2753⟩,Z3555⟩⟩,⟨⟨⟨Z249,Z3830,Z249,Z249⟩,⟨Z1168,(R (R Z5073 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2159,Z6346,Z2159,Z2159⟩,⟨(R u124 (R u90 Z2995 90) 124),Z7256,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨Z460,Z4188,Z460,Z460⟩,⟨(R Z1390 u92 92),(R (R Z5349 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2382 102),Z6667,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3215,(R Z7639 u92 92),Z3215,Z3215⟩⟩,⟨⟨Z710,Z4502,Z710,Z710⟩,⟨Z1659,(R Z5735 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R (R Z6774 u4 4) u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,(R Z7828 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z887 u22 22),Z4800,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6034,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2801 u86 86),(R (R (R Z6865 u4 4) u68 68) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z4886 u106 106),Z966,Z966⟩,⟨(R u36 Z2037 36),(R Z6114 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2870,Z7052,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R Z5175 u106 106),Z1235,Z1235⟩,⟨(R u36 Z2247 36),Z6439,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3063 127),(R Z7490 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4270 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R (R Z5396 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2476,(R (R (R Z6724 u4 4) u68 68) u104 104),Z2476,Z2476⟩,⟨(R u63 Z3238 63),(R Z7674 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4676,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1808,(R Z5843 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2125,Z6159,Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u104 104),Z7128,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z375 u4 4),Z4048,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u90 Z1320 90),Z5209,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2326,Z6522,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z7522 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4303 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),Z5439,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),(R (R (R Z6741 u4 4) u68 68) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7726,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4744 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1832 36),(R (R Z5959 u4 4) u68 68),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2707 49),(R (R Z6829 u4 4) u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3771,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),(R Z5032 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2146,Z6230,Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z7163,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1344,(R (R Z5321 u22 22) u86 86),Z1344,Z1344⟩,⟨Z2355,Z6587,Z2355,Z2355⟩,⟨Z3195,(R (R Z7551 u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z691,Z4426,Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5644,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6758 u4 4) u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),Z7762,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4781,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1923,(R (R (R Z6003 u4 4) u68 68) u104 104),Z1923,Z1923⟩,⟨(R Z2775 u22 22),(R (R Z6846 u4 4) u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z3845,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5080 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2212,(R Z6358 u88 88),Z2212,Z2212⟩,⟨(R u124 (R u90 Z3006 90) 124),Z7286,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z472,(R (R Z4192 u22 22) u86 86),Z472,Z472⟩,⟨Z1400,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1400,Z1400⟩,⟨(R u102 Z2389 102),Z6685,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3219,(R (R Z7645 u92 92) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z715,Z4544,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2571 113),(R (R (R Z6781 u4 4) u68 68) u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3394,Z7833,Z3394,Z3394⟩⟩,⟨⟨(R u90 Z905 90),Z4812,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6054 u92 92),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6869 u4 4) u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z4894,Z971,Z971⟩,⟨(R u36 Z2047 36),Z6130,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2878,(R Z7089 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),Z3984,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),Z5189,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2255,(R (R Z6466 u92 92) u104 104),Z2255,Z2255⟩,⟨(R u124 Z3108 124),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z568,(R (R Z4284 u22 22) u86 86),Z568,Z568⟩,⟨Z1491,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1491,Z1491⟩,⟨Z2492,(R (R Z6728 u4 4) u68 68),Z2492,Z2492⟩,⟨(R u127 Z3248 127),(R Z7683 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z5854,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6817 u4 4) u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨(R Z2133 u106 106),Z6182,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2917 49),Z7136,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z379 u4 4),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u90 Z1324 90),Z5243,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R Z6542 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z7527 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4320,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z5484,Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R (R Z6745 u4 4) u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z7734 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4757,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z5970 u4 4) u68 68),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2732 113),(R (R Z6833 u4 4) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R Z5039 u76 76) u106 106),Z1133,Z1133⟩,⟨Z2150,Z6306,Z2150,Z2150⟩,⟨Z2982,(R Z7181 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z441 65),(R Z4162 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5326 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2364,Z6619,Z2364,Z2364⟩,⟨Z3200,(R Z7560 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z695,Z4456,Z695,Z695⟩,⟨Z1628,Z5702,Z1628,Z1628⟩,⟨(R u49 Z2543 49),(R (R Z6762 u4 4) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z7777 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4788 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),(R (R Z6011 u4 4) u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6851 u4 4) u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3589⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3854,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1188,(R (R Z5084 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2223,(R (R Z6374 u88 88) u104 104),Z2223,Z2223⟩,⟨(R u63 Z3031 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4224,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5365 u22 22) u86 86),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2401,Z6698,Z2401,Z2401⟩,⟨Z3223,(R Z7649 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z719,Z4628,Z719,Z719⟩,⟨Z1712,(R Z5820 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3412⟩,⟨⟨Z937,Z4835,Z937,Z937⟩,⟨Z2002,Z6066,Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R (R Z6875 u4 4) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R Z4876 u106 106),Z950,Z950⟩,⟨(R Z2024 u104 104),Z6083,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6883 u4 4) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3874,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1199,(R Z5141 u106 106),Z1199,Z1199⟩,⟨Z2238,(R Z6398 u88 88),Z2238,Z2238⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7380 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4255 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1464,(R (R Z5370 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6717 u4 4) u68 68) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3228,(R Z7659 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z726 15),Z4640,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R (R (R Z6798 u4 4) u68 68) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R (R Z4905 u22 22) u76 76) u86 86),Z979,Z979⟩,⟨Z2084,Z6146,Z2084,Z2084⟩,⟨Z2884,(R (R Z7111 u92 92) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R (R Z5200 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z6486 u92 92),Z2295,Z2295⟩,⟨(R u124 (R Z3119 u92 92) 124),(R (R Z7511 u88 88) u92 92),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4290 u22 22) u86 86),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1497,(R (R Z5409 u22 22) u86 86),Z1497,Z1497⟩,⟨(R Z2504 u104 104),(R (R (R Z6734 u4 4) u68 68) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),Z7695,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4712,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1820 36),Z5865,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u124 Z2682 124),(R (R (R (R Z6822 u4 4) u68 68) u92 92) u104 104),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z4962 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2139,Z6202,Z2139,Z2139⟩,⟨(R u113 Z2943 113),Z7142,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4100 u76 76),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5303,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2345,Z6555,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),Z5605,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2531 113),(R (R Z6751 u4 4) u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7751 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4768 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R (R Z5990 u4 4) u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z6838 u4 4) u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,(R Z5051 u76 76),Z1154,Z1154⟩,⟨Z2155,Z6338,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R Z7214 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5346 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u102 Z2376 102),Z6658,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3212,(R Z7613 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨(R (R Z1654 u88 88) u92 92),Z5728,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),(R (R Z6768 u4 4) u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z7822 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z864,(R (R Z4795 u22 22) u86 86),Z864,Z864⟩,⟨(R u102 Z1969 102),(R (R Z6023 u4 4) u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2791 102),(R (R Z6862 u4 4) u68 68),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z4882,Z961,Z961⟩,⟨Z2029,Z6098,Z2029,Z2029⟩,⟨Z2859,Z7043,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1203 u22 22),Z5167,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2243,Z6426,Z2243,Z2243⟩,⟨(R u127 Z3057 127),(R Z7425 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4266 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5392 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2454,(R (R Z6721 u4 4) u68 68),Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R (R Z7671 u92 92) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4658 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1773 36),Z5836,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2622 113),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,(R Z4933 u76 76),Z988,Z988⟩,⟨Z2109,Z6154,Z2109,Z2109⟩,⟨(R Z2906 u104 104),(R Z7117 u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z356,Z4034,Z356,Z356⟩,⟨Z1280,(R (R Z5204 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2317,Z6510,Z2317,Z2317⟩,⟨(R u124 (R Z3123 u92 92) 124),(R Z7519 u88 88),(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4298 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R (R Z5416 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R (R Z6738 u4 4) u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7716 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4734 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1826 36),Z5939,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2696 u100 100),(R (R (R Z6826 u4 4) u68 68) u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3764,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1070 u86 86),(R Z5009 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2143,Z6218,Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z7158,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4126 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5316 u22 22) u86 86),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2351,Z6563,Z2351,Z2351⟩,⟨Z3182,(R (R Z7548 u88 88) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z688,Z4368,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5629,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6755 u4 4) u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7758,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4776,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1900 102),(R (R Z5996 u4 4) u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R (R Z6842 u4 4) u68 68),Z2755,Z2755⟩,Z3559⟩⟩,⟨⟨⟨Z258,Z3831,Z258,Z258⟩,⟨Z1171,(R (R Z5075 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2162,(R Z6350 u88 88),Z2162,Z2162⟩,⟨(R u90 Z2998 90),(R Z7273 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z463,(R (R Z4189 u22 22) u86 86),Z463,Z463⟩,⟨(R Z1392 u92 92),(R (R Z5351 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2383 102),Z6670,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3216,(R Z7641 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z6776 u4 4) u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,(R Z7829 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z888 u26 26),Z4802,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6042,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2806,(R (R (R Z6866 u4 4) u68 68) u104 104),Z2806,Z2806⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z4888 u106 106),Z967,Z967⟩,⟨Z2038,Z6118,Z2038,Z2038⟩,⟨Z2871,(R (R Z7083 u88 88) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z318 15),Z3886,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1248,Z5178,Z1248,Z1248⟩,⟨Z2249,Z6446,Z2249,Z2249⟩,⟨(R u124 Z3099 124),(R (R Z7494 u88 88) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4271 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨Z2477,(R (R Z6725 u4 4) u68 68),Z2477,Z2477⟩,⟨(R u63 Z3239 63),(R Z7677 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4678,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,(R Z5844 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R (R (R Z6806 u4 4) u68 68) u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2128,Z6166,Z2128,Z2128⟩,⟨(R (R Z2910 u88 88) u104 104),Z7131,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z376 u4 4),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨(R u90 Z1321 90),Z5211,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2327,Z6526,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4304 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,Z5440,Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R (R Z6742 u4 4) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7728,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4747 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1835 36),(R (R Z5963 u4 4) u68 68),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2719 49),(R (R Z6830 u4 4) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3773,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R Z5033 u76 76),Z1075,Z1075⟩,⟨Z2147,(R Z6294 u88 88),Z2147,Z2147⟩,⟨Z2961,Z7166,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z5322 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2358,Z6591,Z2358,Z2358⟩,⟨Z3196,(R Z7553 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z692,Z4440,Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5647,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6759 u4 4) u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),Z7765,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4784 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1955 102),(R (R (R Z6004 u4 4) u68 68) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6847 u4 4) u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z3847,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2214,(R Z6362 u88 88),Z2214,Z2214⟩,⟨(R u90 Z3009 90),Z7296,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z474,Z4196,Z474,Z474⟩,⟨Z1402,(R (R Z5359 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2390,Z6690,Z2390,Z2390⟩,⟨Z3220,(R Z7646 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z716,Z4550,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6782 u4 4) u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7836,Z3395,Z3395⟩⟩,⟨⟨(R Z913 u86 86),Z4827,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R (R Z6870 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z4897,Z972,Z972⟩,⟨(R u36 Z2048 36),Z6131,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,(R Z7090 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3986 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2257 36),(R Z6470 u92 92),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u124 Z3109 124),(R (R Z7507 u88 88) u92 92),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z569,(R (R (R Z4285 u22 22) u86 86) u106 106),Z569,Z569⟩,⟨Z1493,(R (R Z5403 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2493,(R (R Z6730 u4 4) u68 68),Z2493,Z2493⟩,⟨(R u127 Z3249 127),(R Z7684 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z5856,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,(R (R (R Z6818 u4 4) u68 68) u92 92),Z2647,Z2647⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,⟨Z1023,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1023,Z1023⟩,⟨(R Z2134 u106 106),(R Z6186 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2920 49),(R Z7138 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4080 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1331 90),Z5264,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2340,Z6546,Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R Z7528 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4324,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),Z5505,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),(R (R Z6746 u4 4) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7736,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4761 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 (R Z1844 u4 4) 36),(R (R (R Z5974 u4 4) u68 68) u88 88),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u113 Z2733 113),(R (R Z6834 u4 4) u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3814,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z5041 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2151,Z6310,Z2151,Z2151⟩,⟨(R Z2986 u60 60),(R Z7204 u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5340 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2367,(R Z6630 u104 104),Z2367,Z2367⟩,⟨Z3201,(R Z7562 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z696,Z4460,Z696,Z696⟩,⟨Z1629,Z5704,Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R (R Z6763 u4 4) u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z7779 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4791 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z6012 u4 4) u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2781,(R (R Z6853 u4 4) u68 68),Z2781,Z2781⟩,Z3591⟩⟩,⟨⟨⟨(R u102 Z282 102),Z3861,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1189,(R (R Z5085 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2224,(R Z6378 u88 88),Z2224,Z2224⟩,⟨(R u63 Z3035 63),(R Z7332 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4232,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R (R Z5366 u22 22) u86 86) u106 106),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6703,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3224,(R Z7651 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z720,Z4632,Z720,Z720⟩,⟨(R u36 Z1727 36),Z5823,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2576 113),(R (R (R (R Z6794 u4 4) u68 68) u88 88) u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3417⟩,⟨⟨Z939,Z4845,Z939,Z939⟩,⟨Z2015,Z6067,Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R (R Z6876 u4 4) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30133 ok30133)

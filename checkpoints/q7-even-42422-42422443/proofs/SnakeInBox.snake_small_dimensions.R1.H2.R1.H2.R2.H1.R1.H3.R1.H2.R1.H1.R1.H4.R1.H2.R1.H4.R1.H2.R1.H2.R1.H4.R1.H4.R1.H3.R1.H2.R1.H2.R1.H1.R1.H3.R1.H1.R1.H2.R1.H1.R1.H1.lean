import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 945857082320945188) (lf 90117)) (node (lf 10773348921001831055364) (lf 864791194952532022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 11543412780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 882806688410271800) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3424597) (lf 9002839863767970807850) (lf 5033287691)) (node (lf 59927477723179) (lf 1008926174237950042) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995625029) (lf 117660629778496) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 7305577260705321746440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537312403) (lf 1335363) (lf 127557845188696) (lf 10537312403)) (node (lf 35737953558569) (lf 8043708236831480463376) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 9298122896727891165262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528305946681) (lf 8117459179931387346952) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230805) (lf 1008898686447255592) (lf 8707908141265799938108) (lf 121506572230805)) (node (lf 1564847) (lf 8855446047466539712540) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 120952655151116) (lf 1990887) (lf 1990887)) (node (lf 974943) (lf 7231871355800711905300) (lf 974943) (lf 974943)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1098986069003108388) (lf 1335435)) (node (lf 8486285992611741450374) (lf 963877535123947578) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15839346884) (lf 864785692092792876) (lf 15839346884) (lf 15839346884)) (node (lf 68727060930667) (lf 1004421477447696454) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3490145) (lf 107764488110136) (lf 1171471)) (node (lf 11142328850567594852390) (lf 6198808649475800924176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632900) (lf 123159664394326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 990866690986508296) (lf 7852679219) (lf 7852679219))) (node (node (lf 14563860629) (lf 927848735286345744) (lf 8117414170323392626744) (lf 14563860629)) (node (lf 103916399648939) (lf 8855446040869469945872) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 1135030259721961556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 294924) (lf 16980599003) (lf 16980599003))) (node (node (lf 221207) (lf 107213927120940) (lf 8117540277710028996676) (lf 221207)) (node (lf 581699) (lf 774711502937882664) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 828743700665794580) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 11140726822) (lf 13221568645)) (node (lf 10920940896786378424328) (lf 105564055994432) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1071978770998018190) (lf 963864886311043116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057823917) (lf 1044950569250971730) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389081661512728588) (lf 3441009) (lf 134153036005436) (lf 10035389081661512728588)) (node (lf 11289920815357227327522) (lf 8855193839290336739344) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061571270) (lf 8265069186607118663734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 103363220307976) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878685320429716) (lf 13087506460) (lf 972878680488017976) (lf 972878685320429716)) (node (lf 68723839311931) (lf 8855211860285916020764) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 115461539487826) (lf 778327) (lf 778327)) (node (lf 114852675792889672658288700) (lf 14496235532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564815) (lf 878304193596047406) (lf 1098989367538090058) (lf 1564815)) (node (lf 127007486173319) (lf 819747496795750440) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 14966669354) (lf 6912794663) (lf 6912794663)) (node (lf 1157563658807279808) (lf 7748524305053594992660) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 8560262118987189125158) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 119857706909780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026216531) (lf 102266795671606) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 828737101985054728) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3539321) (lf 118760812511306) (lf 10403094675)) (node (lf 65424633258023) (lf 113259361976336) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034163414) (lf 1135012667535818816) (lf 15034163414) (lf 15034163414)) (node (lf 8121147495) (lf 7231970428395444469768) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 882808886426894396) (lf 14698111115)) (node (lf 139101174472877) (lf 864776895999770652) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564942040) (lf 972852292678778888) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 139104664527069) (lf 972885277557686284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1843361) (lf 1597524) (lf 9003074076237361938520) (lf 1843361)) (node (lf 5973352517) (lf 1134999473396285480) (lf 5973352517) (lf 5973352517)) (node (lf 62129454227497) (lf 1826896) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490065) (lf 891806189405683748) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 286739) (lf 3326245) (lf 1062950674377408548) (lf 286739)) (node (lf 56628003282983) (lf 963870386754863158) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698537163) (lf 11543707692) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3359067) (lf 8707746001783609655338) (lf 13624270987)) (node (lf 59926403915789) (lf 1135026963804553306) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 138551351017536) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132188991568) (lf 8117233999950018412552) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 129757136912476) (lf 5838921751)) (node (lf 1405158271937331240) (lf 9298086833846011674640) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810525) (lf 8855446074954330406990) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 8117477194329896861704) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121508719763613) (lf 1134999476013858856) (lf 7969885260326791331908) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 1134992876326813724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 14966489108) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 97866467393556) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 127550328799268) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1008913531397734458) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 9298023798844391161900) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 1062972120894373958) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 3195235) (lf 115461069619256) (lf 9731956875)) (node (lf 96218744414351) (lf 8043483056850111528976) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 123159932829786) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 6789149491433807593480) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805747849) (lf 963877532305375248) (lf 7748515317645549535288) (lf 10805747849)) (node (lf 138001394393259) (lf 6346436651858344083484) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 981902374564741206) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250203) (lf 5369004044) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 981891932693938220) (lf 9003056050843736145988) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 783718699776720936) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 108858027065380) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 8560117993903508357140) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 127554489745446) (lf 4764803079)) (node (lf 128105521160329) (lf 963883580894396494) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465169) (lf 8855446056262632734764) (lf 5436465169) (lf 5436465169)) (node (lf 16980484325) (lf 1099000918718709842) (lf 16980484325) (lf 16980484325))) (node (node (lf 87970662170760) (lf 3539313) (lf 118760409858116) (lf 87970662170760)) (node (lf 133603213631667) (lf 6862963493724590800912) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 864793388674187322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681428) (lf 9127460872) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1269787) (lf 878304192388087836) (lf 8117513249515194957880) (lf 1269787)) (node (lf 35738221912093) (lf 102265050841116) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 1004384089891045384) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 16375513100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 981891932828155950) (lf 1044953867785797712) (lf 2214830097)) (node (lf 1035945575395639430) (lf 864783493069537320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 14966784056) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 1044916484390387732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2751602697) (lf 3359055) (lf 103365502009386) (lf 2751602697)) (node (lf 102815948431499) (lf 131952334995540) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 131953610063926) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 74772159496200) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3391869) (lf 14093533264) (lf 14161207443)) (node (lf 101717107957927) (lf 123154966773776) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 1080969471739166784) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 8117414143935113560072) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 878296496611885096) (lf 8560199080687033729084) (lf 15944730714125)) (node (lf 1135012671898730668) (lf 9298023790048298139676) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1153045214564909216) (lf 1062924286098661384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445872513900345131228) (lf 118753162035212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 14631329882) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 1008898683561574440) (lf 5973254153) (lf 5973254153)) (node (lf 8121032745) (lf 14496292952) (lf 8121032745) (lf 8121032745)) (node (lf 3277077) (lf 12616957988) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1044938474622779428) (lf 1204357)) (node (lf 127005338443943) (lf 1080963977066709046) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 819749695819005996) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 972885278027612228) (lf 15906726059) (lf 15906726059))) (node (node (lf 909820593553129611) (lf 3244381) (lf 101167015591986) (lf 909820593553129611)) (node (lf 12617883818) (lf 123156242038880) (lf 12617883818) (lf 12617883818)) (node (lf 51133264076821) (lf 13825409102) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011731837160) (lf 9127100424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1761431) (lf 10939924496) (lf 134156257230956) (lf 1761431)) (node (lf 12953526441) (lf 1080943082922999824) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 981902372551442516) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 8117513223126915891208) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939732) (lf 819749701120606252) (lf 9002920942854914785348) (lf 8117414157133615939732)) (node (lf 141300197728441) (lf 6862963506918730334248) (lf 141300197728441) (lf 141300197728441)) (node (lf 1597603) (lf 1004411578487455764) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 9932767252) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 1098997064119549988) (lf 2483101701)) (node (lf 57728185999399) (lf 1135009371618508858) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 9298086849239174463532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 1044946171204460618) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3178861) (lf 129754720993336) (lf 11745222795)) (node (lf 855780147877691534) (lf 6346436645261274316816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 131956428636256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 6567806576947399835656) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563844233) (lf 1080953530431176720) (lf 7969885253729721565240) (lf 14563844233)) (node (lf 7010609527555859234970) (lf 756690504942682140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 8855446081551400173658) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 11945787404) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 1080971124496269356) (lf 1044943972181082182) (lf 1564833)) (node (lf 11953940565910645915652) (lf 11274977320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 118753631862820) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 7969840197942238478356) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 7969822193439333613606) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1008919577168183374) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 1135001672419835948) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 1062972122102333528) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10738606216) (lf 3342709) (lf 134153572876356) (lf 10738606216)) (node (lf 1089973376620322978) (lf 8264916043329066860560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288983) (lf 1008908577555513402) (lf 6510288983) (lf 6510288983)) (node (lf 138554908754148) (lf 127552476479496) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6107389979) (lf 89620667334684) (lf 8707836081472738623544) (lf 6107389979)) (node (lf 11658900734477227884572) (lf 123155772080156) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 106390194929471084095537232) (lf 801715506838388744) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139105067180221) (lf 990893079265738764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6509830161) (lf 12215148598) (lf 8117540285406610391122) (lf 6509830161)) (node (lf 7047012421) (lf 9298023796645367906344) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 14966882372) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9731907717) (lf 3490127) (lf 11409162282) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 138551552344148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089990970954113218) (lf 117660227125306) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911023) (lf 1044909887320064008) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 15838576720) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 7084369458605781860368) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 981897974504915022) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 882780299124572168) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 819747502097350696) (lf 1044938474622943292) (lf 51131384569877)) (node (lf 1135012671898615964) (lf 8855364982673246896156) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942187) (lf 778252) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 134148203872268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 7047094281) (lf 95669054717996) (lf 7047094281) (lf 7047094281)) (node (lf 131957033582820) (lf 15570821224) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391773) (lf 14093533220) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 107757508788260) (lf 1204359)) (node (lf 127005875364007) (lf 927848738104918074) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 837764094328520748) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 127555295051826) (lf 9887580933094851559428)) (node (lf 129754989961386) (lf 131952335061104) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 15033172052) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663525096) (lf 882780298319003656) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429642887) (lf 837759150552727568) (lf 1044932977064804402) (lf 14429642887)) (node (lf 32439015923739) (lf 8265105194513416765456) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 119854821228628) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332411) (lf 81366276538380) (lf 8255332411) (lf 8255332411))) (node (node (lf 270363) (lf 864785697394393132) (lf 1098986069003206724) (lf 270363)) (node (lf 1153027620231151776) (lf 7895981175048344272936) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 945837291984273428) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 127553281785876) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 97867675353126) (lf 2483200005)) (node (lf 57727112224777) (lf 963875884313002048) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 94566053740588) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 134155384815696) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892968591) (lf 3342701) (lf 118759872987196) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 7600815242275805528080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 138554572243056) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315699) (lf 7748398197666958622728) (lf 16846315699) (lf 16846315699))) (node (node (lf 14564139169) (lf 878294296783290396) (lf 7748542339243313807416) (lf 14564139169)) (node (lf 9224227823600260169882) (lf 94568469331996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 9298239996915272777818) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329235005) (lf 13288128524) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 1135014320024813612) (lf 8117540278809540624454) (lf 1564827)) (node (lf 5839118407) (lf 131952670539816) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 127550328922148) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 7969876226739257507860) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 7748515307749944885286) (lf 11208351879)) (node (lf 32438747504683) (lf 1135020366734786638) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 11677925422) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 74769206706184) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 3424633) (lf 120959567364166) (lf 5570207763)) (node (lf 1499191) (lf 95667175669776) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 927847084408291392) (lf 66526963769429) (lf 66526963769429)) (node (lf 138554908754148) (lf 801715505831755784) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14698127515) (lf 981874339434151964) (lf 8707908139066776682552) (lf 14698127515)) (node (lf 103916399599773) (lf 7084387479601361141788) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471083827036192) (lf 909801897895477256) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224719037) (lf 972880879511109644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12953329821) (lf 12886237248) (lf 8707854113463434182744) (lf 12953329821)) (node (lf 5436399625) (lf 927833890268758056) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642343) (lf 14966931530) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 972868784883023908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 756683911430455428) (lf 3227987) (lf 127554758180906) (lf 756683911430455428)) (node (lf 33538124898341) (lf 1080981569252753494) (lf 33538124898341) (lf 33538124898341)) (node (lf 51133264076883) (lf 12483231802) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856946281) (lf 6272559592575707807752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678521843730) (lf 3506559) (lf 127557442535506) (lf 1243039678521843730)) (node (lf 9076653869361651925142) (lf 8265006115321614434320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 1135020364117213262) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295481) (lf 9002893888271801679880) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280076) (lf 878307491728326696) (lf 9002983988851651575868) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1134992876326518812) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 115455096930316) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 1044956066809085964) (lf 1056879) (lf 1056879))) (node (node (lf 55528357437477) (lf 1597560) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532535098593280008) (lf 100067101294636) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 131957033582760) (lf 15839518828) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359007) (lf 15838576676) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 972878680487821348) (lf 155653)) (node (lf 10773348923200854310916) (lf 927841589735833654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 119858310889516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 945857083193573432) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885902347) (lf 3408215) (lf 846770193803214890) (lf 2885902347)) (node (lf 59926403964941) (lf 1008926176385433690) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 123158187999296) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577312605488510992464) (lf 7453151213295266594824) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10537312389) (lf 107214866432035) (lf 129756868477016) (lf 10537312389)) (node (lf 66524816023607) (lf 8265069165716397735952) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 8560181037701221892104) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730843) (lf 1080956280485314600) (lf 9003056046445689634876) (lf 121508719730843)) (node (lf 1581121) (lf 9298167905236374257692) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 127550328922124) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 7748380189865518874644) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3408175) (lf 972886377069330468) (lf 1597579)) (node (lf 8486322021408760414342) (lf 981886984287633466) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15839494346) (lf 8265006130714777223212) (lf 15839494346) (lf 15839494346)) (node (lf 68727060930661) (lf 990900776048754758) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 3514795) (lf 108863999754296) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 85771570872336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632852) (lf 131955757547606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896979) (lf 1044909887320260616) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416376969) (lf 89619862028304) (lf 8560136028093227171896) (lf 12416376969)) (node (lf 103916399648923) (lf 1008885489422041104) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788973043740) (lf 131949449314388) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 101158828146700) (lf 16980598971) (lf 16980598971))) (node (node (lf 221199) (lf 963864889196724268) (lf 8560262135479863541828) (lf 221199)) (node (lf 614467) (lf 9297933724652820332584) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1099000914557960212) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 7748461254658811691028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 115459861659686) (lf 13221666949)) (node (lf 101716168335497) (lf 1135012670153392192) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 8265123224305089069100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1062964968028889170) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035389081661512728584) (lf 3457393) (lf 108864805060676) (lf 10035389081661512728584)) (node (lf 11289920813158002606098) (lf 756683910288834576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191327264458147414166) (lf 927841586850152502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867109) (lf 107761266884616) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 972878684649324680) (lf 819744752848519196) (lf 1044936275599687736) (lf 972878684649324680)) (node (lf 33539064438813) (lf 774704905868115996) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 118760074371160) (lf 778319) (lf 778319)) (node (lf 114852675792889672121417788) (lf 14764703756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826959) (lf 927848737299611694) (lf 990907372917112912) (lf 1826959)) (node (lf 1035945575865442498) (lf 8264961092519480180776) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 1062972119015325738) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 9002983976757023670310) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 119859854393428) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 105565330604086) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 846751500762972168) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3187075) (lf 120959835799626) (lf 12013707411)) (node (lf 65424633159703) (lf 9664364560) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 8855446067257749012544) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 7305757404690416893960) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 1134996726765027356) (lf 8560172059089269456956) (lf 14698373275)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976714764448) (lf 990866690986729480) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527037) (lf 1062957271447273484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12953329809) (lf 14362632278) (lf 9003074085033454960744) (lf 12953329809)) (node (lf 7047094341) (lf 8265105207707556298792) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 14094426194) (lf 8121098345) (lf 8121098345)) (node (lf 3522833) (lf 93463857414180) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1098979471933243428) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 981891933365026870) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 138550008840236) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 909834883244310596) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3391835) (lf 8707755008982864412714) (lf 11476885643)) (node (lf 59927477723149) (lf 1135026965952036954) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 13825114190) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 9002677715489687502856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 756694357259911184) (lf 134155183489116) (lf 1237139)) (node (lf 106115288719529) (lf 963849490866536464) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 1008919574282502222) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445145505848) (lf 972852292208951304) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730837) (lf 1135014319756378152) (lf 8117459212916736180292) (lf 121508719730837)) (node (lf 11806492703664705601568) (lf 6420241649148895789096) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 882786897200971796) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 101165002326036) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3227955) (lf 129749620490276) (lf 1089541)) (node (lf 22542605918217) (lf 1080966176089964602) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 8265069181109560524844) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314407980) (lf 945866978798223434) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 3309923) (lf 118759604551736) (lf 9731956871)) (node (lf 131403384971431) (lf 8264843985735028801552) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 131956025983066) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 8560036922513145774088) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416458901) (lf 981874338628845584) (lf 7969876246530466807864) (lf 12416458901)) (node (lf 138001394393243) (lf 92369446043676) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 9298140915524447191126) (lf 16980353243) (lf 16980353243)) (node (lf 16846250171) (lf 11140382732) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 1008900885470511148) (lf 7969903275824812474438) (lf 1319067)) (node (lf 1663171) (lf 100066832859176) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 111057050353700) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 8707691946493453205524) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 129753513033766) (lf 4764852231)) (node (lf 101166412513416) (lf 963883583041880142) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 1008900882584829996) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 990910671653404760) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731948680) (lf 3178869) (lf 120959433146436) (lf 9731948680)) (node (lf 133602945163411) (lf 7084324422609508073488) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 8855301948771138011194) (lf 1777753) (lf 1777753)) (node (lf 13724918087124272316500) (lf 115457848393736) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3959660571) (lf 864780749122306076) (lf 8560235107285029503032) (lf 3959660571)) (node (lf 68723839311917) (lf 105563585773596) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 74773166325768) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 891813885987192844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 1008913530592428078) (lf 1098997064119550032) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 8265006128515753967656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 12819333180) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 1098959680724140052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3408207) (lf 107763548586026) (lf 9731907719)) (node (lf 102816082649227) (lf 131954482479188) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 12214796342) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 945830694041518088) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3416479) (lf 14496235600) (lf 12013756563)) (node (lf 135802102669491) (lf 131951059927056) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 9298239982621621616704) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 8560136001704948105224) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 878297596123529256) (lf 945859281344397372) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 927827290783072284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876645) (lf 1062972116733624328) (lf 876645) (lf 876645)) (node (lf 9445872513900345131196) (lf 120952453726220) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 7046995977) (lf 9298167911833444024360) (lf 7046995977) (lf 7046995977)) (node (lf 108807751488355205487820840) (lf 14967046232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293461) (lf 13153894436) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1062952873400696868) (lf 1335429)) (node (lf 100616656707719) (lf 1080971125167358006) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 8264961094718503436332) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 990899676537126980) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3277149) (lf 11946033202) (lf 15944059559947)) (node (lf 129754989961386) (lf 123158389522528) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610181) (lf 138552290541646) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 801715503818375176) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12282159251) (lf 13087408144) (lf 882803388868755506) (lf 12282159251)) (node (lf 105565532897448) (lf 79172890951696) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 1008923970718318676) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 9002956938666584981512) (lf 8389615723) (lf 8389615723))) (node (node (lf 990895282853224602) (lf 878301994438541356) (lf 945863679390908484) (lf 990895282853224602)) (node (lf 869299194305118368) (lf 7084324435803647606824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 909808494965243924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 115458653700116) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1044956066809085988) (lf 1409392645)) (node (lf 57727112241161) (lf 1135014320964337722) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 963864884029325356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 122609640030288) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3244397) (lf 134152767569976) (lf 13892706443)) (node (lf 1071961176664260774) (lf 92368640737296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 15033368672) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 6936741458422261956616) (lf 16577880275) (lf 16577880275))) (node (node (lf 14564139157) (lf 1134996725959720976) (lf 8117459206319666413624) (lf 14564139157)) (node (lf 9224227824150620029098) (lf 8855193845887406506012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 1008926171352268890) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558109) (lf 12348489740) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826977) (lf 94568939716652) (lf 1098987168514834502) (lf 1826977)) (node (lf 15369543813) (lf 117659019165736) (lf 15369543813) (lf 15369543813)) (node (lf 15906676933) (lf 122610042732580) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 7305793440084505690132) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 8560118003799113007142) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1008919579315667022) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510223377) (lf 100067235512366) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 1099000919121363032) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3252619) (lf 111063962566726) (lf 1204243)) (node (lf 1089971177395601554) (lf 8855211853688846254096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 8265123232001670463546) (lf 66526963769431) (lf 66526963769431)) (node (lf 138554908754148) (lf 129751499767816) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537361555) (lf 107212853379100) (lf 8560280143281303289912) (lf 10537361555)) (node (lf 106115557187757) (lf 131951865233436) (lf 106115557187757) (lf 106115557187757)) (node (lf 106389051217826615441096736) (lf 882780300131205128) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139105067049149) (lf 1044936275599491084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6510092321) (lf 13087719478) (lf 8560262143176444936274) (lf 6510092321)) (node (lf 4765294601) (lf 927833887852838952) (lf 4765294601) (lf 4765294601)) (node (lf 15503777959) (lf 13289119814) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 9003001981259928535060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454789) (lf 3539279) (lf 115460130095146) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 981902379597906006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981902380672499858) (lf 119859250413626) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040714415) (lf 1062924286097981448) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3359103) (lf 16375513168) (lf 1220629)) (node (lf 135801968320663) (lf 819734305072136208) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 1008919572671791182) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 7748515291257270468616) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 878301994170105896) (lf 1098981670956695612) (lf 51131384569869)) (node (lf 532543) (lf 981870486714220572) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1826828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 990910671452045324) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368227) (lf 983075) (lf 1368227) (lf 1368227)) (node (lf 7047159817) (lf 7084333445201925619756) (lf 7047159817) (lf 7047159817)) (node (lf 1080992019110461608) (lf 15571083368) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473693) (lf 14496235556) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 972885277557686308) (lf 1335431)) (node (lf 127005875298439) (lf 102265520816186) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906611403) (lf 8855274919476792344620) (lf 15906611403) (lf 15906611403)) (node (lf 15772246187) (lf 122608834707526) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 129754318340146) (lf 9887652990688889487364)) (node (lf 15839232173) (lf 131954482544752) (lf 15839232173) (lf 15839232173)) (node (lf 51132995510293) (lf 16107044948) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 891787497707962376) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 878304191582781456) (lf 7231970454783723536440) (lf 14429905047)) (node (lf 67623924949035) (lf 8265123208911926280208) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 1135026961187029076) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 9932275724) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 927836092177694764) (lf 7969939303522319876164) (lf 270359)) (node (lf 1153027620231119008) (lf 8043555127638289121320) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 1004418175557320724) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 129752305074196) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 101166210285606) (lf 4630683653)) (node (lf 57728185999369) (lf 981890282822516800) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 1135001672419541036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906726061) (lf 972892974609006674) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 120958896275516) (lf 7600842263877932630150)) (node (lf 1466419) (lf 756683907872915472) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 16912449656) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 8117333079141820743688) (lf 16309182643) (lf 16309182643))) (node (node (lf 14564139145) (lf 774708756574732316) (lf 8560199078488010473528) (lf 14564139145)) (node (lf 1548349) (lf 774704903452196892) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1080987063925211232) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 13556596748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 11678277678) (lf 8560262136579375169606) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 11275272232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 129749620613156) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 8117450179329202356244) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 9002893904764476096550) (lf 13355835527)) (node (lf 58827026571307) (lf 1135020368882270286) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 864786791604420654) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 765686706262343688) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422740499) (lf 3449251) (lf 127556637229126) (lf 3422740499)) (node (lf 31339772796967) (lf 783705505637187600) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 981890277923520576) (lf 8120901717) (lf 8120901717)) (node (lf 16913440996) (lf 8560090965708674318344) (lf 16913440996) (lf 16913440996))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 9003056044246666379320) (lf 12550627475)) (node (lf 139100906021037) (lf 837755298235498524) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474265) (lf 1004413776705437704) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224653533) (lf 990895278289027084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100813469) (lf 13087801408) (lf 9003002018643323879512) (lf 15100813469)) (node (lf 7047159879) (lf 1008898681950863400) (lf 7047159879) (lf 7047159879)) (node (lf 62129454243881) (lf 655423) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375377) (lf 1044926379994693668) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3277139) (lf 129753781469226) (lf 1138699)) (node (lf 24741897609229) (lf 1080981571400237142) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369477) (lf 138550948364346) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946257) (lf 81372987424776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243039678052057092) (lf 3539327) (lf 129756465823826) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 864770301345923088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 8043744299713359953998) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122617) (lf 891787498379329544) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663780156267462668) (lf 927848736896958504) (lf 8560280145480326545468) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 8265123215508996046876) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 122609640030220) (lf 1876163) (lf 1876163)) (node (lf 1056863) (lf 9932406804) (lf 1056863) (lf 1056863))) (node (node (lf 10773096719422698307588) (lf 16912769148) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 102266124582956) (lf 1663051) (lf 1663051)) (node (lf 131957033566376) (lf 16376127604) (lf 131957033566376) (lf 131957033566376)) (node (lf 3490079) (lf 16375513124) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 990893079265738788) (lf 90119)) (node (lf 1368103) (lf 927848737836482614) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 123156845821996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960523) (lf 105015977574460) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033517067) (lf 3424599) (lf 8560136020396645777450) (lf 5033517067)) (node (lf 33538124849165) (lf 1080983768276009050) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 131954281152576) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242064) (lf 666607517010395144) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 85771907383428) (lf 117660831105059) (lf 134154915053656) (lf 85771907383428)) (node (lf 66524279136297) (lf 8855364976076177129488) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 981897976518230094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943320) (lf 9002902895471056437256) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914654638229) (lf 92369916461096) (lf 891820483728162884) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 1080949680529866780) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 81370236092436) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 9002758786880050085908) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3506479) (lf 1062958370958917668) (lf 1335443)) (node (lf 8486322024707295297670) (lf 981891933633462330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682628) (lf 8855301941074556616748) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727060930605) (lf 1044943972181205062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3539297) (lf 111063023042616) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 7600761199080276983824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400518164) (lf 14362280022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896947) (lf 1062924286098178056) (lf 7986896947) (lf 7986896947))) (node (node (lf 14563860617) (lf 107212048072720) (lf 9002857885863061717048) (lf 14563860617)) (node (lf 138001394393267) (lf 9298167898639304491024) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305051) (lf 8265123247394833252438) (lf 15101305051) (lf 15101305051)) (node (lf 16846315739) (lf 103358119837708) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 963877534184423468) (lf 9002983993249698086980) (lf 188431)) (node (lf 680003) (lf 95668786282536) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1564708) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 7969822183543728963604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 107762072748165) (lf 3408193) (lf 118758396592166) (lf 107762072748165)) (node (lf 128105521160359) (lf 113260637093966) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223439) (lf 8855419034664868462636) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091565) (lf 1062972121699680338) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389081661512712200) (lf 3482023) (lf 13153992772) (lf 10035389081661512712200)) (node (lf 11289920815357025861650) (lf 9297915697060171284496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061571222) (lf 100063611879478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867093) (lf 108860778528776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878685320429704) (lf 878301993364799516) (lf 1098979471933440056) (lf 972878685320429704)) (node (lf 68723570860077) (lf 9297933718055750565916) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 74773166129160) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 15570108428) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191210140627507527822) (lf 107214061338670) (lf 1098993765584617552) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 7084387486198430908456) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 12819251250) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 945837291111841812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3293515) (lf 97867943788586) (lf 1122313)) (node (lf 96218878664843) (lf 123156241842260) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 12214501430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 891787497707765768) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3219847) (lf 127556905664586) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 117657408552976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1008911877701107776) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 846751502105542664) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 891816085681651772) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 8855301932278463594524) (lf 139100905906333) (lf 139100905906333)) (node (lf 9445746397716005191840) (lf 990866691188293640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139104664395965) (lf 972886377069330444) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813457) (lf 14362894422) (lf 15100813457) (lf 15100813457)) (node (lf 5436383241) (lf 963862687287787560) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642281) (lf 14966997074) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 11945787428) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 103359462211620) (lf 1106053)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197963) (lf 7084369473998944649260) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 945863680263340100) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3440987) (lf 972870983906623530) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 1080987066810892384) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076869) (lf 123159127523406) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347177) (lf 747672307484622856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237127) (lf 774708755769425936) (lf 129757942218856) (lf 1237127)) (node (lf 12953526455) (lf 981863889644453904) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 9298167932724164952142) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955257345633878072) (lf 990866690986868744) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 846764701413228692) (lf 11544059948) (lf 8560181070686570725444) (lf 846764701413228692)) (node (lf 11806492703664705568800) (lf 94569274638376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 1004410478975811604) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 103364025614356) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3309875) (lf 990910671452045348) (lf 872488965)) (node (lf 57727112241189) (lf 1080971125435793466) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806795) (lf 8855364991469339918380) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788191944845590572) (lf 972888576562495562) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745239183) (lf 3342691) (lf 120958627840056) (lf 11745239183)) (node (lf 131403384971407) (lf 8855139796094808195088) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 14630715482) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846332147) (lf 9002758780282980319240) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563942549) (lf 981891930814890000) (lf 8560172056890246201400) (lf 14563942549)) (node (lf 102816351084699) (lf 6715371533333206204444) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 8855446079352376918102) (lf 14832853149) (lf 14832853149)) (node (lf 16846119099) (lf 11408850956) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1008913530458210348) (lf 945864778902536262) (lf 1319063)) (node (lf 1728707) (lf 102265856147496) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 115455096930340) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 9002839851673342902292) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 134151559610406) (lf 4764917767)) (node (lf 127555698237606) (lf 981897979403911246) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750412305) (lf 9298167914032467279916) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906676909) (lf 1044953867785855064) (lf 15906676909) (lf 15906676909))) (node (node (lf 10738606222) (lf 3277173) (lf 127556503011396) (lf 10738606222)) (node (lf 133603213598867) (lf 7600833256674315042832) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348821) (lf 9298023806540972556346) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781798484) (lf 118756383326216) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 9002956965054864048184) (lf 6107144219)) (node (lf 68723839311901) (lf 10469670940) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 12818907144) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 945857082320945164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509830173) (lf 1080971124630487086) (lf 1098999263142838352) (lf 6509830173)) (node (lf 5436399685) (lf 8855301938875533361192) (lf 5436399685) (lf 5436399685)) (node (lf 16040911015) (lf 13154902084) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 7969939277134040809492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3440975) (lf 108863060230186) (lf 92918464454791)) (node (lf 6862972516324592599178) (lf 13087211604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 105565599039546) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943791) (lf 972852292208394248) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3441021) (lf 14764703824) (lf 14161240211)) (node (lf 101717107859607) (lf 9664659472) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1135012667536113728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 8707709954294892953608) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 11275624488) (lf 972880879511273532) (lf 33537050976269)) (node (lf 9298023808194401632412) (lf 8043708243428550230044) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 942181) (lf 81370235961356) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 127550328799244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 7047159889) (lf 1080956277599633448) (lf 7047159889) (lf 7047159889)) (node (lf 132506789404841) (lf 14765514844) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326229) (lf 13288128548) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1098981670956531748) (lf 1597573)) (node (lf 127005875314855) (lf 864793393975787578) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 819749698234925100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1044942872669577284) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3293533) (lf 118759201898546) (lf 15944059559941)) (node (lf 15839109290) (lf 1135030262339436640) (lf 15839109290) (lf 15839109290)) (node (lf 48933972254741) (lf 14362001492) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541484) (lf 828737101985251336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642899) (lf 819744752043212816) (lf 8560172053591711318066) (lf 14429642899)) (node (lf 1531963) (lf 1134986279256752144) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1008926169741606996) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 8560262102494514708488) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282651873428) (lf 837764099630121004) (lf 972885277557784644) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 7600833269868454576168) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 105013293219860) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 118757188632596) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 1099005860212703268) (lf 2483134469)) (node (lf 31338833158153) (lf 927847087293972544) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 1008900880974118956) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873069) (lf 122610042732624) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 3260781) (lf 107764756545596) (lf 11745222791)) (node (lf 1071961176664260750) (lf 6715371526736136437776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 138553498501216) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 7453250292487068925960) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416458889) (lf 1135014318145765392) (lf 8707755016679445807160) (lf 12416458889)) (node (lf 9224227824150620029082) (lf 756690507358601244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 9298167939321234718810) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 12616957964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 107213927415852) (lf 7969939304621831503942) (lf 1269911)) (node (lf 125357547602052) (lf 119858042454056) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 120952655151140) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 882786896194338836) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 9002839861568947552294) (lf 11208302727)) (node (lf 127555698237576) (lf 1080977171206242382) (lf 127555698237576) (lf 127555698237576)) (node (lf 7583965201) (lf 105564793733166) (lf 7583965201) (lf 7583965201)) (node (lf 7584211051) (lf 1044956066809110620) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812111379) (lf 3375481) (lf 13288210502) (lf 1812111379)) (node (lf 1089973376418857106) (lf 774698308798349328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901719) (lf 927847081992372288) (lf 8120901719) (lf 8120901719)) (node (lf 16913441010) (lf 134149546344456) (lf 16913441010) (lf 16913441010))) (node (node (lf 10537361547) (lf 963859940924637212) (lf 8707854095871248138296) (lf 10537361547)) (node (lf 106115557187741) (lf 10469965852) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095537184) (lf 891787499385962504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719085) (lf 1098979471933243404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319069) (lf 12483584058) (lf 9002984000946279481426) (lf 1319069)) (node (lf 5973352519) (lf 8265069178910537269288) (lf 5973352519) (lf 5973352519)) (node (lf 9076870068535266164902) (lf 14966898758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 11140382756) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11342520453) (lf 3260753) (lf 118758665027626) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 123157785346106) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8855513644349823500462) (lf 1098953083653816328) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190509587) (lf 3383707) (lf 118761349382226) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 7600923328666862616592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 1080977167783460942) (lf 121510733439131) (lf 121510733439131)) (node (lf 1112522164304265398) (lf 7969876220142187741192) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85835946946058649289785356) (lf 837761900606865448) (lf 8117540273311982485564) (lf 85835946946058649289785356)) (node (lf 516155) (lf 1008892084881096732) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 108858027065356) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 1044953867785797644) (lf 1056891) (lf 1056891))) (node (node (lf 1400995) (lf 1335416) (lf 1400995) (lf 1400995)) (node (lf 12101532535098593296452) (lf 783720898799976492) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1080992019110461608) (lf 15839256684) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490077) (lf 14764703780) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 1044942872669356068) (lf 1597575)) (node (lf 6715398561535624495238) (lf 107214866645050) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611397) (lf 9297996777246626889772) (lf 15906611397) (lf 15906611397)) (node (lf 9224444023324234301610) (lf 945864779774967878) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 134152364916786) (lf 9887652997285959254020)) (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 983124) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986913395) (lf 74772159692808) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659209) (lf 864780748316999696) (lf 846777890384609336) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 981863891657768976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1080987063388209236) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 81369229328396) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 927848737165393964) (lf 8117513256112264724548) (lf 270351)) (node (lf 1597507) (lf 8264916056523206393896) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 972858889748545556) (lf 7047258149) (lf 7047258149)) (node (lf 9445859000902036996286) (lf 134150351650836) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 103365233573926) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 1008911880586788928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 999912930287337614) (lf 8265105209906579554348) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091621) (lf 1004421478253002834) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187857) (lf 3375473) (lf 127555966140476) (lf 1187857)) (node (lf 63225878470707) (lf 7895963147455695224848) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 864791189650931766) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 97865662087176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828750302433935496) (lf 878296495806578716) (lf 8707773031077955321912) (lf 828750302433935496)) (node (lf 35738222026797) (lf 8043555121041219354652) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 9298240000213807661152) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 655372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 13087653934) (lf 9002983994349209714758) (lf 1237135)) (node (lf 127008023109831) (lf 138549740404776) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 12819152934) (lf 7986798663) (lf 7986798663)) (node (lf 17248952513) (lf 9002893894868871446548) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 1044926379995037734) (lf 11208417415)) (node (lf 58827831894059) (lf 117653516222499) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 8265069182209072152622) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 9126903816) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570453523) (lf 3473785) (lf 129755660517446) (lf 5570453523)) (node (lf 65424767508519) (lf 100065222246416) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967257) (lf 1008911876090396736) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 8117396129536604045320) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1008895937198424092) (lf 9003074058645175894072) (lf 14698111123)) (node (lf 139100906021021) (lf 8855274910680699322396) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890961569) (lf 122604673957896) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304224653501) (lf 1044938474622779404) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319057) (lf 13825761358) (lf 8707908156658962727000) (lf 1319057)) (node (lf 5973270537) (lf 1080956277062533160) (lf 5973270537) (lf 5973270537)) (node (lf 7047274537) (lf 1564752) (lf 7047274537) (lf 7047274537)) (node (lf 3408145) (lf 11408850980) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3342675) (lf 134151828045866) (lf 2885787659)) (node (lf 59926403964965) (lf 117660831383638) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327403610195) (lf 113262583201856) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695761) (lf 6936642379230459625480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981046450943836164) (lf 92369916026920) (lf 134154512400466) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 9298023783451228373008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 8265105228598277226574) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077785) (lf 7748524298456525225992) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736230924) (lf 92369916166184) (lf 8707854098070271393852) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 8855419025868775440412) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 118753631862796) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 81369229459476) (lf 1007727) (lf 1007727))) (node (node (lf 10773348923201055662114) (lf 16913031292) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 50033081278475) (lf 105564659515436) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 16375513183) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 891813885987192868) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 1044936275599491108) (lf 155659)) (node (lf 30239724216359) (lf 107214598209590) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 131952938975276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 1044938474623066172) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3490135) (lf 9002857878166480322602) (lf 11476787339)) (node (lf 59927477723173) (lf 1080983770423492698) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 12885884992) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323209296) (lf 7748299118475156291592) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237015) (lf 734172510832263184) (lf 127558113624156) (lf 1237015)) (node (lf 66524816023593) (lf 927820696129224720) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 9298140911126400680014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950812216) (lf 7748542312855034740744) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506840682645) (lf 107213658980392) (lf 7748524331441874059332) (lf 121506840682645)) (node (lf 11806492703664705601592) (lf 9298239962830412316700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 12819005460) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 93468420816916) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3162419) (lf 118753162035236) (lf 1597587)) (node (lf 1384489) (lf 1008908582051905594) (lf 1384489) (lf 1384489)) (node (lf 15839494340) (lf 864785694508711980) (lf 15839494340) (lf 15839494340)) (node (lf 13429788193594314408036) (lf 1062958370959122502) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3162467) (lf 12348686392) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 702640712344371216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367)) (node (lf 8255332435) (lf 91268592222216) (lf 8255332435) (lf 8255332435))) (node (node (lf 14564139159) (lf 963859940119330832) (lf 882806687403638840) (lf 14564139159)) (node (lf 103916399583387) (lf 9298239956233342550032) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 8855419057754612645974) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315707) (lf 108856349065228) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 981879287706239020) (lf 9003002007648207601732) (lf 778263)) (node (lf 1614019) (lf 7600842277067709333544) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1826852) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 8117396136133673811988) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 120957419880486) (lf 2617319431)) (node (lf 128104447402121) (lf 113262784577614) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 9298140892434703007788) (lf 7583965263) (lf 7583965263)) (node (lf 16175177901) (lf 1098993765584617535) (lf 16175177901) (lf 16175177901))) (node (node (lf 87970662170760) (lf 3506545) (lf 115461874925636) (lf 87970662170760)) (node (lf 102816619585683) (lf 94567664025616) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 1008906380142968886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250681444) (lf 111059801817096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 972878685320413320) (lf 837759151358033948) (lf 7969939296925250109496) (lf 972878685320413320)) (node (lf 68723570860061) (lf 100066027552796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 666607518017028104) (lf 1827035) (lf 1827035)) (node (lf 114852675792886373586534460) (lf 15838576652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 963877534318641198) (lf 990910671452045392) (lf 1318945)) (node (lf 1035941177349128326) (lf 7600923341861002149928) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 12819300408) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 990873288056635412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293831) (lf 3342667) (lf 101166478721066) (lf 22541129293831)) (node (lf 129204361732267) (lf 123158389325908) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 123157516910646) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 909801896485683208) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3375485) (lf 134153975529546) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 119856431841296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 9298167925027583557696) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986798647) (lf 7969840191345168711688) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 774711505823563816) (lf 8560181066288524214332) (lf 1286173)) (node (lf 864795044787617948) (lf 864776898415689756) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564941984) (lf 1044909887320743944) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104127525053) (lf 1062958370958917644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15101075617) (lf 14631067738) (lf 15101075617) (lf 15101075617)) (node (lf 7047159877) (lf 8855446054063609479208) (lf 7047159877) (lf 7047159877)) (node (lf 7584161833) (lf 14497079384) (lf 7584161833) (lf 7584161833)) (node (lf 3227925) (lf 12348489764) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 990895278289027108) (lf 1138821)) (node (lf 96218610196615) (lf 1008913531129298998) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772377291) (lf 7600878308063751618604) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3490139) (lf 1062942977796210730) (lf 13624500363)) (node (lf 130304812884139) (lf 1080987068958376032) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672078421) (lf 131955220676686) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837160) (lf 765686706262540296) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1499287) (lf 878297594512916496) (lf 134155988795496) (lf 1499287)) (node (lf 12416639145) (lf 1008885487811330064) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 9298239990318203011150) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1044909887320621064) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084564) (lf 13087637548) (lf 9002902928456405270596) (lf 990879889489084564)) (node (lf 106115557171361) (lf 6715389554328785485864) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990819) (lf 891794096455729172) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 107762072190996) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 1044953867785797668) (lf 1409359877)) (node (lf 31338833174537) (lf 102265521111098) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 927836089292013612) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314358828) (lf 1004421477716131914) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892722831) (lf 3211625) (lf 127555697705016) (lf 13892722831)) (node (lf 131403384938639) (lf 9297861653864642740240) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 138553095848026) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 93467615510536) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416360585) (lf 1008895936393117712) (lf 9002893914660080746552) (lf 12416360585)) (node (lf 138001260109995) (lf 7084306414808068325404) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 9298167937122211463254) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 846770192460890124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1080958479508570156) (lf 972886377069412422) (lf 1319055)) (node (lf 1613893) (lf 105564391079976) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 122609640030244) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 846758099175309332) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7305739406784581795878) (lf 4765048839)) (node (lf 127554691580040) (lf 981897981551394894) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434513) (lf 1080958476622889004) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484269) (lf 1062968266563772504) (lf 16980484269) (lf 16980484269))) (node (node (lf 87970662170760) (lf 3309941) (lf 129755526299716) (lf 87970662170760)) (node (lf 837769598262853778) (lf 774698306382430224) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973401685) (lf 8265069188806141919290) (lf 5973401685) (lf 5973401685)) (node (lf 13724936103172250566740) (lf 120955406614536) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 8560262128882793775160) (lf 3959644179)) (node (lf 68723570745373) (lf 117658213859356) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555800657) (lf 14966390792) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067180253) (lf 972878680487821324) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346513) (lf 1135014320159031342) (lf 1099005860212703312) (lf 4362346513)) (node (lf 5973270597) (lf 864783495485456424) (lf 5973270597) (lf 5973270597)) (node (lf 16577781959) (lf 13154115652) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 8117540251321749930004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520455) (lf 3457359) (lf 111062083518506) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 138549404860500) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 12482936890) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 990866690986311688) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3506557) (lf 15570108496) (lf 14161436819)) (node (lf 135802102669479) (lf 138548129792016) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 963883575726997582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 13087604776) (lf 990895278289190972) (lf 51129237020685)) (node (lf 1135011022429847708) (lf 8265069172313467502620) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 1564684) (lf 876647) (lf 876647)) (node (lf 9445872513899808129212) (lf 129749620490252) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 5973352457) (lf 1134999473396580392) (lf 5973352457) (lf 5973352457)) (node (lf 132506789388457) (lf 14967079004) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375389) (lf 655396) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 891820483057057828) (lf 1138823)) (node (lf 100617059360903) (lf 927843788759089210) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 7084387488397454164012) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 909835982755938374) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3318163) (lf 120958225186866) (lf 24740957921293)) (node (lf 129754989961386) (lf 1135030264486920288) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610133) (lf 14630469716) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663541480) (lf 846751500763168776) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12282159239) (lf 878301992559493136) (lf 891810588123512882) (lf 12282159239)) (node (lf 33539064487979) (lf 8043744265628499492880) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1080983764853276756) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 8560280116893024223240) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282853224596) (lf 878304193461829676) (lf 1044942872669454404) (lf 990895282853224596)) (node (lf 9445602264933595545760) (lf 774711500521963560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 122605479264276) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 120956211920916) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 93469628776486) (lf 4630618117)) (node (lf 57728185999397) (lf 105564055699520) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 1080958476085788716) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484331) (lf 134148203872319) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3309933) (lf 12617121852) (lf 13892706439)) (node (lf 1071961176664227982) (lf 7084306408210998558736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 16107110512) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315731) (lf 765686708812726280) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563942537) (lf 756694358065217564) (lf 9002902921859335503928) (lf 14563942537)) (node (lf 9224227824150619963546) (lf 9297915703657241051164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 1080983765390327898) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 13153894412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 1135001675037114412) (lf 9002956972751445442630) (lf 1269903)) (node (lf 1630279) (lf 123156577386536) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 122610311200804) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 7748515297854340235284) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8707709970787567370278) (lf 13355786375)) (node (lf 1400875) (lf 1080977173353726030) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 11677630510) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 666607512983797768) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 3408249) (lf 118760544075846) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 9297933711458680799248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288981) (lf 8265069192104676802624) (lf 6510288981) (lf 6510288981)) (node (lf 16443654372) (lf 7231925392399170682888) (lf 16443654372) (lf 16443654372))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 9003002001051137835064) (lf 12550643867)) (node (lf 139101174472891) (lf 138548935098396) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095471648) (lf 1004411577682149384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224719069) (lf 103359462211596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813393) (lf 13087752250) (lf 9003002015344788996178) (lf 10805813393)) (node (lf 7047094343) (lf 8855364989270316662824) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 13557555274) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 828753594659684388) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11342585993) (lf 3162451) (lf 120957688315946) (lf 11342585993)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 131953878499386) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974385) (lf 666607514057605128) (lf 1974385) (lf 1974385))) (node (node (lf 1243008891726479364) (lf 3408255) (lf 120960372670546) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 864770298930003984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 113257751412814) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393785) (lf 8560172030501967134728) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280084) (lf 864783498371137576) (lf 8560262131081817030716) (lf 85837127663781805736280084)) (node (lf 516151) (lf 85769960718364) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 111057050353676) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 1098997064119549964) (lf 1056887) (lf 1056887))) (node (node (lf 1466531) (lf 983107) (lf 1466531) (lf 1466531)) (node (lf 12101532535098593296392) (lf 8264925065921484406828) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 128108541542568) (lf 15838576735) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522845) (lf 15570108452) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 1062957271447273508) (lf 1204363)) (node (lf 8486322024707362447522) (lf 963872585778118714) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14765605060) (lf 7600923344060025405484) (lf 14765605060) (lf 14765605060)) (node (lf 1941613) (lf 972886377539240006) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 103366441533496) (lf 9887652997286160605188)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 16912449620) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 972852292208590856) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376981) (lf 927831143100301328) (lf 7969840217733447778360) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 9298140877041540218896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 123153356161108) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 972858889278226444) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 94568939421740) (lf 9002956971651933814852) (lf 778273)) (node (lf 565315) (lf 8855211866882985787432) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1044916484390510612) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 7231952420594004721684) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 107763280150566) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 1080969474624847936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998050958) (lf 8855401020266358947884) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177957) (lf 990907373118521426) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361882121) (lf 3408241) (lf 129754989428796) (lf 44531361882121)) (node (lf 63225878437907) (lf 8264898028930557345808) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211661586583) (lf 8265006136212335362102) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 101164197019656) (lf 2007157) (lf 2007157))) (node (node (lf 972865490509791368) (lf 10940022812) (lf 945857082321141816) (lf 972865490509791368)) (node (lf 35738222026781) (lf 8264916049926136627228) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 1135030259722158176) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419772) (lf 14093533196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564823) (lf 878301994572759086) (lf 9003056051943247773766) (lf 1564823)) (node (lf 118211393151111) (lf 7600878305864728363048) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 12819185706) (lf 7986798631) (lf 7986798631)) (node (lf 17248821441) (lf 891794095449096212) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 9002956955159259398182) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 117660831105108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026200147) (lf 927837188803641390) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449927727) (lf 801715503818178568) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 3506553) (lf 13556645962) (lf 10134659219)) (node (lf 30239992635415) (lf 105562780467216) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 105561170018368) (lf 15101272279) (lf 15101272279)) (node (lf 8121147507) (lf 8560117987306438590472) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 7305793462074738245692) (lf 12550627467)) (node (lf 106115557073053) (lf 9297996768450533867548) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 945830694914506760) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224522429) (lf 1098981670956531724) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1581217) (lf 13826023502) (lf 9003056061838852423768) (lf 1581217)) (node (lf 7047012361) (lf 92367030485032) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642341) (lf 778320) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 846770192460890148) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3391829) (lf 7453313361573549899818) (lf 5033271307)) (node (lf 33538124898317) (lf 1135024766928781398) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369429) (lf 12885590080) (lf 48933972369429) (lf 48933972369429)) (node (lf 111225898279995991999184976) (lf 7231790284410349322248) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1243039678521843716) (lf 107213926793251) (lf 120960775323736) (lf 1243039678521843716)) (node (lf 1515577) (lf 927820693713305616) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 963883578008715342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 7969885227341442498568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186389) (lf 107213658685480) (lf 9003002003250161090620) (lf 103914386186389)) (node (lf 1564855) (lf 9298140883638609985564) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 122610042732556) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 91269397528596) (lf 1007711) (lf 1007711))) (node (node (lf 88255274378863047984037892) (lf 837769597188259894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694914) (lf 113261241024556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 972875382422962226) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 101160438923300) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cbe0ee80cea65b055c0c64f8590aa233a7c0cf811f0920469478810a657077c1cc5329a576233a993c05926460882992c6310c7a164a157c79d055e0712991c0b5016200a282cc583003a08827e6c53d0f6615527dbcf97217605b47a14f839f0611f424b84931f6d3e0e7c1848b090e3ee27c1cfcd093e466a23ac3ad08e93e067c08f83093e41627c0c48b090e3e02990c381015a48a298fc14b02ed4c760b080a903894c6e3d58541262e1174444888b11ea23ac44c8883255e066c25753198b5617da82fc7ab09b2146482f81cd114a05dc3fbc84f0fed4c160e99304a62f054438d845d09d94c5639183328ab314f42ac43b580820ed2989c5490a8a1382988c5c90bed4c3e33286630b254c361bf810f05e94c2e29e87ab255e1c14984c89d11b3236c46c505f8a7a073428c85549cfb39f482f817102e6395a82fce8902da39ba774c5c90be539f673e8e6302de3ba282dc7870f1e1da223ac6bb08e93e167c2905f0912416a983d0d11f3a122487e447581de11d2982c53d0f661554981d27700e54c061d5861b0b254bfe2c1801d04450cd61be8334a5fb06ac0da813ca5f7180c03e857304be22b440dc84110354be607284769b6f4bcc97b4db39b6e36bc23c8db2a5ef015411152f58a8e152423852f38ba217343ce42c383e20b0a978c1d502794bbe1458f20a5db0eb40728474a5d71c8c19a526f8f6a49ba974c7b9072d4b9e1d68474a5cb07740a252e3821e0bea970c3a90b8e0f1a8c8d18f232210ac8cc521f83e6172410f4821a43e2082352c0a3054916fe2df86a505c215cc10587cf11590cde1be8336a5bf0df43918336a5bb055c0c952db8c36023c13952d983ae033215bc381056d4b5e1bd81d907254b5615992d38ce219b42c952d183de01f413051a3a5a2468c1ef9188a5a30fac1e991ba87371efc1cd52cf9d7e02fc79952cd8222131290dc3a30c12486c96252cb806e4b0a964c1ab036a04fa963c37d0d5a1ac419952c583de021413052c38b420ec242ac89710a94b060d581b502894afe06c8039091648dc95ed23101f54aee44b87eaa5731d8c36952b78eca1b52933c39f02de48fc93392b590ae1fb642087eca567076c3c987850a66159a958c57f0b021cba904c5d324114abe26c8554887f1514057843ea55b0dec3df81e7072d4aae3df81e707314aa632d837901460a8a953c0ad01994a961b192a38f720e621c5c7a506e6074c1a5838aa543196c3128684a53f1e9c1c4529d8a7a1ebc22b8556a537078c1cc521d8b3e487294cc6a1092e035c07d82c3104f03443f245698f7e15a2068c8e3104d032e06881af019515a62a281e70ad1051e05780c88287050c0d6814685cb0ddc172527586e649d294bc3a900b602e41e5529585d24822165c02924260b2c17c52938a924854014815303894a46421928f91ea2082946c89b0fe323ac3f8528b83be4a260888144a50f1c7c38e8592a50b3fbc820822b1d9108860f98220a41307cc904528386f60e6a940c1a3018149fe0f180d0a4fb0534277527b8cb61a1a93cc65b040e0a92912c54b0172489293bc84b1143228c450527583a60e32939c71b02a20c72938c37d0e5649be331879ca4db079c1cd526b8d7603bc1695269815a078c06341978d561b5a0cac1950356065a929c57324a618b2933c49f01ae03f2932c59d0401498e3348694a4c30a1c101525f8e461e7292ec7b50ed1496e4598802a4b308e40ff52578e6a18b292ac57324a722c447188a6a4a31cd424e86cca49f07ac01a828904054936144867d2497180431452498c060a0c3145247864e0712459c8d31165491645886288f971f2c46686cca4871bcc08d82f8a4830f8c8a74129825204740e2523f8b4a00ec24f83b0a47b1a34345879ca4771ae439682d4a473122c06c80fca46f169c10152358de6046c262523381fa48c640287e991761fa2917c09d10bf217c47187d0813f05bc04f522d8cce1a52915c1af035a0adc3ca82faa45319a415b462f8e42140a315c5450ad115ae317856b0c5504ae0958699823e0712349c6930f121a62070c6010c59037e07080df0389489e41388e311954896339843ea4470e0415a47738a9619cc22147718ee21e143b951fd83ee47f2407c54b087d1f3e3e7880ea4431e0c34388f3243f23d445e485991c6217a3e2c7c510b120564718814a43b1cdc31648af8222071243dc7cb10f51f1e3e388ae90c321844698878a437100c3e6881890cb217c47188b0901b239440642b187020ac23e6c7cd10c9202e471880a90570e9c1da48179056234c40b521981ca041290bc89f0fbf23143ef5215822a04640145213822e044c0145211821a042c014439986f60e62907c72102b2140a906c0a30185482e34a85ab0d2d48260308222a40f151c204843ea40b0d540ec83988db720dc47a88e680e70dcc1c5406d80da01cc01446d58db615e436a52039e5a0a2483d52019e423fe41418fdca3ff0a247a451fd81c61ac416951fb835a06d40c951f983aa043c0a251f78f161e241d483ab088547d60d781b7032547ce1e883eb07ce3bfa0ffc1eb03fd47c60f98581059208928f7c78d0f0a055c19a51eda17e19f485e51eb8f1a1e2c8f4c05900ba071278cd1e923d600b40188f18a3d747a473b80351cad47a60178033007239628f3c281050e3f728f2c1d30711) (ReplayFast.packedGroup 6 0x4df409d9388a71f04ec31553898a6615929bec5331d9d0e3e65d8b5526fa2d5465d838f190e0dc43d381cb27114e360a68715271711742765389867601cc42588a1261632cc9c2c1e126e24e129c3c88f0186316405080a504c6488c3398c90a70b18ac2b392b7193a137c7488ffb02623dec245849f1fe23fac1da85790a4a11c29b8c06526e10e3e1c7934ca707155c9c0c8a1118d4dfe3349222a5ab19cc911438f96aa32ec1c78c8706e24df419d81cb05fe32ec3d383891096228496a8cb326174c2c2ab52d5a5aa04ec9b8c1e126e23a4296ac1e126e23fcc748812f25a94df628e8c9ca6f71984152438f871e32cc5dd937b02763a4403480cb15d94dee7f9937989ae3272985c451088a4c2a9bbc5af0b8e17da9bac89b119a226441b833b06a631e40a58717063e1d0c12b861f05293e0e7c19306a6e704ec065438f871e4dc4748813b025e3fcc96ad2d51ef54dc65dd806500d22bb431584df1fde033c1ec80af01560f147f6533b81864cec343536f8fbe1fca9b6c87b10a54dae38a84eca6d332b41fd88daa6cf22142575365837a05129b1c55526c31d0c9afc8cd11354d7694e935ba42e030a9acc2331fed0e6e1bd839aa6af14cc2b3531b8cce4bfc98d880e9037206c3fe5355915222629a9c15919594d460ec928280a7014402981c4a69f16ac2f9534d83be4a0a9a5c1a911554d26060868526771f8c46453278b563ba298ec6670d1d4c6e65683fb0e2a236a98bc0a501854c2e6488cb725f7191c91652ef8daa32747fd848f092e3fd40c58f7aa5c7121c7c752d58daa4cec64e52c38c8e498a95fc66905654abe07786bb05a94a86006801902094a7e3a0859f0e850abe1c082aea53307bc97d42cb86fe0b2a15ac1f3056949f6371931aa4df1364985526d86fe4b8a2dfc1ed0b7d499e1c092d49b6f07cc6db526583e24a6292bc1f3264d49463d592aea46f1e8c950409f8066027a915c59f24a1486e2cf9256a3cb151c98e48fb8a7e4c5a47cc71f24dd23de042921a91eb0a1c97746a586f21a92479c373253d23ae0f592be91d30e7c96148e58076499a471c7bd0d29236e29f927c91a706c491548c58f7649b2451c039246d225e0f5926483f707ac0fd438d86e60e32151c379054509860f7826084bf07bc12f44078746101a447c1cf2419155e29e855685cf0ddc173420b83da082a152c3790549100e1d18402854f0de415342a186f20a82100c1eb040107f60f581fc840707ac10142c583e20b12160c1f10581213e1b991e487130dcc1c4438786e60e1a1c2c37307090ec61cf83b088cb0e9423243bb87420eea231c3a508c511a61d2846889df14fc27744318a8610c23fcc84f0ff12136427884c8fc7213c3f141a9914606a23fac8a30fe921c645188709083228c44747e191461f82404c84110111f6642087d8905f21044174895912e22523ebc8970fad230e46288c290df2314437485d918a217240fc8c5103d220646d8880910b236c442485b91b6216a466c8eb11d1222e475888a90ff23ac43f483991d620e2454c8f511511f2647a87c8911323d4444486991ea21a241bc8f5106d20c647a8830917722ec46648939176224a41fc8bb107d224646988908fa7234c3e9483591ca20d2453c8e3114d1f0e47187c290ef238c43b478391f61e0a456c8f70f0522ae47c8782915323cc3c14573915215ca453c8a70ae51ff645685728ff722ac2b941a98ff606a23fcc7fd03511f263fc81a880171f2400547c38f86002a930c1eb0b3e498218ec37506390c7e1ba831e89db14fc27644af8a8212ba258c541096110ce2a1843288030e8c2004405874610121ffc3a307fd119e1d284668aab14f42aa45518a7a15422a9c53d0aa53f360e98fcca62b0df498a43b5874e0ed2317c5470c5d4ba61bd92e88737079c1cd52f783e64bda966c54925994c060fa9300a5d70df497552f9875a4be294ac5d325294a760e8929ca4eb1ecc93a52c58c124b129a3c1e3254d48fe1cf923ea49f168c927523b83ee48ea939c37524e548a61c09228a68b16bc415520f8a5e483a159c38105650ae61c082b88887152c221426d83ea09b2138c1f504e109be0fa826e89ff151c27f44158756105221ec54b087910ee2a5843a8883152c22042f786fe0bda17dc37f05f50bf61bf82fc88e30eb4238433986fa0ce2199c37d06650cc61be8330844707cc111421f83e6087a112c1f3044909ce0fa8272859f07dc16742d383ee0b4a239c3ad08e508760f9821c87930ea41e444c98a921322263c549098d13162a484c485eb0dfc17a42f986fe0be2902c37d24090b5e0fb82d685a307dc16842d583ee0b5213ac1f504e90f2e1d483ca878f0ea41e343c387520f0a1e2c3a9078911de1d684768983152426044c38a92130a1cac37b07290e5e1bd839687270dec1c945658a8a159297fc667240d141e2a385068a07151c28145018a8e1402282c5470a09158e2a285628ac315142b045678a8a159a97ac3ad25e94b6e0fa92da8b23164497f52a583b24a9291ac549246949ae0fb926aa4870dfc92153438b5a1b4a9a0c6690d2d4cfe06b82c3104e03f299ec0cf00b2088299dc4971ff50ad610e82230b9a0ad299cc17f03891fae44b87eb01f54cde2c086d29027236c40948879146221a913d22705854cd67c286caa66732dc998c6690d21)) (q (ReplayFast.packedGroup 6 0x4f462298aeca79f0a8465993cb83c64f269db93c5888a3242940d3610aad31ae1508cb303a21e9419d851b0aae226c44f87f10fbe31ac04b93d098d74a040bc42a1818a1eec9da80c50f764bbc65d82a1190e1e9c06287bb06762d540e580731096211442087f5119a4d9c9d94bbb8b920882150c0c50f76079c2b48c6b17760a845768069279e4a0a635c0c50f7631ac9dac531276707842b34ca583b614d42b34c6b818a1eec9778c6b1976321c3d380c50f760cec5aa83710396191c0398843251e3294576939188924e429b3c5090a4a32b464e814d0e2a13b40bb848b0e81329632387bb03ca033414a869524c6028412b865305463162635c0c50f76079c2b382a115da11246488667245a1a5c98c841b117f171c21d43f98996066c26f830d194a31ac22e938d0dd24d9c44642a183ce1eec9e440c597760cec65b80c50f3e0fe465982a1117e321c3e081d300e60d741b2884b1086212463c8c090fc220dc46193b3276a2bb29d9c8bf07f232cc06282a10f820d7463c836503ae4eca45fc2a107f232cc062879f196e2eec19d87b906be0d5465d8c0918f2189438b93d50bce1a0c45f88cd071e1d0a9d8c1590a090a861fc8cb3196e0cec5aa81cd05424fb464353878cb210c2150c3f919662d540e680c50f3e32dc3dc8cbb0a3611442ab93d30541216e03480c287f303143c487870f3e32dc5dd833b0f7e321c9c381db0a664ec42f3856309964f1457681cf00d201cc423884910b6230c1fc8683075e187c21353c58a66076c2b185e7278a231c4648871109a4ee41c3819d05fe0c0463584df021e0bec6529371192202bc220814700ae174c1e453c58d0e49ec32c8c59192202e496c53b1a70e076c65b844708aa4f2a9c3ccb7177603143df8c870f6e32ec3c4879f06762d541b8836b03964ef442587e127624f145768069270d4f165aa8c8717764ef442488c303ca179c343927b0cb2316464880b901994ec69ec8b55190e4ef44258841088e324421f83fb081232b42ffc14d0a2a0e2e38a84ee85430cec9dd40c5847a2eec19d8cb7278a0a841b1835d06ca14dc6438c0907161ec465981d300e6212c42188490fc24a3c46185ff15da115c2f380690d060a2406245ff996e302463c81d727610a8665b833b16aa0a8464381cb0bfe32cc9f6c45127d74ea49ce53e5881214122ffc33b196e2eec9e28b550542321c9de88491186212c3f087b103961cc411e853127ca4ccc57685e700d21a1c34180c50bfe4fa62d18289249e4f9e92d862ca7cb159c0f293d988aa2bb2150cb55196e4f1419d836106ae302463c814b27b232cc9f282a115da025c9d4928d839a4a32150ccb706762eec11e93c506c230241ab8c7927b232cc9d481cd0f5e052c2ab889b11421fc40bc828904f60a829f2d3c5196e4f649f0c45119650a86412883b118e0c7c3be93470d02316411682a0a7b314c40f38566a78b0cec65d93c525de32cc9ec8c8703a64f849f1c38f27394f8665b845708962bb49efcc9127bb075c9db53db881a02429eccbbb196e32ec11e93c525de32cc3d1833b06be0d546048c790c4a1c5c9ea824118b2179c34188c7117a22fc3f08837119a1d0c284850d195a05649ec8aed03a201a406180c5034609ec18f53d983b249a40c7812f25054f5e204922484831c5c91b865b04b222f4947883704820a8a9eac1d908ae112c9e5caed276e32429e2ccb719761e8c19d8b55278a4f2c659851b039a155c9ce93bb190e4f4e31293d1a6ea30229e5d3c516aa2eec65b8cbb0f460cec9e58c87277a212c42488411186179c93d868718b21df432c8c91244a0fec2048cad029a145427753cb9776079c9e58aed00d24a0c2b493cf82763b229e6c8c70d0d4f2e0f393c98ad249fc9e3c13b25054f1665b844708a211546488cb315da4f0e05793c183ca03329dfc1630e5a1412344c795098d1a0e34487790d054ef60e593b8a777226c44f88cd11861d0c3be8684a7731ec403953b7815e03329dac45700d2179c06280c30d0e1a2414181a30efa0c7a9d9cc870676074c60487b300e6210c9478cb72763033405080ad18b2196c12c82a2a75f1f8442553ad815a488a9d5c7b300e54ea628c8c9ca74b05bc7cc528da53a4a340bc5385889a115c9d2423d847a4e146598fef274f114422293a5996e32449d1c64324594e862ab88a110494e7e056937ea73b1ecc9cc8072a737050c0878312a73349dc2ab5397814a10c29cac5ad0bed4e4e4618686a72348b464853898a62159a9b8c659077210ca9abc84d11914cce0f28566a6074e042ac423d847a32ec9998cb3071f145c64e438b83b6159a11eccbb047a321c3d3838f06760e2c57681cf00e6212c45093031966114c2ab53038a663fd21c5ccbb047a321c3d3838f03aa0cec9818c0906d20df40ab93331966074c1c59305109613444508ca50aae15240888445038a02bc6485333a5de0e3a981c7a706764bbc65981d326064c2a977c1d526ad09060d1831e847b32ec9b88cb30f4a0e3c1aa8c790e2e07545dd833b25060bfc1868c6b25de2bb4229806903a2155c44e889b1026233411e82410e86081c2eb85e70c3e4ccc62c52ef871e0754941830d06aa0d7c9c4813b25de3fca9c4cc6b18f230245dd9269018e316405580a904b2081c10e826d206d4df60298078a6e30e3c0ea928326e2) (q (ReplayFast.packedGroup 6 0x4a3c42692a904fe4eaaa1fc28b05064eac94892a8871f48dc64387af01460314a1e929d0ab214248fd838f197650fc95482572883193c14b543f8996209494787e11086030c93a806505fe07540a25237a54a32ec0ec87af018a4d4c94e889f287a230c91b8c08a6a70314284850d26a6064aa1ec65b1132227c94788c325521a1412b861f052d50ee3e187ff040550e61a687a700e550de05180c0a86b146c3d28556a8671ee49955431a656098c3c28789066e06dc9fd542f913e230c3ef8899251e028c32d927b0d4a08cc061542da556321aa15c0c50a12143c3b78721195950a638b831e98d71eec2b349f78c2209ba062c9f7018922be2da882a8dcf152445740c598d61b9c06294231965509e3d39420818b4f4406254258f7a1a5a062cc6b0dce0314a11c7bb25dd50860398743283f2334422541d90ba227a9bcc103020200a2062caed1966031464387b303a20cec9bc93aaa833096418f40c598d64f24062540b910a12c29b0c4df251131ae373936103b632dca05941918d62bb2a0cd40b08aa32daa05d3610dce502c652c7b71949502e37393610a66076c65d85670f0a1b5464e90ed21e6144439a8499195a43c48628159083214129b0ccb719661ebc22886e726c20d8c64381d306764ee49bcc84b11424de42ac54038e4205649f25361997632cc65b936128060e3c64381d32815500e373835f18120d5463c80c506760904a015303a6061a129b0ccbb196e32cc19d8aed03a24d84643838f26e94d86373833b06be0d546048c790c4a1c5c1c79360a7534c8c91153618f5e4d8494e538587f610c2946c09728311b9e373928d270a4e9ea0b8cb2a70b1b9c9c293a9196e1ed49d353a988a24e12336c2b1056e19b4139538596aa073419d9385275250729f5c1b70c5d4ea65aa81cd0dce0cec3dc9385a7d6321a946c6e7251a501c659528d95da1b9c9d48cb70f6a4e1457686e7275232dc3da8643245a324405286e7275232dc3da8b55251a302404b81c9018a0cec06087df10924eac9858c86a7532d5419d928d18124ea493f541da6160312a0dd2170ab15066051825901824aa4a08d28f0fb54a3694689f715d94fd603b81dd27ea50360de813ca51b4a34373940d19664ed63da93b4a81b1b9c94687b5270a5032946d28d282232cc37394178f6e07949c45415a4260beaa09c2ff0279504665b8451281b1b9c1b08b5527525032a07c0a70865503664381cb28170cec9ce528d8dce4a34a03c7b727694a3619d8cb716aa1b9c1b08c8715da072c65993a926e9231628d927e8dcf32ec5aa80c5118a32cc3738c0906e24a3465b93c98f7a4c2a9ddc72d0a0d4c2e0ef93c8a51b114419d851b0c4a1e940e693bb0aad49fe0e68457012e4a74946889f03461f7c06046e78dce27de06289f380ee032a373d27f16aa32ec4628cb30a36073457686e7190e0cec229939c8dcf32dc13b851b0f4a073419d89f713e61ef41a98c790dce4c2aa02c6470d251b9e38b814b06ea146c3d281cd0a7a226444d88370fe2233418f831d02ee05e43a18741253e01f430186a101ae18a4458881501a2229c12f82c30dce197c454527f96aa32ec4628cb30a36073493f845106764e74643540398b24fde05693f580ee4cba9bac457273949fe062937515da01dc93f53758a361e949ba929ca723043c17c48c599762d54062939127ee32dc9fa87bb0676191c916869524c63244329879b18b2029c4628c870f4e072ca028072918b231406253f799761e8c9c88b550676500c643836b0396501c57693bd1096211442088710fea23349b390ed0a2a32b4396816327ee141464883fb272f19649cb5409814a10cc1ef8686a80f072c3d181e5019a028405680af18b2324432d93e3277a187ca02c84b108a210443887f5119a10c49b383fb0845500e06294018f7e079c9e453ff81464ff603993af01814f8e32d93e2a7f7098c91153e3a77a4f669ab8684a72303149f18aed27b232dc3dd93910c8e4fd29fcc44919214f669f193d8a7ef10249f9c1630a094f8e06281e527c632dc3dd93330a4a4fcc9fac37106f6231618888c4a7e74edc32386950d26032c06686630bde02a41da93ed882a10829f1c1e518d54f2618892828fef1fdc4784c6b819a02bc2238c908543054438d831e847b05e49b780c0818b031463587b5047a4f2432182a116aa0d741b293e285430a8465993a9054232cc0e68c6b018a190c9e487b5047a0cec9ce8c8706c20d5c9f1cc0921e2498c34a827d0cc609bc83853c9818a31ac3da82a1274e32ca635d3c9054232cc6358c8703a632ec19d93e2a7930a8465993ed27a2075c9e453f184ea0a529f6cc6b06e20dac1508cb327da4f429f7c1af037a04fa9f6c33b054232cc64381d32756210c94780c50c8e0a5412b826318b24f3c9e9c1dd01994f3e05080af054619846484c6b99764f3c63582a119664f4c1c790eca7a70d5463c835f1812076406287bd047a0a84659833b0a124fb457681d11e7a09ec9e953ed98f230249a380cd18b202a412c826d20e131ae9e78cbb16aa31ac57682a1196632ec9e78b55039a1e9428d8557018a1ef411e93751812226494781e3276e32449a38c59014e1984151827b1e794f5602a8220a7a71c5c3d2852d195a32740a8831f107620dc450884111ce1554276847d0e814f3e1508cb3279e) (ReplayFast.packedGroup 6 0x4b7a40ec1d327551de62959402851b096419e828d103a207c947884905461de40394b07960e2c8c2248d0a960f114c2228b06a8970d94a25548782ae4baaa42c6b10dad520e29a81db25b952060e792a90f624a3c421838ca8cf025c79053a18822058c9d0833699771c6c65d45fb9152519a2fcc5f90aea17eaa3fc415084951ce05281c9089a50d490b80c0a8871ebc0e89442a8d716c436953cf8ce64f3aa34c2b1037a0bf2a2cc61904e5515e38a874290df21bc44f543f86b24b72a18c2f50dda0b52a16c0e3059d50ae08d84c6a817044426353fb8aaa4d7c3a052818f4a4a029fcd323056d4f7e1d683ab0a014f460de9222a79f02e415b4cbb84b24aa465d831ea78b489496d8aec882310440b08504a74f19643ed87e110d2231ca35531b88124c6a9a4c7a30392189404b934890db502c436539d82ba07129b4c7bf0acd4c6e3c2878925ab141482bc1b7101d404e1859283195b1e1c3c48cac8fef1fdc0bc4cbb9072208a65bc265244532ce0db85049923083415982b10f2a3242656c20d056e32460de82fa990f174c03083c898b3053c18e4b5586a650c2576c0b925a903165aa8c8715da03149ef438f8b5a20aa062cb55071e316406289f9088a32ca643c0c5071e2d5462c939d13f3076c63540c5996e27e45768c8719222d540eb8c5920ae32cc2b180c5028e04c40ca4c87888e0e3a62ccb55018a14cc29b8cb3197631646569057196e51c4643834b279d32b65aa853319664f441c74c9d86fa516263cc03f00a600a262ccb550a6632746594c09a6be15525aacb5518b2321c6048cb32636404c0f285670f6e32ec1a687bb196e1e2406290bb071e145465684471922102421f4c09a74e32ec62c8c8726362d541c780c526d20d2419f8c0918f2193c391876f0f6a50b29b4d3a719764c6c5aa8c59190e072c06293ab1096210482b8cb70f6a190c3b7842328561c3c3909368a74f3164643931b16aa0314a34531ba0264c6c9e293a6a7c306dc06753c5a78a32dc62c8c8716aa031464e8349279f515c6044c9d993a142462c8c8709ae4c129e2d31b071e14c49f0531b96aa316464381cb197650e44258841069a1424809838f279e32cc82b8cb7278a02bc98d505788a20e3a809d01320ae2bb406289f9196e1ed4321876f0ee21e4438e868f27cb16b436b53cb8e424f9282bd01320ae2bb29b3c6450d29415e1c785312739404e65d8aed20264fec6598b5518b2321c1a689f9196e1eec2b381af20ae0e3c28a8cad25fe4fe282bc0c52175404e9fd8cb316aa316464381cb28722114466884b0fea21043d3834d26cd3bb677690570456404a62cc0c5287e0e3c9e58c58a85b114465b4c5998b22bb29fdc453071d31661c78c5903ce4e762298cb298b327e465b87bd018a0e624fcc455071d14a60ac8529032527d60e9939c87f302a4066438f818a0fe41c792d913f227d405580a928e6032a1fccc5907f230229f9c5770b0e1b5a9d0c27104da186c9f943f987f22d541c780c5254642dc1a48c8698b34fec1fcccbb07f22d549d08cb30a3643b21fcc3f9036e06ac066838e87f32d5462c8509018a07340e58cb3190e14949568569195a0fe464e4c5996aa3164a1a93a119654f3ea1c87a71096211442087f5119a4d9a9d0cb55018a4e841a6942ca743031485b4c59871e2264452928f109a50e4643934718b20e3c0f180c5019a4a6c85b93cf0f0a0d1c12b93a0a8fb1c7c139547b9116226aa3cc30d255951de039817928c31fd44255237814a03021c7c38f246d510e32c80a5269148de60480c526a50e3e91b8aed071e51e29d0c33718f10e3e643838f196632940ed80c5216e32ec1a08c790a664b721c7c0c5216e321c1c78c5928c231e41a09476871f321c3d98f3d28860314051838f196e51ec3da86450d2a0a5c329879104ae1dbc1518509274151ee79e9443071e32dc06290b71976191c87887370daa43ca961c7bb258551e65aa9237190e031485b834d28ef32ec9fdc0c5289548de57680c527f648dc6049353a16e3fbc1428f3ca46f03140ec9455196e4a949558cb3246e3164a188c7919764d4c94e8899111243b465d8717018a42dc2968cad193a1b540a884ed21e6121c39b90c5083a43c29fdd3fb018a32dca3ac7bd265550f63339424a7f72d540628aed27f6302485b834f2879511e0d78398a87b50cc65d53fb96aa50f462c80c5255632cc06290b70f5e2d5479e8173253a226444f888911864fec6488659288e1a129fdd2250ce602e41fd840927f632b463c871b11b550f606292ab196642dc3d78f3d287a05cc94e547383ae01c4014815302020632a38c7bd253550a60a59428a8df054c0aa8028a8530d1ca14546d80d600a2a35c43307b61a1a951c1e3254551a628d834d217521ae445886aa8cf22f4342533b8bce01a499d52df82ae4b7a400c65b0146226444f928f0fbe230c9548801018151963c3878f0edd518e3ec88b8a8c3098c148545f84b241a2a2ec6eb0f39516e3308430a8b31c9c19a86b58d6a1e72a2bc647053551560ec9450a8a720ac21254518f7a0e62a27c661054551360ec92dc90030a0c34247c78f8e2002a25c64f0535512642588a10ab1511e30f829aa88b00dc04e5443818a073c0e88c87287f4aac65948c98e560cda1c7d237190e1ebc32d838f181250fc34288bd1192)))) (q (q (ReplayFast.packedGroup 6 0x15142a3854b1c7a13946998d05088a38d2064cdef2b9e356cad593130a8a15242a380c91ca6392423c95d4819337cc37e8e3d090603226adcdf31ab64c4c7174d5b87e60f6c6ad95c31c315766ad58de4aaf3113405281d12837506c061400b874655e406e800aabaf13a4273934aabab139468a84d31a21574e02195d18b6620aaae7cd892a2a107aae6c4811ba1572e30886508fa71f4c04c40c989ca070c2a281b30a8e152c6788d152b96153c215844d1c42032458655cb8a8a151c68a85491a2238d42698d18aaf31394abc55c98d62571e07182d4ab8b1a7c9949238801721ec0055309a6121c2a025c04b0f8548be91784048193570c06452f588e64bd400885791055570e2a4854b2b4957062258d16ab7f036407d55bd8b020b4a630cc6110ad56ee2a2854716f2346c2878d20ab73151c2a595b7811e186c20a55b58d620b52ad9c5490a8e152c1e183c50afe005c20a556b807a55aa994d3290d99513e053944eab63190c34852df814e198496f55af8f5e115c94e9381a7021a1a9c9d393109156b6a0f8740ab5715242a395a6ab531abc97a55a781ca11caad2c057078952c63db853529612dce5bc850d16e550863d387152841568e0f9824ca4a314f428b86c524a24c24383525f8f6a497aad0c30f05f5209e06b86a101f6209c162559f8512228aacec57108cd550603f86012a81566e3f487d4ab3303640b784e52a32119c43b87d0ab2f219c42c8809116207fc31482270cee17d2a9ed2552a79565603f809aab2704e409381c4ab230564283558f80fe180420152d18c060a0c968558d85d2088aac5c28911d54af695e924ea9431bcca50548386ba520aac0c0dd058a5604101558989e24be2ac3c80710aa561601e85a90761560e09f82490281560606887feaaff1abc36b5477839651daabcc0dd2af155f62d4803d040555ee2d49535807a54d2abcc6a908cd54d6a9a8202aaef180c316557586822ff2ab9c84d11c120be41787fcaae31eb41c64c1d869a3072630c7ed01f52d1e1be837f06f63184631833f168d55be3e187e4aadb180c314556baa6a07faa8fc37d06fe547aab4c48b01b24af2a16c37d06fe50b2ab3c6ff0d9554d6a9a8806aacb0a240ff556380fe1394202554583fa4b1692d86289b7b36f4aa28dd3258a0f5c6ee556187a2374a40bc317102d4b169628df0aabf0274a3180e0903320643eb9518aabb1abc97352c586fe36f41c0921f048e3534aae8dbd2a8a4b146e6555d9b7a0dfc1c085c9044a00349a2555b837e06c40a255598b5a1d94a96555785360a443088274a58b0f4c6e9481b8c12206c9625555a9c220843524cc586023312a85c5b12a15554e37f80c4aaa3161c36947c78d5e4bb22f5c7c70bd5553e16882cf0b020064112554d80fa026aaa5c61b011e09d2aa4c609080554ce2cc9532aa8f150c05381a8aa671a84a99554586fe0e04aa1c5d300c20892aa0c7ff100e200c42c87d71166100c04d844f0c5154fe03f9530aa7b19f4314553b896654e602b83c8aa6f02143048404aa6b21541d855338dfa125c3655531900e54be3eb809c8d8f201445d86c6aa5b1abc368552b86fa0dfc07786bb05ad54a60219344aa4f07eca92d5170135205e000800304c2205c162552386fa0e044fb482d8d42035c41683052a4303ec99486caa82706fc0d89412aa3f1ac4168551d867e31eaa8dd4630139546603e809caa2f1f4c4015515808622baa89c2492a2306fc0d8813eaa1f1abc9f2550d8ec21b52a85c7610db154265a58b4906822d5aa83c6fd018954163b3836aa9f70364a7d54f9807253e2a81c4b325d9540625994ff8b8e0f22a7ec6a901ba1192a7dc0390b4e53e695e8200a9ef080ca7ac6cb29e722ec40254f18e62059c1b5482d85861fac41654ef808620aaa76c5b5076953ae35086caa9d316bc1da54e78d5e4be2a72c37f0702538e02a821ca9c3196c34254df86ea1c5c45454dd835e06dc0c654db8f624ff60e793fca9b316041e394d4a9af07d40f982b2a9ab11bc26446b58d721ad2a69c7170e8532de0149323196d534601c81faa6671eec99954cf83c204442b28787098d533632d84550d0d532e0f294c98f7618aaa63c1b50a0d516e053945aa98b044409f54c38f0e1e5434854c181121082a5fc1df072552f60b1872d0a054fee3d293faa97702a40558028a97305540a9946d80e251b29c4c7b727114ebe9d7838ca96f052c38b831ca6d3079c9b454b58de20bf2a59c7a50a1a155aa58c1db0ac952be3d994aaa95b0d7c1cc51eb8f1247ac15b523783a2113491b54ab83a2114c2ac54a9846a3fdaa53cebf215e08e47f347f391861fcaa52c5150a263482937cf4505123fda8f1cf3305123f9a8acd26f22b21c048f1526f8dfa1c0c8ae4f1f8d8a49ba623c17102e63c7a59ecb3d188e143c5a24b3d8a1a146c59e54a39fe6440c1448f40a943046c26452818e2a4a028ffcffb23fe4442a4fc1530319527607680e90389526e0c992dd02aa09caa4cc37d02ae071219bc157066d525e0ac840f0a091cae3c287270e56482c2c9549599ee113458954938ce602e4220549184f636929edc15501664f6aa47cfe91e6a09ec834548d867a0a8612c82a0a91717c41285489863e522403953ab84b20cf438d815127560c7ca44c8391089500e3088270a5bf4a44151481f86ba) (ReplayFast.packedGroup 6 0x595e01e8200acab2bac2248c8ea71f07849c742e790620b9ab1bc0eb2c6d55360e5834d11e51b0636088a6aa2f00d4aa6951703fd594e0a687f728ad05f6b1d850482f705ec0cc817caca3127cabd564f878e02d41585615ac7e0184b0a562ba54e58aab26cac11572592e2258abeac930174111562bac560332b23d2af05f959160aa815f06dd590e2958768ac83058c19c563f80c20882176c05d05d958f63c4930a87130e24385d5730e15494637292509deb3c548f98ef4ac6b06dcb1a82b0ac77058c0ac836eac73017c25d83c8ac6f0c8c16a562d8f221e24b165627849217e280bc3110bf10bb617682229d3f3a7c80b8e99079e3a6a80bc3dd07d2405aa0ec13b0246131a811c1d32c4d406e26f940a9d3f3a7c80d83d320452376a0e855890bb1c2c42e88dcac6b0c9c045866cac670c9c139563183a64c22b17c3b9096158b62988768818f06f4063562b815e19d2b14cfcd24ee213ab13c7b32892213ab12c1e32505478637f91e0ac471c6c9aa530989ba4c242ac5621841a5352b0fc6e50e15587602b92e0985b1134616561b815a0ac233fc89f118619fab0cc2ab0ce95846b088b9e801701fc005556faade03f2b0bc057078d0b1606882c4ac2b19cc8c2561397a20d3c59756118bc62e82b07c0fd000e0272b06cba316520d345c9560b811609c2a04c2ab04dd07c622a9408801707c400555458b465512ac0c6a92b014af601a92bc90370e8c40d4cb7a9ae32da395c7910e554e9e22393a6a5330a0c94c42cb8b1a0b2aab3c5992acd0e160e783848aa7142c2a9524d8b464932928c7a124a14a062869280aaab196caaa526fa4de4432a21c44f28854e8639693a0a7c71ec49f14241868a09029ffc1cf27fd49f6269927c9b6f53946db52918b864a42448c1cd112154f6287953c9a9f16746a75565806a5592b04c0390401497e1be925eab3f07acacf5607806e0ec2b02c5a101c1551e1bc9546a94b143ca5251eb816a47aa462c34f11894dc62239370a6eb07449ba538d8a264e3293cc37924f1097e141825eab431ef49414213822e084aa6ac10f2b41533e37594d4a96f137ca675497868e52daa1cc52d292d50d60e594388a53076c29453cb839a50d29b0c52b27954b2e0f09360873f0e7c96548a383d6228a427c7b3109d483e2a3920eac0706ac0db80ccac0307dc0fa83692bff0dc4afec157067154d62d4849b2a6953ce24594f284bf01f4301825eabf719b413655f983160412afbc0df020957d620680b3087950ae379942aabe7170c2e2879ca95b0764a56525189b24942172c6e505c946e60ac8502a35746e48da84e5235557c60ed856296032c0422984491a052c0658d8445160157be3ca87910d7a4c3aaf6c5830af617c2af5c5e90bc6260aa54c725295157a602f83c4abcf579c1f283d92311579e77f83cd1de953660da81ad031d52a60ac846b0a5a140a590c019022a5362582cb051642112422a8d0896432c1458184471641184e3098414a523182c2d58592960b114c2288445160946fe2968476a30b172c1e34f0f8f361e542a48119098e3c0e02d81c48427084c17d4efb847652a277bc44919ad3bc68758ecd017e3d021c2c38525221a92055c1d701560712777ceef1de23c3c1ef8f029de33bbc77d8ef107ae3bda777ceef1e1e46147814eef9df63bba8c2cf0f07e24612781cf03232d3c3e1f28f0ea36346c41e883cd239d46c68df83e32365463606b92269e1f0fac1e991b09e070fc41ec918c9df73c0c78783d11df53c0e1f183cd1e0557966de822b1a99578e35a82d4abc3152c05781c49123143c2aa4879912221e2a04c659014a212c42487e110e2230ca0480c2abbf0d8495155dd8cd6164aaedc5250812576698d8567035606bc2828791101d5756052844f0cb210ca0f3c1e70f7e15929cec7890f221da28f2c1dd23ca51b42a3939cab9f02bcae2c1e3019956ce0ec8396ab3b1964ad7553d829a54f22a9c4cd11f651ec2a9553d839a05e2a7ec8a5109a49d2a79c0392b894bd635082c2a4b31d8c1b844a9895253f2919c6b10da5489e01c923304013626a778d8896e72dcc5ba4b1199ea34742268b109c5f1394ace95629c53035c35092272a6537e624884851c7937561ae876c9b93038c0824dc3801a20aa6d0c2031ad7201c95d80f69ab7122c3654d4f84720802622d4f3040130fe67885171a0d2e1e6e48b86819303246d344618a363452064c0c91be6353c2308da12b6638a41ef83db1ad604c472844619b12370c06495b91a9e356c6f987990f161a4414a95d903d6167423095b31ba9118630185b91bc20e942a485470cfa54f461f84611889372669c850f1a79370e0648dc1ab7237026cbc56b24b6493a6adc28904f6370a6a7cdf31ab6032420c8dd0819303246c48da724b200d46f9859d1bb237e41448d4f0c0201fc7174d4faaca365c11b8dc91a9d496620e8dd11ab637ca6e4c12f1b9138be2a28547100e200c3eb88b3013a18b470cc1670e6214e26cbc59d24b1364630882729ab70fac1e883e31c36570c6ae4d498d62542a68cc1d30f660e3493b8fcc819303246a44b7796ee34626a4cd491be52dde68f850f16ed35266cb83d71b22570c1f88d488a9f15242a392f48193573c6f78d5b01924c4cad585471c32153c27284791a31153e2a28e49091e347c2a78e329c33)) (q (ReplayFast.packedGroup 6 0x127c244914c9d1744bc24591289cff3bcc73f8e87090e3a2a779cef3093e12247894ef39df2122c7795751a20a127c7ca574fa1a2432424b8f8eae934d6476897491d214d66ba793591fa95d3e11c822b20915d3676882371d215d2e983848b093e431aba4c239045a3a9aba3c69f0d995cb6b9690c52e8e3b0ab96d72d2e8e0f34762572dae5a3b22ba3c3d907ca430aaf3d7432bcd5d16766904504563fcaba1c3e907de0f8476143e99d920fa48625735ae6a43aaba0c27d20e15cfe2e1934eae7b41e485e82791fed4f869f0973b9d9243bc1f590c4a7c34f841f183f11d854f8676883e52199033e06393e1019e5784b64573989c22f9608884c897c72f9426a84dd17c55cdeb9b8eeb1dc20f8c7725737ae6e0fc41f59160ae6f458c1f29170ae6b3b341f290c8ae6748440a251bb83ee46eab98c28927cd5bce35d96f2a9f7122ca7d552780fa09eca93572f8b460802b96c3d321a95cae7f782891e794ef69de972b21b60f3c866572b87b60f9c86153bda1ae43241e89100a0f741ec9de51f39dea47ccb94ced107d24332b93d7271fed47ce1f991f31d855c9e83c827d22195c96835827d1fd541b613e906cae335c94b8c90cd079a436ab92d0c521aa0f44877507ba3ce41ec13c8ff8a77b41a485f827d1fd14e4e3d8939327795a8e0e58388aae75a8c09e4c1b8f5a55cc1c64b5da93a11ca5a0cc1b16820cf45ae5723a346178c9c057218bc61a1ab8fc7b107195c767a286ff1e915c6e3d88684a5c74b8c7c9571987ae0f8c8615717a89249d2b8ad0ab22021bfc88253038f5e4c0ab89c1d30f66156493b881c82eb1fd40ba5711881210f2340c7b10d025c3e9ab93b898370d2419f8c1aaa2f09eca8b56ada62a5ab4975570d84c60d6c149570b8e2a053428a84ecae13137c315570780ea09527b0c3d31ec15c160da81bd01224842b81c79b0f32185413a88dd010e07129fdc6c509b2145c9fd5701888a2b82ab9d5730e115bfe32396d0adfb07d4148404f809e082ab7dc64705295b7e3d696deadf3137c0a056f783a61562325c64b0b2546ee8dd8028adeb0954126806f04495bce0778476ade3149c3b456efa80e1b52b76c30318a52b7656f80c506062b72b18c6e52c615baeb6484c887131b941818388adcf0744b7356318f5a58c2b74c1d10dca5b9e3d5845326115b96577834d15455b3e34596ceadc711145844ef78c02494a57ccef715f15a163c887952d095b860e58388adbf1e84673565d858e0daa8e4c0ef2941302628d8c08a3771e6c3cc80e72cb9237604596dc87ef23741fb51af8b0a162c33a4f158dae1da2785c0af0879338e3d587ad19c50e263d683889dff3c2c78a83f107ae3bfa78acf1507b246ea785cf0b235e0f7c8e456dd8c2a09d2af3d5e71e1646541e991aeadb7079431556d98b5a5a5ab6bc5af2d2d5b562e583c2ad8b15d4b62470da0261c32063c1ad018d5b4e14a829b06b209d2b68c1f505295b3e2d59696ad8b15dc33a56bd8f361e443cc87892d89598e3cd879905560ab4b3152478f361e64b5e9689248d5b3655f844515715b2e0758323059d5b2602d83c6834b1b8c1dc81a509612f965f484d117c95076b0b941cad8f022c0e2560bac161b9ab62d2f304495b0e16a82fca7c306ac9f056c1836e0ce2b55c1f503ee28ecb208a148a6b14d4999562d835a5aaab11c6432c59224629e96231121334e38a8cd2ad7f0eb4a5e8a8aa4a3074492856bd8c2a09bab5dc017016a19b2a34c1f503e607dca34486f888a0ee42ac886f281d5ae62298acca363006c1e35199a3624662b51d6a302855ade23586bcad6b0744226855891e7072c1a688f32ae61c1ab59c5810b0e19d2b58d18509915abe29b864327390bde59c833f17f5045e17c82f7022e0882b56c15f04e15aae0de80ccad431e443ca82c92d420bf2b54d66915ad5a9e0d58398ad4b190c3b456a382221382b50c1b506715a7e3058650ad3b07cc0fb82f6ad37239c3a048ad8a824e3438a888b11595a662e185f2ad2f170c2f855dd8cde5772383c7a10d8a1c1a436c44910d95a5680d9617259558be084962ead27083c0314119898a130408c83c6a0270eb41d484c0936b07dc1d686bb0b250c2e185901311a7083446949b3936626d42c949ad935626b42c956918e3605442764c41ad22312c2688c40ad23137426a8c3c986730cc26a84cf187130ce61984db18815a3e22480a510d95a362f185e9173d1dde0fa81f32c351c3690a84c68e131c343bb870899bb136c66e568b82b2063a566c4451599599e263966709815a260438270ad0f47248ca83d1235d5a1628381b509915a0e053886d821221b2b40c6c51761302660494d290db0ee4374886cacff0d3459f51b1a36246a41eb918ea67b4f5499e567d8a5e4ec2b3dc32104dd59e63d58558acef18fc3495675803e006405d567382360bf2b38c109095d3dc622b844b15993db67b686ff1ee159be02b843c8cff114433f566d8a4a1582436c86d086559ae0f0862aacd3146c1a69628accf045423b5199a3624662b32c50509fe057497353998f664e6442751a38f5e156233fc5e30cfd06960d284329deb468c77a50199d3a40641f59028acc758d40e2467f89ba19fab30c03d0761597e3cd87990f2a0bf419681c48cff1ebc33f8558acbb03ac0e2565b82360beab2cc45115a1) (q (ReplayFast.packedGroup 6 0x40c1c08545293207140aa817f2f260a6c327974f09be069410bcc87056e19ccb6a41a584ce076c06286d50a8a5d3c090856503ea508cbc393c127525e2c26f84cb29265a4c0318ae10bf25e3410b81a5221e1b1464a53a987525e5265bc1f5036e47d40589323074e23049ef947e8acb076c1338103020214cca118cb7026615943c494d724464c8c1d49790996f5e1c29981db196e15940a2878927a132debc392cb03b64ea45768267020604041c094230a8a0484148829502fe19340e2882b016a0f14a5880b5264632dc0f9948b2d325d244b6578b820604041c09323038a05549bc53a984ce4ea426f810302025e1ca11978b2f2d5e664158eeeaf2f535c91182b32646321cbcac3a7296357b477753a984ce040c08085332846076c2b294b10f122304a6b93a884cf099cbc5c78925dd099e0ed8533031e5e1c96484df02aa055c0db8195056e488c64394932f165e4c1af836504cd5e4e96d82730aee1844a29578b8a6653640ed9787027a063c0ab8155036e0adc911800d2f164b2426f8c872926065478a8266af171efca56930b061a09cc2bf82229e2b14cc3db836504e615dc2c386370e3e3c52133c1db0a66063c0db922302b205540ab819506d20a3c133978aaf1b03142f4978caf0f076c29997870262158abc8d5ed074e4ef2bc7d4d700524c8c02a82b6af0f5e1c977578d8bc62ee2bc3c1db0a66063c0db815502b2055c0ca8789056e488cbc38562a8ff0a3ca3f57878f12137cbc38c87051e099c220978b882a108abc4c1f305715e1e96d82730c2215dc1da8424acab004c00d807895c3595422a844715c15e160e78cbead2701bcb4957838aea20aaa3fc26728fd5e0602d83c4aeff0c3c8fc4ca7839e01ca649c5e3299906966498ca7034a32e20f8c1cf0f6207c403957218f525c82460c3ab074e16242bd86510849069632c87a90bc61a1c46088c7110a06927e4c10f02793ed67da8fc8aefb00e46b582009837073c60d548b83e616142be948aaef743b47c8848521d15de62c086d6aeef16b42f8858127c9069643881a4aeeb16c4aa88650aee74314876849b1f215dc635593e4aedf092cbb6c5c90be15dae2c085f0aed35cb42e385f0aea3115464d574f8a6657c2797cf2f2ea25d3a8d8c58523615d9e2c096c8ae835d04865910b093e3e5abb2c49b218d5a3e2ba857f0ca155d603c805100ae1102830d0af20c23f9a64acc8b18ca325464d8ae30cb25a3aab0c3c900b6203a63bcbfb2aea302a639c05700f131c65ef85e317b91c2e6e695611be10e36385838c91af432c87b84891f2d19ee36a8c6d18e231cc6378c7718f60dcc2a086e30bc61c5436285110e0a473446a88d71152233433d873caec70d943278770aec307241a780972ca55d7e3068650ae470d84a1956478f521144b915489823650ac91a96152c8d47b68f690b6a8931eb40e9927509ba5122151c7910f0a1a520cec10f05f9066619e82590f62196c0cc82a3033a068ca44419990464a3c41c8843063e06649dc575da89e516c4388824aeb717b42f79286a5bf4b7c40e53d98f624f641c340ff8b52122406c94f881f303fc00180f8ab33171c2fa53a582de05cc7c64fbfa74a3d127dacfb507a23efa815d0f31e7a3e4487690e921be41c4019869f2b312f461d4902a978b2cbc5e88347178933ae3d787a519d55d666988d3d0a2a2e02b9fc5e70d055b7e7a2907984f641e28a1d12707ce450aa79c5a729e54eae0e993aaa4fb142c93e55498c2a5522b3ec7ab2dbd338e3d48ce2a81f1984a0754098c2a5022590c6eb1641353e0188d4eaacb168cab2565b8e4259f2b1fc6f32cb558562e9963ea99f0454a6754398e5250e2a43c35d290d565e2d19596abaf14fcaeb47eb81b21faa99dc4552675480e85790a107a2428a900d04904523fda8a7c5cd2c2941468a79003045a41428f3c68b2e7d4186116903a9fb3418411b82311fb14186817822920c140ae2e585929fbf5c543808703221d3dbe9009035240609ec7a34cc7a25e331c7b7827b20553cbeba78493092a3e7253dca7b150e11745354f25a3ce3f7c792827d1e5d3f7e1448fdeaeaf015c8c2575582460712ba5c5c30ce942168088f5d04f64212983cff3220208b48225167879a0f8c8b3508380aa3c4a27dc08d09f6059204cc27b2105001e0b780fd000e0262971d74b25c64c1aba9cf45045a3caa81ed03d21795d06ba08f9d09323e3aba0c49d09364342847cfef21de08b4820503d9fd208b481e4cc7a25e423a5e0c30317812f2e5e58301060e331ab8dc5cd043d4e0e3d793830d0958665b7833f199d55262e69618a0ff1804301907ea25f5d0479482831fc5414e5c98ba106062e3a81ad20104fa480a7efc28305163f7a7d6c0d7257932fe7d693b8979733941828cbe97872f2c5e1830317d13f6e0e981cd165d3f5e85790a107d63afa691c5e90bce348a7d6d3572e3502160429548984b2d046124c1998422cec19f8c189cb709e472d4e8f84fe3a3a76fc1f505253aae2d290349d533e7c7d684871f453a56183830518193a3611a8ea6930f169c888497992f2261c7518e8d04623a524c3c987046e08a475549879d523b7a4bcc979047608bc11a8fda92f325e47eb8233200d25e611c822b20a525ce4c38973060625e2789c5cd04413aa61168ea89de712fc2834e8b9d16) (ReplayFast.packedGroup 6 0x54e471f8e031c765bcc6ff4d519abe5bcc6a84d9d8786585c6b084b31abd365e6ba8e2305121cd46cb445988b235846dd8d5e88b319f402b95391c7e380c6be8e3b051200d497c84591b3a22ec9154e038e6a19f42598d79051200d42b588b91012228c7138d990266380a71fce3f0966392a6dac67d07e20f5c2be857b0b2a15d429f85410d3e0ecc28f84171b0236d46b28e23051200d402b961708b2103443d802901a611a2930c5b31bed4866acf9218a43b00d4acf92611b3e062c7035219a432367a713c23704013806143921c9b17120c24e8e0d2a06362a428c8511bf936ee259847090eb150c29f88749b0b127c07c42c18d420b0243ecd85026236c243cc53f0a7a5ed2231c53f0a821a7c23148518aea214443c83e507c60f841e68d671c9a3894a9c84b31c82150434f853f090e118c43e87ed0262367c01d95be90f321442ba8e1507ae0fc41f68e091aa63844a9c84b31c1a14f4098813b09be362c700848b0dfe347a28fc53f0a821a7c241851f10f2118a28fc53f0a7a1cd4241851e90a3373c2be857b0af2165429d83e507c20f346dd8e271ac2387c6a18db12c3a015c01e95891c7621441d8923f0932367497c8e4b007e039427a8029016604a2428c0570afa15ec428885710b22024bd78e2d2f6e367401f80e5081a00a2bdbd59f1af9389e2bc85751c4e352c6aa803d2b12357c25983c92f63006497355898a7e1504bd84e278a7e15047138da9007a562470e97b1890e1a7cbd888e8ab1300f42bc85951aea0a24abe957b2a82126424f8e171c4656246c757b58e6a147a713c5752a7212cc7138dad2f6a127cbd957b5807a15d4a9c84b311d2215c4048d792b3e5ece0988d989c4f165429f8541090e1a7c231887b10a60ec491f803d026236126ddc5ab0b2a15d429f85411c4e36ec6b48e4f2a7200f42598e43090e1a7c1d897b1a6da118abd7c5430a7e18041ff57ad846e582243ac07f080111662a1853d100a21d40ff8459044e02f403c57ab81ca00a2bd4c7bb0ac1020e40a808304c2053c3e142c38d520b0abb1c5372ec55e9e3dc8394af4b1204abd57a380d64b92bd0c7af0aad4e660e99398af3f552c407579b80c25e6abcec1e10ac547a68f48224abe31ef433495f10d2d5e6e2e983c6af331bbc263545986525162b94c66924525ca415957978afe15dc2fb57958d6a0b42a7bc5a729ed57c63de930b2be15e4e4fe979113c157c695593690cd21ef434a876724160e6c2a2837b2be217dca1186472be60ca41b757918d8a0312bc3c6b70d661e72bbdc6eb0f3a1adc2645729816209cab8bd2e10b8e5b240309228ad27172411155f1a95a0aca36dc7a10e2e50a436d8740a9631ab4355879ca95b0914988548b83920d3c04b8178a9071c8c19c547f8e2a144439e5453839e0d2c039537b814e4deaa1fc661040e1a929efc5ab0be1192e3d881d308a25c5a31cc6390c954f4632c844f0d094bbe0e792eea75f07943df9282a75306f4220485fab2a217cac752efa75e030a959c66724f71eec34b45598f5e15628fbc5e50f52028c93d882124f115660e884570ab13c568fb8ecd22020fac86441a59e2a0692900d1052216123486851f7ae520fcc1f38ec2a0c34184815d201046e08c47ea4ca582764ef20edc60f082906960ed9389034932562e7879c84cf57cc2f841a584ce076c2998545034a32942b14529aede17e21e0c5c90495069664a81a50782076c29983690a52064c0ca8155020632dc20a85770c1e20ac2134ca582ae5264090818e992b14cc9b4479f8f7e52b20d2c5332be214cc0ed82670a8a06940c78121038a1e3497741a583b60694299943f02aa555c0bf815302b211cc36a82770782099c9e094230f3e0a5431d841515c25dec81548c1817e3d223cfd54b051e108a33dc57708291596964818e8783099c9e081a503b614cca1185452bb64da42b38ca50ac61e7c3c48441101e321c206840b0aca043402b83c1293209d433d8295083219342f893e08cf7132c1b481950266092c2fc897917722ef45d28ab3018a19ec5c6845504811596133853303b6159c3c4880f081a47dc22083c90b0a4de40c781530052102c0d2815704ea065419d8ca50aea1604368879f26d24f04a118369052a106402280652e8231fc5718ca718ae212c3f09751111d099e0ed8533284606dc8fa818f020632542b292b3016602dc6528563196e099c0988133075610dc9bc81f31182580278ac4df2e9d159629981b703b6063c0818565011232de21195d1083d15960ed8533036e063c65b81a50176016c2b24cb78a66076c2b181310195159629981db0ac601640db80510a66076c0c7856504ce040ca11813311830a54326882b1181159629981db036e063c2b28c9583ce04cc1cd45658a6615940ed91f527120da2460c24b0bf23bba3e3d20f0e421f1c3b4456584ce076c29981b7031e47d4a11835906aa520c4608565192a1054a5e872d2c020ce49bc847500b652da64ac53303b606dc0c78103192a20ac2d98422992b14cc20f4565820604040e081b703b615142bf85770b1631e49bc805b0be25e62133c1db0a6606dc0c7810323ea069413383592d12500c2bb861b28a5099e13682752a960a3c2bb9452834b14cca1182670202040c2b281a523ea02c405c8cb729063c520d2c2672e9e04840ed85330aca))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc29e856f018e32a20a3c43b087a1e540de84c8819f06dc28340c7962e15bc06380030a8214f443e8147075a21e40678d2f152a224a067cb17018e033c2958cb2819f031c58b856f10fa051c43c86670cde1e6c2a0853d096654ec69684551632077406748798a8214f4407843b036e12cc9b08d2e828f21f458b856f018e000c29e8d2710f20ea40a3880f10f606dc54a87210a0d051e06387910a0e2c5c2b7887d1a4e21e421c879b0976341429e8d3b08aa14ac5928a95028d34ee0638b170cce15bc43e8d050a7a14ac69e4d279a0a150429e852b1a5d21f62b785410a7a32840638d27000615bc58b853d10f20ea443e89eb10f521f62b7887d162e37f436280c71a4e21e43c88d3b0a0e10e43cd84bb0a7a11546a089eb028f06ac1d491e5028d34ee333853d1a75350629e8b229a4f000c063856f162e14f41d68d27096611ac21d8f0b0cce577449784551519349e2a0853d1941341e21d8f0b0cce2c6422a8d2c996710ec21e87911965341627f85010f22415a67dd541249d33460b193ba962f15bc29e8543191921f62b785430a7a33cc2b785410a7a344c58b887d0ade031c001853d14ca299c690887b0e4257742358b758a5613fa58bc56f0a7e14f468a487d8ade14fc29e8d150ade150c29e8cf30006031c2b7887d0a7a2c5c21d83a914ca21ea58bc6670f221e5400180c70ade21f43bf877b0a7a29945338d1d2bba11542358b0f09fe564428386bd0a122dd40d5816305763344a4b8347106e051c47383b50e8622d630f8420912711acaee487d8ade150429e8d1290eb576c680456f89be37f42b785250a7e150469485311a221b14695456f89be15bc06395d909be00140018dfd0a86150467785430a8233fc29d87c50d8a21d468043bb8a8614fc1dd487b8876203c25983bd036e1c942834879ad0a10ea392c7250e52164a431c667101d031e0638005000637f42a1854110c6102443c887b0f8a33ba43dc5430a8221e44318409018e33fc29e8cfd000637f429d88751a021b14677487990c614f42a1840909be323243ad3890f6e1c840d896a504cd218e2b7885389be1fea428ce25079a38523fdc53d0a7e32a23e6c0af08811f1672a8499093a18b670a94ef1b3d15be2a0853f1bfa34a4688853f0a7a150469286c5280e34aa063c5430a7e150429e80c7083615bc67d8d250ab618b4693845527862c5a316c53f0a82150c9168cfa8adf150c2a0853d0a4a102467e446390125592063c0c7082e373a22cc0af27a5031e26f856f08b218b4063808d082a0eac6fe853f0a7a34541f2849f090e118c25987c488c70f941e681b71c3a03b422086670a7e14f46988a81000a000c1e684628c5b15bc6fe853f0a7a157431683e51a2a127c24387c5af66357a316c003000a15bc2a1853f0a7a157468181af096611043338a8107565774a678d312bea0f341f2846388aa38946aa8b1b00da5a62063c56f0a8614fc29e80c709be340a063c0c70966118c0e0879b0881118e2b780c7096e12cc1d58dfd0a7e14ec29e81c50112137c5408d15093e14ec1e683e51b1e35540728c78818f118c2b78459075600140018dfd0a8614fc29d853d0c5a121c7208d411af2137c5408d030a3e10343e284c9242a00fc0638d5f017e2c6a3e2c4bb086e0712316c53f0a7a137c68a44639bfa1694316848708c621ec429923f076200dc6b6462d883637f46cc8d791c8648fc42b88092b3e36b2313c3e51acd15be2a1853d0a4a1024646451f8b8a1bac2c94459881e1162234c7b50d2911666fe85430a7e14f42058d030a6233c41ddcd050d8a341a002c00508d1002606994f8800b00140048dfd0b32000c1da882b082e00ac02183bb07e235646a38d4b05125504acf43bb87e23512002c459000a000c1da83ba800b0fc40018dfd0a3e12741da80048a3f37f42cc80090cfa1cd443c8893112a22d446786270ae21b3222cc62d08b237f400483e30cfa1664709851f0e6a38346d48e0b07e2354ca9d85811b1615ba316c3e300060f5c1f88e090bbb0ed46aa400987c600246e7456f8a7e150425995a508123442234c3e31b9d11661f68de8801337dc20e8419000600241da8dfd077612741f8800487770fc46b24009800635c41da800910ea0fc46ac4009876a218c44983f11aca0ed429f853d0a4205bc002d4ef1a8d000e6fe885124c216cc2d785750a7e14f40018db9000a39341f783d51ace389402096170012105c2048e550e6a123c68d8d1501371edc2b040058b5e000c6dc85b30af216542a185410766002420b8d831caa0a2401a851f0e6a390492787ff100e200c3e287d7112a22cc43c862d0ad612742b784551b3e026ca81800507763892004ce310c025ebc433886310b2202443d88b11c02381c0048e410846360c90e9218801314fc2a0869f0a3e118c2348e550916034cafc8d9e800716541eb83f107da11646a880031ab236ac7168d772b1604c46c940038d3e0e9429f85410c025ebc43388630f9a202443d846308d2122c00480030ff61774b97887d1a9535462ba8d511b2e36d4bd78859116249346ba8d452a7635f26dacd591c5a54ec70b4da98c025ebc43286269b2f38acbd78859116249346bc445987da0fc41eb8db50aea35442bc85950766105c22c4d519a9636a46d8953b1b59116633e8d971b3a102422c86a11aa2) (ReplayFast.packedGroup 6 0x189ca1c85930dde23cc36c87550c9e1e7496993a08333150429e8543000a33f452880030a7e340c313802b14a650e42c986ef0c3e05643bf853b11e6064c0d881d919ae1cfc68687550e42190c327879d1a1230ac969819918b91cfe00186bf0efe067c3bd83410d5a1cfa479c6272571224e0ea818e8fef1fdc3a0402b800616b42da8575000a00acb0b856090f32e0422a8aaa818f1ed43684005818e0014001931b10eb1d5c36a47fbac7e091c2fc40c7800a031c3fd485383c60e4a428c5ad0be1031e3db80c68f8b1ed436a46ada83e01ca2afc43b0abe203a002c0052766031c29880048cd70c0c479462d8bc61c12313c6ad0d5e46e2002c0030daa14fc29e8541000a3494001852b0a7e14f42a08d250e421024b3286af1a0917762e39538800b14fc29e85dd000a02bc3138b1b0006115469886670c5a16c42d6868e8c5b070429d80030a7e14f40578b1b08aa34c433394b127461b42313c005035e5c222b0c5610c4e38522eec005036e4d84063c6d5000500160639207000a031cb8884b3000610d4682856f8a561b522b0c3e307e2354a1ddc57d0b1e1b42063c853000900ae42883e307ae3822002c003000a00ac3ca80c703cb1abc96640c78f2a404c33580032cce031c2da882b00262f42063c0030776031caee402b800a000c29d880f088200ac1de81e50776031c1d5862c877714fc29e966b150107961d585b51056004c3164005800a481a015d4b10d5e1aac0df84c4800b0794001802b0d5e1e54809866b0cde00142c941e5800616d4063c5ad00db01b470883ed1c2901b61f183e11c9900ae3ca87c5077500163c88005036a1024779843c800b004c333879b0f2a14f426384c5086a20acaed8a8d08aa24bc00295e109ea107a002c58f000606ac9b086d88007031c036802b2cda01b401585250006031c036802b10f21eec3c28dfd0a86158c0d581e50a0a15bc67a845515fd000e063806d005615843c38879000620ac292800d0ac606b42638005078d1586015806d0a8615042b095db19fd1586015806d018e37f42a185410bba224c36288750ac218ac29381af240e340243acdfd11261b14015806d0a8615043db88749127150c2a08cef10f300acaed806c8bbb00ac03680c70f1259b20aec15d005115be2b78493091e11f470984f11c1915be7088487093238ec2788e4a8057031c001802b07fe0ed42b783d507de35522b7ce1f07b2358221fc46b087d00ae002802a887f1bac08c4005818e001400185c71c9a10fc1f78892805714f42a1802b018e000c6fe83c7001a15bc685853d0a8633cc41584db1c76121c708456f878e0034b0b80c70006116c41588791b3a0f94708402b8ade01b42ee846b075a031c001802b07fe20ac20480132bba10ea1ffc3ff1c220f3470f43ff87aa0f84704402b80da10242ee83bd0ade01b423583ad018e001400185430a7e2c641da882b002600acaee87250b26203c2fe81b70a0a107458e83ef1c9a38b46be8db107fe393a58ec5430a7e35646b38d451a9635a41ffc3ff0512565a58ccb1907c2373a58cc0c71bd12c5e33396968bbb01b40638409162e177421f85c72a7221f22eec06d08122c5c06380050006177472685c716312c5e2a0853d1a0d177600183d507de17740028003162e2c666e183c8962f171c449c3b51acd21f643c8e1107ca358243cc3ef07c2354a2b7c5410a7a328403680c7077615bc3ca87c58f2210d4a6384c48adf01b42b781bd240d15be06383bb00da13143c792070abf06dc21b85068777130c26081bd0f2a1102036c7fb0a7e15040368d290a8214fc3e2806d1a5637f43628d1080db1f1403680c7000a000c6fe88790abe0eec1de856f0be221ee0f094c890f321e4063806d098a06b431587bb0f12158c0de84c10f8a000c6fe887b077a203c2f88417087d21e606385430a7e1e1c3ca862b035e21e44078cf090f3031c03687870c5606b426183a90dde1bac3e280031bfa14fc43d8a610c591f1606387b70a6215822afc1e10c561e1c3c487b7098e4ea443d443f818e00143e2406d80da224c0638005000637f429d855f2db6532ca0b81e50f121e342b1949d10f611dc21f8581082e17c43e2ce4d07c238522afc06d018e37f429f855f0ac21eec3db887c8abf01b4063966b00da14c444980c7000a000c6fe853f0a761e243c6855f0f7621ec43c949d0882203c22a8473077a345c2f887c49127031c6fe853f035e18ac3dd87b710f602bc43ec87908aa345c69b86c51a7121ee2a1853f077633c243ccb0d163a1b1458f406d875a031c0018dfd0a8614fc2a0853d1a4a340c5408879077a21ec03681af015e10dc58d84551a62224c43e85930c66108243ec53f0a7a21f2449c82b0a7e14f42a08d2500860104a62406d8a8614fc29e8d0310f6203c2a08d2510f20ef454083ad018e00140018dfd081610342c9846f1a2a1f14036887d9a6614fc29e8d150a761b1426d8d351a861ed4bc3406d8a7a14fc69885f508aa01b458d47c58f8a393420b84931c2901b629e853f150201b4065487b8a7e14f42a18d03018e001400186671a2a5a5c29f853d1c9a136c69948798a7a14fc2a18d030a8234941d680c710f211043ca940a90f314f429f8a810a86340c2a08d25018e000c0de9799098e1e54375843b0c5b102c2c9456f9c82121c245862c818f)) (q (ReplayFast.packedGroup 6 0x4a7447f899d1352265c4b48899014a1964ace814d0e360dd445493830bc2176c4358d710d463bda11ec1c90b1a15ec2c48583135a294c5148a8f012e0294227814b0479236e3dc934c819f008c2c480cf2b420e540d7835704e64dfa067c7b90b1a009c0118589019e0c2c16988db04e648749bf8767288d033e3dc80230b120eac1d6920707320d5c3a9827323ee033c9bf52078cd20e040d781b3240e48a43ce82ef0b214a36b9189daa4c3283ca508a76922f245ca508928a49b1eac26e855095370ffc90297289527493454987af153549363d487ab151d48ae0ec836325d1487699882452e514866226845714ad255e4a294a112ad396e7318e5b1cb1481e01185890f221c8c1399222a3ef009c00e80230b12160cb94827302ca088c9bf81af038606f494182ef055d41968328f3104f63f9246dc7b906ae5a9c975429784c60a5a435d38710d6236a8f0c111098547760348e5ca3a31374b2351bd868e534a5bac3ab075a1c845ba51b58ce60ea41d580b9088546268e891a1090e476a8b1c6670875451e3c79738a1231eec9d95089a46e5044a27477381721dca29dc5a50a75415e1d383ab083d40c650394a114bd407e38a938d0f421b14444969aa02748249e74fbd83aa52627ddc34d2a113e96a8e95089f0b077c3de8f63861a4a0a779c1d52d153aae7558be909b62f6a755c4dd09ae2f7a754c34127f5339626e84d719bd337666e8ce489f31e7427c8e4e9d1b1d6c3a7879c9d17149423b4e5589ba3262727d78708ed0caeb1d832b25613936aa584249c971a5434b8e438b8e4c62720c359265938fe17d8e3b8b9e1bcca9c4e3182764c1a716c30d26190b9e37282e69c57137c2b44e258682534a1fbc4dd0bd20fda711c32b0e5d387e04684149c3b11146584e178cce5d5a70ac60b0c1a1e72550d669154136e66dc83989c2714e40ed4e118f0e4a0a706c4f10a7130b65698c2d1891382e5eb844d17cd38266c78e0781de48d2701c765084d380635784769bff0d7c96b4dfda05e1bfc8184df7a3c247726f4c1d52f1605026e7c789275936ee7de848f1f7536c63088db09b7306bc15b4ab5956e0c0c55a4db58f0e1e5434b47eb88fe1faa6d8cd9104de021c15b4dada55e490a6d5d0eb21de1bf48794da9815a0ada6cfc6430d2936760e6850f0aad36661828c629b2f0744b3c4d93821e592247ac8f51ff20a147a34d8f8de659ca40cc81925a1362e27b81649b0716042bc85f09b0316d436c4d7d89e211da6bcc311297d35de0a5834702f135d628a9652877f199c1df84409ae3073428797a128f613b26b6c5772aa135a60c59504968f0b6c5a34c61807631826b3c58708ed35960ef93c69ac3212c438844f0cb202949c2884911864f4430f84229abf1524a2e4d598b0215e42fb4d55815a4b626a9c7bb0c8e1a526a8c0ad27810ffe0ec83fe9a971a7c06c95209a8f037c0828121267135168339091062e427a6a1c03f2f5521fe248848f1f3912962aa84a510fe226a6a0c7a7029a1454a3b44ef8aae51ec27743958f7a0e5269dc44d279534e6b47934e9a0f1ef4b12426d84da09bc00f8d069a6f15d499b4d3384da021cb634d2d88ae47da695c22904563afa694ce8d2075349e32d87af0ab2115c9c04d258f5e156422b88009a2b072494644f389e611c2667c5a3199d34467458ea89a1333fc8b391709a0f15fc2c382d5022d3416b408bbc85875bcca5040dd81ba0b0a680c79521060bea67fd16322c20f5c8af41db883e076c2134cfd8b0a15f42f84cfb83160a6a67ac59b1d55335e895914709123e92667c035051233ea0d3c1a7231117ce2c1857b0be533062c2857d0be531762bf85770be131160fa9788963b50acb0a963e96330e043dd86690f3923eea37818c91e75c94844901f04f63d8a46ac5a3258a5592449c28f2a45222e01f95f7030204a2441c6612d050b9e26e87ab0bd20c14103961f261223540cd82e690fb0c04103903a90634a0c3de85f88f1b4e9478d81711e691e060e185450366152c0668b048eff518ca8c477b83de01f43e145618a92152c036453b890e581c7c2974685cb169c6229746834f46f424391b4833f0364245869f08cd0666b0a80b92f3505762ac92772e3d031e28888fa800b222c4414003800a5bbc001406d8b8e0f0a015c16102b900163bf85410a7a150c0028cfd10fa01b425c84cb2f3606645b7802b0a7e340c00186bf0f02067c0d3877b19e6031c2eb85c71a1617dc2f8870529aa4f2446a8cc119ae20c4181838905ca19ac19d9619057634340b192ea818f150429e8543000a33f43bf887d00da12ec259802b14a6294429f8d0300061584b0b85810a761e340638b050da2479429593ea8a7700143bf887d0a7a150c2b096170b025d5c2a08cfd00da12e4259802b0a7e340c001853b0da21c84295879d037218ba43ec02b076a032c002877f005620ac00683c70b024b848c280030a8614f4679819916de2c0c58280c70d1e107432186471a1a30ac28e80971b011dfe002802b00061b5c29e85430a8233f435786ab17c90ffe1af945080db001443e806d2c3a0ffa0ccc0050a8614fc29e8d030a5a066239fc1110c4f075409f4199800a150c29f853d1a0600ac0cc81591056010c4494199800600142a1853f0a7a340c0158a5314a2150467e853b084e0664667872d06fa) (q (ReplayFast.packedGroup 6 0x1b94448830b129d117e38d853f06ea03141d483ab075a249493e850b1252245c372845f11522264926844b028e248222fc6590cb624848da890e82bb054438d853f06ea03144ce81d108ae156444c815d0dc6154c22f415d933a156444c853f018a0ea41d6815d14be528450386e508bf22a432c865b1352291a0aec99d0ab22264444845703a214fc398850b09de13b422f87f9120a057437288a90cb2196c52591b5138d05764ce8559113e230c44c845703a20e7493b88a90d0a56bc37086010bbe1be4929815d1a4a033c6b847f9933a1564452889903a20ea41d6926124ee22a436e84c9020e1fe405180a524d149de32c865b24d328148da8d70a4c326742ac889903a21b94454865b137a033c181815c939b196433089cc96ab0ea41d686e30dca2d52013c4570d0900560138015020948763d2834b1f9a4d7ca2b5193874e0eb48c9849f2389486636e9738a40f17a418296e6936353f4b7b46838c3e193c32189b10bc61a0a4d2c44508a2295a2c4c58d004e16241ab96ad134a4ba28fbc37506f227028f0c7b92c4947761aa87ee84fb419c7f3827d216134960e88d24a06b0eac1d687170e2a275c66889e892270ea41d686e30dca244a4c7d0671fce09ec79940238046162481a80cf04e2276c19d858d004e263c1a2834f13ae25040ab833706621e14169830d2b6540d61a5898e9f771e94a2992772d693e961d583ad1152537c38a89c119a22722437c66110dd3d8e3c3926c9e9f0c1cb344ef787520eb437186e524c129ce2a0853f14e538461d483ab1e15373e3dd86949aef0d1c98f4a0587520eb450294a11495245e1d483ad122d284e2f18a129ae30ea41d689bf2942271a4abc3a9075a1b8c37289569a7726740404b5594e652845054a9b83aa063453ec1b5028129b63d392ee93970dcc1bc80cf139528861dc940e93bf0a6c14a835304e926e63d88686935b196432d8a53236a272a4cec99d099e1354536499d933a297c26d8a7c935346d44e249a5861a0b4a4cec4cb12d5265e32d8a56931728846688a7282ef072c0a6817692f71c543d3874092d70ea41d691e092d3025ca3b49459fe641d413d8f40927306ec3ce491393a652844f248ff85123d3a478cff304524112414c5a92cad203616d80dd1052203402747ef82ae0cc2040c7ef0752435c1e690ea80970204025486b83d600d403f943a90b716a4ab547ef874e43223cfc3a707524ef236dcfbb1f491b6601885a3258a07fa351c7650db117062d481fe809f1704027466d8f1e1daa32ec61f206917ce1bb8379137d16469e4896a87ff19648e8430b96ea008c1d3853703b50ad608886a2847b0ea41d59162819f033c11e83ff13b6163401382b516aa0b540f180ad07020074011858307560eb418593f70446586c15b82570f121e643c8929b2c4a0cec9348123038a0594bc984ff0a1203144a089fd0db6275a15ac2b527920c4403b95ed04a90ad615a93ad015a0adc2c881e3003a160c11185db861a0c2c1908392856b078c3c48399056a598c334930b0f1258942f981230bb50ad63c49625015a0e0400e8583056258f415a958d0615176e1d383a91ddd16460f180230b120dbc1398dcf07310ffe11e80cf13b62dd4176d2a306ae008c2c495df04e64eb43cc80ad0cda1ee4b1281e30702009c2c18165038a4c2c17642bd874e0eac210423d9aaa033e4ed9057019e08f415e8941122627c4284858d0af6162495289fd0da6031437283ff131e1944312979322210ffe3d191b513be19642a18b550f3e275c4f694df11324a7215ec2d9057a0ffc9e4893887ff1ef4334858903b20ffc90295a12e5216441228696857b1ef400e85890b06089c1118a9b128108f606789db047a250415e830d13a50af60ec857b0b1256846ff86510b1a009c011858925ae0d5413982d51ede0c2c4c9423d8f724a944a281df1ec5033e4ed9057019e244c8da823d014a277a11ec23d16aa244c28482bd0b1a009c16a89d30617077c186810f1c220be215ed1b506162d5415e814b13ad0c2e1d483ad0a7a15042a18a531496137c8f042bd85b22d540e491b5003a160c18588a5057a041c084865d0bb6088c435465d90b6277c69d89ec857b0ddc3e481a90fde20ec4eb89fd11e20ddc8da829d073a1c5c1a38d772852525c15e89df018a1e8437291bd253e1e0c32e929886170ddc0e487f9020e0424185801d05b2160c111857b002a00742c180790bee5d244b7486b803a15ec2c18015131601e42fb974890b7042408389e50d470ea41d684df0985176e1d483ad14fe216c985430b87520eb498587870992279211ec913039246d42c6857b0b12160c1d483ad047a26744dc8543014a176c185899306ee50044d6844d2796226435187c9020e042498589a510b71e1c26446a387560eb40a6814b135233444cb45db922646d411e899d014a26e40e4858d0af616242c189690bb625a48da899d014a072422693cb113e1f7c42d45db935a57c44d886590f464cea11ec913236a08f4af885db13da025c00a801d00f21a8c72e809700d251cc4c546a3a3ba25ea2edd3c9047b244c2bd85890ca2025c4f88f470c4a27f2067c9db20ae4a34489853102ce033c3dc91b526161ee499587310a120cec1ab823d0a5648642ed89b1150e295c04b92370bc34dbca9e45db8a7a07241ce87af24fe) (ReplayFast.packedGroup 6 0x15ec36883ab075a20cc41a880b10b20e5c668839d1f4a22ac053945b281e1c54a9b804f054d0e761d683791c8e272422e8d70872f0054062839d120647dc51688ab0bbe176438987110ae508f600a89d7133a03140bb89e113fa145c1c5889d11b222843d581a70a8608f41bb86e50e0e0c0c18280cf13b60e5c81a88aa872f19842c889cc847b0eb41d58cd1133a03140bb89e113fa145c1c5889b119a5e4c3d58a0b0e2a51fc3a0861f067608f4067834b052e264a11ec0c50f5627f44f0899d02ee145c1c587151a7622842a681a70a860ea41d685f3137e198490c88aa834f278406281a7047a1b1452d84b1152d08f60d38177002a03141d583ad08be0e5c51489cb1dee2a5c11e8cd10f422a3c54189ad0bc614fc38a9220872f117c1cb84b1a36a03144ce89cf1c2208f449a8a9f0bc6349a1cbc0c50f56117c8da89e102ee26741d583ad0a2e0e2c44e889f11b2230c1cb8e11047a12c46688b550c5a2a1a258c015018a28b44e08c9312350e5e4ce80c502ee278428b838b1136233444e88d90f56117c0d387150e820cec69d89e1047a03144ce83a907560eb4b9c84e10dba1e1c3ca94a10e0a1c1c2218a1305fe0c0c0d7839713b5117e0d389e102ee0054062899d07560eb452d8a1914a61e84668853d0a2e0e2c527889d1132226c4508715110a236444488cd28fe1d0419d845f140a1b8c257c45d034312bc0d0936a88bf1e844ce83770dca1c1445587070cf20bfc1818a57072a276a0d3c9e102ee16342bd86d1133a0e9c1d481a7047a57b477791992d0e04c43fc8fb4834f27840bb858d0af61b4400a80c507560eb452d8a190d8a33448e28a4f08ba0ad45254177802a03141d383ab075a000c0d384ef143a29c466887a114c61c540bb8a670962291c22f8539083d12c68da89a906f2271222fc3ad07563344531850d133a0e9c226844b124a29ac210861f0c8e268490e89db06aa51c20bbc2b5034e29c41d483ab034a254c0bb8a47047a3c2c5358455124905de0018a5f075a0eac00a8a1d19a2298c38a80c50f4213bc4ce8447089229ac4928d51138a0de433088ab11521fd444388432c5e281c0bb8f8513b505de1d683ab002a28746688a630a2a03141a6954d02ee0bfc18380f327ea25fa0d3c58d0af61b4422f88910aaa0f34244899d074e0ea41d684b1034d155622f83a9112216342bd86d1075a1552448c45f0b1a15ec368899d074e0ea41d68487093e0f341f281a71f8204c477e4555879a46da258c3e51f8604c4782445f88be415c29697930b1a15ec36883a7075a467c22f905707560ea48c8855508ba463c2c18533096208f4529919907b2114c2fb8ef900ee2482258c4b1134a294a258c3a907560eb47088147125212c453b455587520eac1d68a4f0a66384411e8147150624b4258c45714f5117e22f858d0af61b4406283a707520eac1d684b10aaa224445a86c512ca5afc289919d231611742158a7f028e296a45ac3a7075a469c8cf84e512b61474b5f48918b1a15ec3688015018a0e9c5198a250d8a14448d345558b1a15ec3688015018a0e9c1d483ab075a33446598a3314321b148c844b188be16342bd86d1018a0e9c1d483ad0962467c8c386c50856296c708823d126a115454f44b18b1a15ec3688015074e0ea41d583ad096246442aa853919a228645148e11047a246c22b8a2c8aab0e9c2c6857b0da212c41d583a92322149415a889108ba293c708823d0aaa24b2448c3a707560ea48c88a4b1c2208f4494855588aa29ea258c015018a0eac1d686c514663344545853908ba224222fc58d0af61b441d5979321cd0e2e3d5855083370eac8e0415d8f1e1db2063ce2526be3f3200ac015034a031a00ac0151281031e00a894120ae1424062815d0f421c5c1ba899d129e031c2778a67140e14f40cd89a9019e291c22f89c4818f142429680c7018a05741d483ad13da0e2c36e8be487170c2c067852d0a1212c41c589c90cc2196c527823d150d12c629e86c50f421c5c1ba83a7075622a447388b50e790e2e18580cf07520eac1d6838b028e10b64e6899713850e2e0a8830b13b607642848717047a0e2c19d945087171ef436287a1133a4fec3a081d111da23bc46c88a110821c1c2a8838b05fe10b4b12892086171c5c0e98ea883370d041819628818f253c0ae80c5133a066c2588a771dee2a0c50780058616001406344b1929e066c48789e4833729cc062815d0f421c5c1ba899d09de299c5318a5f140e26a40a88a470336212c4558661138a033c1a089048337228444388410aaa15441c5819b085612c24d4c99d236a384411e89c5124a29ac2ac865b26a9253e1d483ad2942267448bc4e10101243e062927d13d12416181884e82bb05744fe48a5a9421382448c2b514fd00564f0858d0af6057436883a7075a4b8c0b3801482bb2dd40ae47f98916464a38dc9bd13a6081c4b744ef818a0ea41d684ee8df30ea41d586530cb210ec4a7415d82ba154e1d383ab0a62107a0aec15d0c860af222fc66111522264222855082bb27c44f4815d13d90c2e22e967082bb2a4c062899d02ba117c708830b0cb2196c52389c324fa142c0678a0506063462185c30b13c113be37186e520610c2e549815d08be0c2c225871b0a7e0dd4062899d0a16154444c891311510c2e7088375018a2674523927d140a)))) (q (q (ReplayFast.packedGroup 6 0x17d44b689bb02122764b1e94d68213001405e853d137612b40f981f50f660a0408483770e8e207417094d705621e5432980a128d20b7c5014377850207dc0fa9093062e41c2084c315070607d418d878d02120cec1a086f928822a72084c0a503a207cc0fa94d705621e543298791036e06f4a348a1102120c0c54c41098f660dcc42793992046212c28484cb10e210cc21883b707f6131c2828a79150a1ba408495d6850326ec002828103ee07cc0fa94d7257e0ac43c896c114550c6e25681f303ea4afc52a42818f6612b40fb828113ea20741708a17052e2934287850d129a521c52c42e18a123582140c4ad067619fc50b82812dfa2652140c1f505c2510c14082871fc50b860fa827f050a3f8a002c005137612b452885f513021e3454686590a8607dc0f981f50eee535c158892f0e8a1e543c48791014206dca348339141a289c16f930b14790b7e1bb81f703e607d43d881cf212641c4820831906360b7c170934a8f1b07cc0fa92be8beb26ec0f981f5257e26ec25687770f1a17d43a28931089a29522fac57d0b0a089c0f985f5211d1e364dd8777044e00140f98a8d0e8a33048474745800a26ec256878d0e8a24ba3c6c005137612b422b844f14a11db648e8919067e241a3a3d37513ea1d16225891e8e7b07dc0fa95fc8e371c6c540895d0a26299238dc71b12b2142c4a8471b8a1e146453047118e2224ec19f89948e230cf41a489468e0f2664521834514291be64d78a3f067a28aa341ca6112a2267c51b8a6f012e350233fc1f703ea0cc419981b70f223112256c0b90ce63112002c1a500090dd64868375134500164dd94d70f1207d40f982b1035e00142b34375933621b44c8400593761ddca6b81f3279e07d495f82b1014206bc3ca946903ee06dc3c88339037a1e24329858f004a006c284862b09964e2429284770cfe12b41ba8933122a24644958923000a249a256ca59140629145248a17000a29321bac9e306ea250c4a3895912a200144b1437586ea288c4ff8a1b145628c41bb86e90f4622b21bac6830c3e0dd45088a85153a0014534437593f6052c1ba81c90a861c5c3d191bd11de239c43881a9115212b4aea468383ea3dbcb6889a7136e26444cf80058dd2001233fc7952d6119e679e827b1fdd192e22994488c5b114c4fa409981323d5a2f9c1f5291d177e30f96d08bb307dc0fa835b2629166e28a897a8b2307dc0fa83590fdd16362c7857d0dad0a5e0b182968b131eb4977458389ae192a1fcc01503ba032c1fc946c8af7055c1b481948ae71d1c3ba8744803b0074a574555858e0ce22a9c5c9048e4bda277c4b3190d12c6643847d9c7649b222fc6691a0110be2d4859b1fed10b67ca887f1f2d0eb645180391ad50eae87490f31f2223ac7f743a988a62b8a1d3c04100f10e763d395ad070d0e5e4c4806912650e2e249847d23390c26247848d08f2467a176c5130a3a146469a42bd8f1a3eda15ac34719110a9e7ab916f02de3eba14bc1f703ea1cb419c423d802a06f405980b7028a350c0a041a7993e0d345a6419b8f6626c20bbc13104a9051e3238292819f0294226935b2d69029e04b82591e5902066958d2880471e443b6401da42e223a00ac081014e007415e86432bda1e7c00e82bd0c9e00545ba81dd00460bb42c4402387520eb401184e12942007432195ed13b603141d383a91dde04ec03b9203060e25ca00ac01513ad020604080a7803a0e9c1d58537083d0206011801d018a029c4af890903a2020430f864312c21be433f4081803a008c4af80151292254c5ba895b0a1602040a38453018a26746cb889d11b20ea41d680cf2e72528a0a3c99d06760d5c98289da819f1e543c3801d002a252439180c50046257c3d58957133a1dac35f87050bae178c34889608103008c4af8453018a26746cb889f1186007400a89490e4616342bd83a9075a020449e86832e720d6c3c380ce814f008c4ce8917014e57b482b896b00460074062858d074e0ea41d583ad028e2c14210950b0ece3bbc8cc813b0262480c7da8f6d0dfe05b468440cf8dae1daa053c3a9075a044426487950f0e367c00e40238aa6007600e83ad075600545198cd1151627840118a7f08ba069c0bb83a9077246b2011c01d00460ad454b401d803a142482b401d803a16342bd86d102ee278406286c5014e033c15a823d0e2a066a11ec1a7002a0ee41d583ad1315066e2c6857b0da205dc4f080c50d8a38dc0cd81a7019e10bc3d085430e82239c11e88a8819f0ea48d9401d803a029e01189ec803b16342bd86d113c234ec053833b003a0e9c2c183ad052e033c4ed8225255a0c44099871b1f01029e053833b052e51e44ed4297869a06944a040a787520eb44524023814e2674062817713c227f428b838b11362334bc987ab002a275c81a87410e7a0cec011861f052d029e4ce80c502ee27844fe8517071622643d581a70a86029c1b9823d206a26f433088a8814f2674062817713c227f428b838b113a236405389130e0d029e1d6899d018a05dc4f089fd0a2e0e2c44e88d92f261eac2c6857b0da20e9c11e8705014e41644b7823b04623ab483181311f01029e11e89db044e4f24053423d92260312053c23d05b20c2406287ab133a05dc4f089fd0a2e0e2c44e88d92f261c140d38429085a08f416c889910d24a3c45085430b1a) (q (ReplayFast.packedGroup 6 0x5bfc1b4469dae26207442587e110e2223c2dec3dd281d0b864f793b5034a0b844ee41ef800a19842a1893f039227ec0a3833b06f20dc41b589d904ee0c5414b87a7286a279c4258843108a1c5428a9421108221c494788a9119a1d042cf85ff281e513c2de869d03dd0b8648880050cc2150c49f81c913f6051c19d8379018a1e84170837106d6276413b8315052e50d44f3884b1086211438a851528422104438928f115223343a0859f0bfe503ca2785bd0dbe07ba170d3c92caa25b44b882e09363093c4b349af834a24ba4d6c1a5147909061208a2693531f6409f49a580be3c0a4d1c5152ec1268604b93fc933f248c0c7499d92ae063a4cbc08f0c3609c24c9c0b70051262eb0a92252f35262602b83a692ff115c0e8935c92eb113cb254973898250ac37582d288cf036423349718b0a15f42fb488398aa31f46318883190125be2c988f90be125ae266971292cb0d940ca45cb8b96325200ac0151bd118e600a863892c300549fc495f802a350a392c0150e49147e00a851e8057005401548fb802a23ea4adc0152f1d255e00a946e92a70054bad4951802a5e2a4a7c0152829252600a9732928700548dd4941802a5c1249ec0152bb924e600a91e4926f0054af74935802a4a42498c01528d924b600a94b892530054a5d4927802a4de2492c01525a51cae00a872a9247005463c4921802a495a48dc0152649245e00a930e922b00549334913802a4a4a484c015250d232e00a92128fb3005490847d5802a4852014c0150051164e00a85928b1b1cd42b5409f813e1cd43ea87d9117622e4366857124350b1616281f32e9241842c6812f122516360f9974920c204bc7bf42c583e65d248308e310b1a00140fb82c5040e232c01c822d2132499488748cb83ee3fdc7f28e291ff50b1600281f703e607d47ea9049207240dc82680390d42035ca9986fd1212232c12c82c492273dec1168f98921f051c2ec8365128d242e01c89098d4253da482c305018908be1178420920727ac28689e691cf1e4434b489b837224e23c6c1f703e60c4c3c6889a818f1e9c0634811839a20422cdc34d0b350e2e247838a91b3196c4dc48b58dca481a36dc3830db5176e0ef85da915b0d346a0443f8b0210fa452c59d1c4d1e7eb31879e913758040a342cb8b1e0b2a2aac15b0aa9170601e85c089e71adc2794891abca36921dfc0b7077d21be2d48cf490db1ef4931484f8b3a5eb241ac10d2f4520ce2a28b1890431ecc675481b8006377a40bc015053a001499140078066001a408c7a518111fe617f8fde8fdf00d4a93479f8c2a491a268c4d110dd07be0f7881a85971bb4165478d8f1e0bf2117c4270a5a1052040c0811faa3f9c1178e908cf319e48384013828e0d940fb94870e22004a3b6c1f50e8f190c7b74711800a275429ac2591319004e113801b03e607d400985351fba40dc11580791d5d14d60a383630a6a4f740a3833b000a27ac4ec92df13b9051eb7e8147131917ce0a88cba828f17cc0a3800503ea517a18dc0af101d0a3679682791e41051e1468147254a0c6a374c30301890c6e4ec831b0be707dc0fa8147262a275218dc33d0dd10a3649f96fd051a07dc0fa8147262a1d1c18d890d0eda17ca18dc31b282e051a146c31b25561c440fb81f5028e4c54b7e879f2dfa1e344c681c9000a028c0fa80971e4a0a323cfc5f313291e36b7e81f703ea051c98a8a150f3e2662388c7470e220cfc1a196fd13311c460fb81f5028e4c543a38a152dfa1c423a3d2ab06370c6c0a3864f1dbe0c6e4c6874703ee07d40a39315000a096451381f703ea051c98a800504b20c6c0fa907b03ee051c98a86431456114485b4747828e50cc3a381f703ea051c98a96fd0f1a26623a3c27703ee07d40a3931506361d1a013c65b0f5e4aa441080268f3f0d0c2f9478d8e2241a23a3c1f520d11c1e3a3851b0e0d1d1e4ac850d12b91c1e28a8a80828f051c2f986e8828f27ec3748277028e07dc0fa834b069e1c1c3f7894a8e8b1c3c38a87172d551be6421928f10960de405181cf0d4a16fe17181a8863b0c742df831e8dd35bf44c646a9806e546233fc6a9102e5602198c51112a1051eb7e898d0afa162c0a394712dfa19440fa907a828f35e41988147255627ac2fa896d122200144f780c51a5a2742198d2ab13d600142be858b03e607d4198865120f6259c4db890d135e1e940e88457285e4a749e594b30a1224ec4d381d925ae05646608191025e5d222fac1f703e638b2198c3310dd217d403489668beb19fc19886e900d217d42f946e98026006c03c857d0b0a242c2fb82e086634aac4f5867f0f4a004c00d807903ee07d43a286e90df2396c3a38331035651423a3c947012e24623a2c0050b1e15f42c58585121a028c0e8845301861f7c44f94ab09ba26ca37cc1f703ea4774009801b00f22754374c00503ea0d1412c8eb28cff004c00d8079000a4aac4f581f703ea24cc4db839708a619fc8ee8a3104b23ada33fc9b7126607d44b180971cb516fe12e85be8beb07dc0fa8967069e0d144ba91dd126d12b600280c513de27442f2820724f2204411f414783ea051a219cfd920a10dde9868970863726344ea8343127d0b860f99748821307d47b740059376001408487770e8a0c6c226878d126104264dd81090eee244216fc51712450a0628c89228213) (ReplayFast.packedGroup 6 0x34920f8d57710ca54da0bcc147000a296451a836106c60d5c4cd894d1a2a285a060c1d1000a028c0a387e1018205e452c8a3506c20d8c4cd8097129905e60e880a30fc2030c45082330ab1020e488801b03a200843d7800502f2020c051865b0d0a231c3f080c310e24e0c28d93030e6219dc2be858b03ea0a043288f6f000a16f40f8428183a21ebc00280830146196c34288c70fc2030c43893830a364c0c13b81f104670f74aea40838106189430f80050a36028c4bf80650cb656bc2eb81d10f5e4f2ca1781f32da226c2041c625000a196c05187af03e20a049e680050146196c0e88281104a0a9495486210c4618943d7853d03e6175c15088730fc6030c06080650466011c041824f11f90a86aea83df2baa07443d783db019d020e41d8147067600141bc81e9005a08cc40c95190e2e1f44455808306390a06310862503a222843f088712966030c060802d272e01fc91741f1828e253451a835f133505e600280210036051c19d804fae26207442588490fc2230c44783f311b1006e00280210cb6051c19d804f02f2006c0f88a3d152a5e1430f86252da226aa00dc179003600840f88241828e001454a895d06be0d5412089aa83e3006c0d2893e82f3001402780a30042006c14e8677235e051c19d817906f60d8c1b083570f7225744a6893b128e15142f9825912b25d7495487210a4e0fec412879d03ce13fc43884b526e225520bcc005009e008400d865b028e0cec0fa8179129a28d41b297850cba266a0bcc04f0042006c0a3833b02f207c44a541798e6200840a3833b03e20a82027c01b135e241a00dc91102f20084027828105be0b8400280a30cb6006c2c283c7072e26ac29881e7099617d4a5b8374872f0724002865b012e3454a1b87e1118e5c8451742e1800a266468a8a1485bf0014051814706761ec44d081f113350a060a3817906c200844ec814b800a196c0a3833b029505e60108179050250044f54281800a028c33b896d03df33040f9902b26b2418418684ac82f3013c0b3836b028d052e2ef9784809f00840a3833b009e052c0bc83530bb2290c0f88a5882f30084027814b028e0cec0bc899b136e0d5c0f8899882f30084027814b000a028c0a3833b012e536c4fd814706ae27620a5c147067600140fa893306b60d5c486891d0cba4f8a027c9110e62059c00280210cb6028c9a4898d028e0d4c0f789dc80430b84010804f1222052c4f5814702f20a0416f835313a90b7e51a8a150bb207ba140c147067627d428d850f0a32286c14b85d9151105e60a3833b128e243c14b835312c6252c38389f48297001448880a3009e0084170814706760a040bc81d1029625344a59713103a212c3f088710b7a030a0a5c1d1028e0cec002814b05be025ca1b87df113e21249e5881d1486285439196aa8297051c19d850f029627d44cc4179800a051c19d89ab144e257404b8297039250dc54087dd029a1fc438d817885032444027802105c2051c00282811356289c4ae8097052e0d5c0e4943715022a543ee814d0e0e1fc4a454281804224440278147067607d40e882811276251c14b835712b2258c32e928085030744002828105be025ca1b87df113e4f2c1cb8a170e2242221cbc147052e0d5c54442df932a0a5c4d34281931a052e0e881470676001404b85e1286d013e02796ff13dd013e027802105c2051c19d8005120e247c497890d039a052c12c944f104a208c450883928321dd41408556809f00841708005009e29444d5895d04b2072404b944f282250da027c02113de013c00281f5129a029c4cd404f828e0c541b3836f000a1db4027882526f64f244b382070bea2642027c1d10fc24c5c03493c912cd00864f782e1028e0014027835f06aa0d8c0108933136e28c452c8a9504b20744a2788250fc24c5c9e483968043013c1708021000a0a7400d80bb122227ac0a3835506be07641bd81f703e614d450b84d1143e363c4ff854305be1b9451745438e2a288c0ac86e689a3051c1aa835f0a6a285c3d2800503a2134216fc0050cc21e940e8853d06f222a445588990fb60b7a29ac9dd000a150c4128535289d150e00287a503a222843f082df90e25ad42de9316809f27bc170814706760014027891f125e247440e89f5109621c4a2d83fb0a860b7c4994543828e00141ae83652cb6246448693ab1255013e0a38005009e0a842a18a9514a20d741b28a2713560964bae944f07f6208cb2d8839291a2a022a1c14703ea150c52c83650e8e266a2a1c005028e0cec34e42a1828e0cec0028a3514860d741b28a1513320964bae944f07f6208cb2d8839054228ea027c00503ee07cc2a186df03a21e940278a351402363c2688a38809f051c19d8005103a27d442588430a2e14343f08871251e223c5228065000a07cca2d940f289e4deca9b88670f9e4a1402746df828e0cec00281f703e628f45288a0d0f4e363c6538a75109621c45104543828e0cec00283790dbe28f452887a70a8619849ff8ca71096210c4228871251e2334a2d944f0e82289c1ac873d052e26ac3878a81050622a4a2b84e90df11d06a6f86e515211b7e002814706761b7cb89881d13ea212c28b87e110e2223c2de8a448dbf07440a3833b000a28d436f8a1506b20a5c4cc8a3b29664a0444c889f251e1f7ca278283246d1b7e18a8731028e))) (q (ReplayFast.packedGroup 6 0x32642a381c38a1a325a0bcc5a5266a59820a8cda3090612646cd854f1b1904562a2854909ba135468940c9819204541198179045504560f7822b04b6054408a8179838606cc06681e91bc105462848f6f2b7253bc212411582f20d8c0f7822b2b560cec2a3854b0c3e190c12e8cf119b6054408a8d1684bb37946d38d7309ca09ec6e08dd884b714242d585af084a56e47b7422b8a8a08ac64c40c98a120322115c22b046756ac0bc81ef0a1208cc23c8483262635fc72987631ca20a246d94233ab5605e40f78d7b262638f42478e490ec639141448dae8457151465a85450a8e08262888ca883df07bc28481b30376063a0f7c25b02f256ac0f78365045637920f7d5ab04660824288825b03de3792104c20904b708cc0bc85470a2e142c6578365180508ce2a38c970466327c0bc8365180108ce2a2850d193108ae2a285490a8e30f4621845d186908262a28547195107e66868449164907be2a285490a8e34bc69a845d1a4107a62a581e90a16143467c844d162907a62a3854b0352113461f41a9961a145c58f41798a1206cc0dd819282a3151c2a595c119e1053e42e83f4819306cc0dd818f1ae603cc064414b802e01e208ac65903a632fa084c7b526cd041e492896081b723bc42088ed110a12ba067cca52405029e319863f0b2501ce04581352ea9013e226844f1a3900b662f8cd917b221f4661402181b21224232401b92e60454261401383ea07cc00280210036263400989d1040e40dc7ea827b1e55004e00d80130042089c0fb81f30bea4c34087878c803700b400d85f513a1006e4888147005a008400282070146089c00d81f3120a40ec0f7839125f500b613b801313f600840028911044e051c19d81f313b2073c3d38ca7108600b41b589d502ce013c41b801313f6001448881f703e627446c789e30a8201cc053829f29be1b740ce40a7802627ec38b8021028e0cec0fa8fdd063e08a4115814f20ce3abc1dd812f20fa0eb47c3407383e607dc4e88d8f13c6150494789fb1202001405183790b1e15f40f481f5206e40e4352825d0632197c3e480db018a1b4c82686a125ea1b0c417404f85b20c4c43e402d852e16444f3802d127d004e027807300262442039c14706ca24fa009c021009e006c0a3893f06c6004c4ec89ef0f62041a027c01b122201cc067804f13dd01ce0108005122224040a381f703d207cc0fa898d0212519c04b80a70ec607e47968f2b1e623d2412d820704121a8441782c080432444010801b028e07d4039898d13f6052c4ec835706c61c4449f80971e59052e08387ad0189041e1c1898d028e0cec0fb81f5194e212c42187f5106e041c49f8367012e0a5ca4189e7029206aca9e896913d614243db8566820f2634002814706ba2754a46877913cd01ce01089fb00e627bc067c14706c227640a58457280e27aa039c01b009f1ed4322922c8043244402796ff0042013c00d8277000a028c2148147067627bc4ec865b0f46073c9dc884b10862134420928f25521a94039835913aa1c5c06789e70a5a1024aed842313d6187c22b9784819f00141bc81f703e614fc0a888a9035205e436e810705fa2742039c731028e0dac49f8315052e23dc2ff89e6804325b49e489ef280227ac22b8020809f25b400d81470676001402793c900e60d544f7898d13aa1c4431285f3004e279caed89ea80e74f24398814713de26341b7893f0f46189414b89a313cd013e0278073019e08cc14b89028467051c3988368819f013c03989d9028e0cec31689ea80e719dc00d8429028e0ceca1195db019e266449d89a7039e1e9c03988ad0a2a1c544258845284e210446685ff253e08ca067d5db2846051c19d80cf0e8a252c51d81c9012e053428a8a410f421fdc3628a36819f051c398836d067607dc0fa81cf0f4e01cc42288cd019e25641408969054205243878338854319743a142818e62051c19d851d0d05033e0e787a7028e0cec067942113460cc2067c1f50cb9013e398857d0b1607d43288f6f13190086398828103a2073c0e4804f0042033a140c9ef13d6001432d91d1018909060f084cb299108ceac78865249505e62df8782819f07444d640c38e42590a060c1f703e60dda027c1d103922572010c2411519006e4888021003500b628a81470676177ca1040218892277200dc14706760014010801b1222020c027802c8107074405187af0cb621cc43487e3113222f4061855907e61a1a016c021010624440bc801b03a200143d7853d0cb64e5caea80c105be00b49c1930309ce13a4150402d800a028c016897f07be5672016c00505c2074428784e709d200b491b82330fbe227c8d1402d8746074400280a30f5e14f432d814706760de41408d272346033c2cb8899285e00b4024928f106e22a440c831d05490a061db87af0a7a001432d837903ee07cc26583db0d0e488446388bd0dba12acaa3928f020e0a0415242e187fa074405187af0cb64aa48448825251e22843f088bd1b3a030ca708687005a165caaf42df803624440e880210f5e14f400281f51a4a20042ab84e709d244bc150c4cb076e001432d837903ee07ccaaa86850bf6231c36e84ab2a8e041c140c2e305fa131c5044233800a028c3d793a7246d03064888021010605e4aea9397003600143d7865b0182209446392a929c21a1c2cb81f107b6) (q (ReplayFast.packedGroup 6 0x254657f844b161d25368ac8df692971c94b5b494786c64b9a3afc75f053d24fe7068420927711940784933893e12748d0492f892a125c24891a692573e9c8ab848b2291248e37886ed0b25247e6d882b2923b1bc437689198c22164a488c76706e1243e193890d81163642483c3270389241614e800507021d7431b864908ca164a481c7510eba0a7a1e9c3d312063b8c1e68ee092070f641f2915e92030e043ec865e91fb254c3b748f9810e02ea478c997084123be5b283431995228645088ef23061c048bb48ef8dfe1c0c8bc48ed99fe459c8b883d122c9231e99480fc917b048409681c49143449489186fd223d227e8ae9155093a3eaa447caf9088a2bd2445c1b7035e0642442d019110a3a641f8901c910b0f8c1f28ea290e721cc1a5834916f121ce670834f16c121c6b09834906962cda434c1d50dcd21962d585c9048e17da1e9d1651dca0f4c8b0485d8eaa0ff241dc24327a920e625d83c480e7021c039482f826a048c0e2482dad6624d2412c4531905208e09b8125038920664ab81c49003038c01447f78e6a1cec86047f580a259ba3e4c9090ed1185e39286168dd32fe43748bfc8f631f243d847f1ae5643c23f2d0f11fde43b479e956502de1f4440347e3a8163102048c1b90382548c04847e18362070406647df8bda029a3eec7870f2a1a523edc10b01e11f4601992bb0fae583a0fdd53103f51f3e87690df0e863cf23e6c295064e0a6a3e4d6b9089230aa3d8cacd15a11ebe2d396088f3b478c85847998b46492c92d81fe864709dc7b7832325b51e4eab2878da4b616322c8c6110b211e2e01a959485430a24150470d8e1a03123c1c08d011204a23c0c7bd1ac91de647890aa8eeb5c045744323a97a56da14cc323065a0a623b6cc05088a2ffa3a3c37705a51d1693685c50bed111e3a284471c391d16647845119191c1e383906d1ece09ec84546178c2e105227ec4fd11351a1e3438ac683f307e422996e28e8701fc0b78033013a566c07c47418e4a141239ec6010746167c34f925524951c6e3908164850303640b7803305021f9407e42a180fe0a82388c42b10bd1c3e6058b3917fa30147a78b8c8e1b137426a8ca08e0f3c9c81282831fc11be606696030dbf03c449446dd82be056c01446c38cce5a6235ad6cd0892114c5ea46a5ae325d5c9f04113822603c234ed79109b2145c8ed4699976e2ec49288baa8d0f301445a8bf88d0b0754035892d038a02a4493818e8d0706bca06467f86fe043c0e24661abfe0cca1fbc7ab03a201a41fb465f83ba02b40e2465d8cba11442238abf0f9a2f5232ecbe7158211143e68bd68c5b147c386443f878610fcadb4623a602184421045f58b5656622f0c321255d177e0f081112df1017602e80590389008634f80208bb30cb40e245cb8cce203c91296888b7f17242a9868d0e56164c376829e8b7b022c0e240a5814a196499d45a583b2055c1aa818c8b230a3cb3d458f8b4e00e4a75882d11a22024b0445618c8e109a2acc6f30236522470480291252057c0e24557aed61b422a7c5a303f9152e5d580c506062eba064c0c91349152606485ca80e7032403945478192267a2a2c0c912dd150e06497948a83032470a44f9819213e229fc0c91c9d14f60648fbc8a6b0324746401581920052293c0c91a8d13a6064959289cf032469944d18192222a257c0c916b912b6064977a89570324af142678192099a23cc0c912a11196064978687fb0324a5843f5819247a21ddc0c926f90eb606495f68253032409440ab819202aa1cbc0c92be50e46064925e86ef032435a4375819252621b1c0c929390d8606489228663032464e40538192014a157c0c9055d0c7e06488f8863b03249794319819236da171c0c924790b8606492708257032409542df81921a6206fc0c901bd0a7e064879c838b03240e2425d9df65d320b4c0c9134a0f1a06ac0d502d203f2064c0c9053e09742a4854b079a0f84ad293131c410a7e14f85450a9213846f5429f81920f3c14f8df307ce0322160c055048e2eea064c0c91bde374420e87990f161a543c093131c6a374412e82c129d237ca160c25d2b860f6c70d42a588ae2f52150d24f006a549212ed3131bd60a8412e8df307da357212ec56104ba355a150c3f307ba0fbc6f9829f8ac2386a14bc03f02090a0642c88771c5d09761ee83d51ab9096e18b867e8467300c602850d181508ae06b94f883df2abc554850d155505462f185e716690456630923e81934c4c0648151022a37aa0f4d587105103260a880c90a8a151c5bb41bb860e33120d9c5ad1ab21b5a027c04f19e505460a881bb0b6a06cc2428d88837757340d9c1512b5206cc707848d262638f20d9c1512b5216d40d994ef1b3506ce0a895a9262637e20a8c78b0f2614240d981510ed106ce06481b303d256ea0d9c5450a8e0bb40d9850b0a222e0a0d9c5470a8a0bb45bf851716f5054606485450a8e06cc0a881ef037608ac11982ed0a32190c69842338a8a151c2228b7a8457142c28885131706190c5c041bb8376144c2a285470a962db428c8d0283df06cc0a885450a8e152c0f785130a32111c68141ef836605440648447037715142a3854b16de142c5b64151837638ccad58e39093a05420ddc4831c7106ce06485450a8e326464b850f1699032628481bb036603240c741e98a8a) (ReplayFast.packedGroup 6 0x29e609d83ce8ef31de4a65813b14e51de653c877914e7285422c8d07005a29ec52a8a7303c529ee0928227142a1d1417d85ab0fb91de653c8779142a01ac22c92e1044e5e5c4b8802d18821f8c3c3920b0a3d29e609d8a1503ba01ac9db92e1148b53a41e74a15805a28543ca86650cce418409d941d1c62532c6204a15a0c204ec93d802d10ca4c1a1e7c3cf148a285243ecc11184221f45fa4a7780ba088253acf7b045a3dfa4e6c1591399081e1038bf894e753a4b0e8a71a1420f348514a6f9826081c5fb4a6b868e305a534c3fd27c9219643284d709b6312a533c307018929965a1834d18a10cfe19f8c1c94c70d3459c4a618336312a52fc7910edd296eb3f8c4c939b06e444d815713992966773917707e245b21c3c7ad070d1c3e38780c48ab30dfc2ac493186c611da0adc15b12611f8e26587e294af19fc046893094ab3a546138301182929461be8a50947b0c1cb704a37ac2a38fa51ac4cb09a62c745cc4a2192ae28f250dc205043e0c766de831c90cb30e426e8c34868733241a18b60805b032c51b802d051a27cc13b8865146a28dc016828d0c22284c13b93532c5a580c5108a1a946b28dc016828d13e609dc52a886590ca28d252ac02d217a09dc1468a370c22580cb1690b714260fb485c8a219442208a529c21d058e00a2528c6dd1045293e0a38193032a00fc4ab4a4d84f63aca140c4850501292e5a5834b16ad29261a18b4a92fb0cf41a48b48858b0b144be46f9ac5a1be2523cedd22a608e48024a438f4a4d8a4f3c3f31d89250e24e892a805b00b4065425d84ba529a49bc4cb25122f8a487c4ad2f32164a377c3e1248116fe37785d48aab19a484140ab928600a41b18936805b28dc01680712ba100b613b962d146e0774b018a130cbe243c03893d30156239c32189f30b7e00b40f989b10aaa24a22dfc1dd276e1a94a12402d84ee58b451b81dd2c06284c32f890f148e19e40558db5005a49b409d85be805b07749db80ab005a1a9493d402d84ee58b451b81dd2c06284c32f890f0cf24edc05589f3062641844c78bc3088a00b45df8303178d25ce7a488e59ff609ec83e472f9e7a43148798f9121262394876460daea63c821e7d0d5218a0f3c87541e39fde410411490a6815728dc13b80cb2c5a53a4055934703c6243c33c8a470f0216fe1f089448157290c51b87e12c5a580c06589f30b7e4e7c4b981d7015603340548a490c1a01c46ac89710d0a14b439789e70626152c4c74a49946e27cc34687e1140525ce5218972948f3cdc7f5827b20d529161f083d5218516feb1685bf146e09dc0eb8d55121d16fe51b85ab0c2207d44f980cb0fc21a2c13b836d0b7e28d69908a349487190c51bca370d25290659a8b2d06062cba51fc50b16fd017e02f8111079528f636e836c89ef105427b842694770234015841491e7197c99e470791e61c1a51ccdc325c128b63ec802901be0502479c3cd11e5186630c826e945728ac5168b59068a2da251bc27711ea3dbc4f98a35268e498c05687b5019a075c1b84a35af2e5a249e94839819220e40e24a339ade37d41448da48bb30dfc08d85d92485152e2a580c5060e366247fd15111fe400a518cfe9217a08e47604a2f811609cc138815b0cd2256a516c33d06962d7a515c349069e0d0c6664a299b9a35341f58df0944f5e6cb964a259da643c41ec90dc9447440c1438ff29443197cb444a1f9b7e09e46d24a1d84f241c2146d48f051a0a1413f8fdc9437286c1428ff707da3fca50dcf4507da3d0250cd10107c64322509c2772a46284a47ac8f51fd23cd414490be942f43ac50ad0c9079a435a2aac55506d1284e6df94911add00ee01d8f7a94230fb48664a0f85f228243c387952415283672a80c4930f168c4c34a0b823206f44074a0992460be2503c1df2b412816491939094070e5c98c4a019cfe0f9473f83d9231e3ecc245918693ff190c1b649ed826227b249dc377127527f60459632927f24fc21349fb8a4a4fb24fac46b0c2527c60c7837093df248c17e4115893e04520ecc1d92b41187630e859293db04cc12549dd93ba092a4f5c08b04e527a62d589d093cf2eec01489a70aa9279698894b493c716b43a682668da70ff436949e1925e3f4a4eec5c907e9276e7368f611ec927662d593df2d1e1d743a8826693af0aac12549d5970e146c2868b7c93a7381c92147278b8e5e62170c37d053e0b843934907920e139a487d403121e548c05481c4938b1ed44e2829e80433e8489f9145224e48fc9b6802093a3150432849c38c32270a4e7c72d2c8127362a0872e93971ed434849c98c9218dc49149c787fa51aa2c5c58b0afa194219cd2fd067127162a483c90dd6246a4e1c32904dd270623292e6937f04e4099818e937b103440748e78f0a239a4ddcdad246926e67ba86ff1eed26de06483c893670ff436b85750de926c602e821c935f56f41e349ad83ae063a4d5c2eb053d269e3c7832505f9269618e83f48cd71b94335475f8ea61d7a4d1d66508e1267e2ce977c9337248c14f49998f1e0c9417c466186d20b24330499587020acc911805912dd264602c8222931b03241e2497f8b024b9a4b9c27706e125be18e8222803749ac00d4967883a063a4b1c60d0e4f1c9c2c9495d9abe1bbc2c94959954e2bdc58796691629255659084e0835306a4285850d1629)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b43644bc79d9a08d47f94bc580ba2eea5e0c17f00b92efe28a8b1a9723196c9814b8781ce0b525c2c93d08752e065f48457158528fe1768517147d2dfe63a834119691236246892e87a3445c88983d122312a762c38a9c96772dfc1e4422f845e24fa584c16f0fa107f611681fc889b11345848b25089e3432584c44b08ae2c22439c873187630841a68b3a96ff4ac42a441ad836a06b20c4c18903060712283d0ef07b64352015c02b0a0d242e48590ea96834b8c5d84b27953203122a9c2d52d6612aa226cb271a7a113468740e781ce154a477cb4111de30925abcbaf20462eda53dca7b16ad2d8614a8b6105352df67c784811f252dde7b7832111e92866327829505360d6caa54a11942228621a9c99706a6552a5bacd6708292dc65598bb908ae2eda5b6c93d13352cb613b8b2c813f127404f4b699932346463f41d783ae39025b2c22d20992d86131836a94232d8450890c496c30f845afc3e721dd2d761a78349191115662ac81f71b1d2d6638782d4965f2cbc567490f8ec25dd2344c689121d29ee2f48a7b19d12d5e53d8bcc8efb1df4a13499b86fe266a5aad16f1ed605b47e34b51a026524a5a4cf7302da3f3a5a1caed25b61dca311c57f0aee188a59bc6f127a92b061f68ac092173e447f790f32126125c4854b339f2212748794b2f986a115c61b4b2d932e3dba4fdc9fb084d2c6624091d495eb42cc7c5849f21412b362d983b495830f5486d4aafa4022abc864849921fd2abe249848f219521fe43f842d092e442a554ca1312060a3254fd047220e08b47fa4a9d8af219424eac9d521990d1e1a38b2882a305445c285e916652a663fc9715215e1bf48594347973a2e8c1a38b9092eb2dc4556844d17010a96b268e0b2c9a25d41524a97927a110254acf451fee0a1485e4a7b8bce178c5e749d5a07e08b47f547efa11a1fbc7b449a19fe63d0414290b8835b06b40c6454d8a9a275221fc581087d25f61a489a092c3043cb6140db8a22036a11ec1af0479012e1d0804a91f7051c47d447983aa11e217bc97d05ed24ce24b893287ef114c1fb47df94f61f7a416c68b1059035601980d48107115c0414915a9ae25823bbc777122908a61148dc68cbf0e0432f40a7814e29ee53d80128eef1ddc0094a938c7a18c401680130b250c76102831c90d70e8c4354a918916352a547c02d2c5525a61a4896891ab144c80f47c785122352297c52f0f8d2a3637994888acb07542b24a7fae865cd253ccf7b1f0e09ec78d4a23944642e2517ca65184d28267f590cf05123cda4f0cf7b1f360a2478d448d891a2782497ca09125e36ea504d1a1234a12747dc447f94123e7c23f91288c3b00b4009861c837706ec65e830519bd278624989e0941311ec24a8fa28c47161c311401d88a600721d4c3a9193127968938fa1093e451227bc4f70841052e0f4919481d7003c0a5402d805a50140168647019653a407593330f7648b46e793c10152108429286128f4b59f43d28cec91970be4b4e88ca88b328240f982f481d700b40759404858327942fb40eb94f203acb1684590fba0b041bf82fd0b92580c4794901852a1c3c13a40eb88b229e40fb82c107f2004400f80eb058e2404349802d2f2e4fc2387c29506420a6a160c02d0c8e1a4c387802d0c8e0b024a7d69d129d0b0622c8693145e0b0222cc9f308b129c623284c494c72f7c5e08bc894b70d6c13a455381d6071222cc459019513c6aca94632495116653f8d070a961162114cdbd0452369222cca6329d200b453c829514c6154c53f856108421f74b1684592c3a56dc2789739099229c45f18a5a94e329c40f14a8b828e24a2544d0af07c64282543cc8318ce0314b518b50950b0b3c59082d082f751840bd4a8387ce426215ac2b518d902ae3cd80aa95031f542624a5394a64b3230ec9170c3929fe53f870f14c529fe53f9471062529fe0658a630aa600b4189835314fd022e045827494ff00b499089712f2e0fe400f82752df529eeb7f802c94f3191c0164a738db62f12531d405005b27cc0164a2f841a4c8248dc63d0f6a246c4848d5e8583032cb1682c105f60bd43c387950b8a1f740fb920b145d296e8a09131079a44aa4aec95d053d1c3e12480ca805b1c3c0168b8c9023302c5318bfc868f0d1c40848f39b2607744794a2f86fe1a3431980a712460ddc17e4a1594b6308a387c70f01951de6334971a8e1f0774113806b00e21c3c51787788e1f1c3c3da8227142a155434b4a538f1e2572387c07100d6077411387790e1e28be16097972d264e7c0568a2f0cfd1c3e53982270ef253940f9807100d629e40878a7b0e1e4e7c056865f011624e4528892d02ca364407594c305f11c3e53c877903e629cc11393d50afe15d45028a7b0262132c2aa927b03ba01ac0388d07005a4f4c11381f3015224a45298369293e1c3a53dca79021e29cc113877929ca07cc038806b03ba29ec9cf80ad0cbe022c5164a7b844e1de40ee807114f2043c539814103e64f542ba857f140a038c49496030cfd29e611387790aaa49ec0ee806b14f629cc683802d0446295453c85d1024a1f8c8554a738246089c3bc94e500e229fc160979714e529fe3bc813b03ba01c453d86932ba24ef253dd3b72f3529e611394e500e201ac111821d0afe29ce9cf8a2f0cbd1de650a94e90ef2385c53c8a73079d) (ReplayFast.packedGroup 6 0x317e91a831298a304442628b838f0e31425bfcb7f19050e2e8c4838b234e11ec8eb450182b214025bdcb830a222dea628c78f0f2a257227dc19525ba571a076c0ed09f5069e63f8b4d193e325c0e581a728411aae23896b30d55313e32786d4988b25d4555844f16dd30ee3c787950f2e2572612c48323352fbe61d8b8c97db249c978471b843e0c74391871a97d315d42bf85812b8e281238dc2051b7a087c10e89b1063a005c00c871a847708d411d903297ab2f545d74be5940e0da25f0c17f25f92f56b898bb6979f02d44934bc78316416a531cd05018906ee0dd8a6296c7005c6c84b3ba98649b2538ca7127c128565b18a148d932cec00b80190d912d8e5e38ce7069e2d8a5e3c34b06922e0a5d9d4392952164a5ccc0c519060c0c6334b8189c242aa59ac0c518fe0c0c63244ad822212b258ec08711792b16484876a956f03240e28169016600a2550cf35216e02fc76048fd8f6a23f2031c7d900c52a4e491926c94e3281c538926d0dda171405387dc94e3092c2a588c48b7b021c2de454f8ad6496c2a74a559f5e40348b080ff22d5068e21381a3084129065c680c5060a2fe2511d689120d283e07184aa93eb12e45ea4389839e0e2247ec02d002623f24e8c95324b913e625a84f89387245c34a4825904a2b7a4dccb9d03362e4a4bed0c1217e1cd485d496b9e3602fc7c848c5a142231475f494d956e2afc5508ac4926f5b9456f48ff805a004c4fa891691e34b3c0cd48c587ca429a41acb9d08a62ac2418cacb03362b423c6c85d0e9215245494727972e2f845e48bdb15763eec5e946d98e4e164c28f8a708d571194238469d8b5e4c4234cd40b17c51a2633489148bcf4c443a244d98b461e340ff44d38c021b620e3d56100d9068e2048538812f068c0e3825d012e0e6c5c98ba125964b0461f81e10cfe2e645c784d5060642aa266ca5520a512962f38c4e83cb0a1473941a3812e068c0e3979d083a3c520e3c09710f617e20d1c09707364b0461f81e10cfe2f1a0bdc41d2f5105d618e8a76828b5e6c5f24097941e2e344e181452ab630fc50792c1106205d404b817b0ec60cec0a284d3141e068c54c8be9166a2f3c5ef8ac311fe2fb20bdc1452ab630fc50792c11062025c0a2817509a6283c0bd810f034630942d894850c6e11620bdc14509a6283c0bd8c250347025c321817482f7004c04b814502ea556c507814325821d543a485b10ec247f419a863702f62f8c85590ff21722f0c520851906920d0a0bdc11112ba1a243ca81e517a1025e0a2817509a6556c5078097005a20d49728a9d2d1e1f0408781110dea2f8c4e883c90b663bd204bc1452ab630fc50792c1106205ec0a2817509a6283c0a180f3012e496454c417b828a05d42698a0f028603cc0bd91f90a9603145de8699156505ee4388097114216c4a9686d10d564b345f190b8812f21c45f48b3515862f3c5f780970a3605ec40e414583be05143dc9282828b281c0ba968f03be0514086928b09a6283c49b83c91dfd05d6aad8c3f141e4b04478817523f221a40e381a30676270c2528b9d173e2e4c5cc8b971562115c4b544a58f3a528c5318bc3099a2eca0e3c1752456050c61f955b258221a42698a0f0346062c36a8be3176e071c34e8ba0838f136458e8bdf0a2e2fba0d1c175187e556c9608869141e2f8c5118b8c82eb270c46284a5067623c45078175173a2e7c5948b9315624dd428c8b9682eb23144788143094a0cec2698c3f141e03cc960879d0a9619fc0e3894d17d22f3c59a8bed15862e043d9881d12fa025c42581a302e925369378703294523fe28c9374918b23c42698c3f141e4cbc0ef92830f722e3446286d5153123165f48b3517da2b0c4628bee89b323fc4dc894c894b52fc47884d3141e050c07988f5173a2e845948fdb19c62a6435f8b9709b21464252910107d63b32612ca9917d22b0c5ef8bcf166a2fb428c834926e92c768ec902d05123dca478c4d30d2520c68fc886914a5134e2fc88f1187e283c016937f09a62c746228be31289134e4188a0f09a6294e5f1854b2155134e269868b0d1a16ac08892890e4e06c40168013014e28d63198a5289a717e44788c3f141e19dc9bf84d31ede2e745d08a3520ea440c7f98c511e81134e41888f1141e30942694c518c061f1a269cc51173a2e845c98b8f17320c0c26990aa98a3152c13e4c2582221c9c2fb85af14fd23c647885f8938730fc99748f1987e283c01688f10b564c64a91868d262217142e383972452502c4e18be313423112478ca0f11e230945f194a3171930968fc802d1062283c9218c25173a2e8455884dd1de123c661f802d18a2044439385f70b5e1f742639209245223c2628c831141e2f1c622cb9d17422e6455884d31de1294e2328a529063077c4184c3f835e4d9234ecba30d3a2e5a55acab5158530f62e389b6941f283c12e4bc78a961e72507c5f9010217246c9814503aa077c98c8bc712e25e5c61e8a0f184a219261ec081262216bc90495e69877299c5fe4c2591ea2ddc1b34c1d87fa1b5a5e3cbc72155305e22080b7177530567f78ec9046a429a604c3970b252f9e49182fa97cb58fc1e195e90b9e0bea4dccdfd051226e25ecc67301720ae25ebd4ef08412f5614f85490de92f36007882a822f045c90f46cf9da63a441448e5c8d930594064456d8d9e)) (q (ReplayFast.packedGroup 6 0x5ce04c8173167134ae52c84c89a533e641f58e7a9a4b579ca7f8f149a43348476d83e31dad34861f883e5222925b61b7896d14a1292e2fc8b269023292c4084d1d8bf25e3417b90bc9a1f0bd417c85d12679341e0fb965d1251129625296109a0344b48ad914b1f52045606c8114894b5a342524b8980ee01c4091813b03ba34040e289292db603bc3c3819c8573321c15c8bd92da925b60f9906112d92996532834b06922e22681c9871ff2165c7fb4cd39da20f7486d425b8c06096a394d4bd25b609cc39484fe813f167c04f4c75af1a5c9c5c64c61af1a3182622d78d188931868e991df1fa223ac817415f83ba00b406680af088d056e0af815a988b45a48c0901105423d725e5c65b27252e6e51984e694df29bc5ce4b5f97362e742868ba296bb43145e590ea885f10bc7f5859d21992b5eb6f8ff6803750ac00d4a1f943e372a564c20d279d292e5ae8a4a8e8f2d7c3a340c795ae2b2c56880c71591120624c848121f930b65fe8d1918092b569718b6886172b245688acb15ae0c2c56a4c2ba04630125f9cc21204630d25e5c4951f212f0e79e90df1f2234748764b7ba1de3fbc11b90a696f3191c6704b73a246446c1f1911c8e2f1c5c6694b5b9a0e43b247cd0f7090e442a225c647054d09e615488f8847708ec78b82371d410826225804e8387070c63082091969096e13c825a891b132c24641fd8b3a07f25aac355289928ce5098a328c2b18545bc480183ee200248cc1f51231260e009802d13051f963f887e496235a24b0549b38f0e26ca52bc1dd14ad278e3ac89e2819f033c7774a3f97962f0a32bcb73147e2dea32ac6550cae229a4a8cb551ebd070e0e18c98829731d40a5404f9622013c4a84b55a10e09ec80a444f985a3dc4568844f185525d619e8b5a8897112c28e844c889725d4622845712ea112c622404f88ae013a524ce8f1d2d07ee01a81fa943b2fcc0cd8bf693eb255c0c9417382e62d5213fc75b0e9e27d429a409984fe287404c42f785ee31b45248bfc9877597c5c34b79855a5a225b6c30f1f912c6e106963e84ff3ca47f1827f20192bc6492922294b31e1c61d4305860e0c1457849a781ce0b3a1f7c3ef14b107060e0879b101d0fbe1f683ef1dd51f063e080c48feb203c21e866f07911f3ea7990e88ac7340c24e84831f890e9e20e8ce0854f2c6c67082771a1e106420e82a7026a04ec2b187cf160a1fd41d348f780aa0e9a3e0d16d22e21bf48b942a799c2107420c8d0f163609dc2fc87cf054e06943b9cb0519665d245b842a784ee2c6c6708419083a1dcc2d98d0f0c9e0a3c5bc85f90f9e0dac18a93bf0f82137c415801108e62b84bc682a7085223dc87247c199c2106420e864f0ee60dac13b8b1b0b66343c5bc83130f9e049c31d80130f822c146598cbb134e0b245b64b798ee60a3c3278ce1083a10646878b1b002616cca8893ef2f3a15943e0831306d6043c6908b79269e4c9c4d3839696f32c145bc4d219966203cb50893c96f343ac877887f87e63b223b9c64f19c2107458d8195057a1dcc49b8b7908aa2d4a3b9caa1154510b643f842d220a127487f46dba4121dcc36d4d0f963633842d982771a42106420e83b5049e4f7cb6785c70876343a599cb3321d9348658d8ce10832107412182771a1f2b843e74243848a090c18792251982343a5bccf9121e643b4689849d16f132ce91296151965347614090e88f9f3e448768b330f9d345e4c9893d101d3456b1b818e9a2743cc39c90ec9a1f10ec21e80592d79242e6d5890a9a1b343401980391e5134367be80351e390a9e7c3906f1e5a41cc140907682e705cc1534d099a06470c2458fc69a0f3b3c05f8f429a0b43dc7cb848b2215340e7e591c5090a4732005ccf500152c6eae98ce0835306a458d400b9d923fbc86a90ed2126437c79e90e9006201240054cf5a1e643b424190e899c33384b138cf4997732ec1894d0186fe0c4a437c18502fe014a1c5c38b10de40842cc901c99ff264c2204cf599c233ae09d8a1099d312248624cb199d22bac2298cb099d311542288ae896bf0df4167414b8296409a4dec029132626f2508ca1121d62d7c862498dabc22632673cca72a85338667093e099c7171c9ef4ce18b565da2653caed194d085e10b80b501720f1266fc20f08f1329e653979b0aea593a66dc51f28153366043805b0175155e2d5855682e705c40b98f1c999b1d243aa826680c7018c01442b1902e0ac258dcb0f164a144458d4ccb994e5852664d297056d022e0c992dd0115331686390d10906432a661c8d7090a5d92660c24f061e550a65ecf7f02da3caa65dc923033932ce21e843b016e3c4a654c4b308e9329e576979b0eee5d9c1584bc1840a08746de8bc0994b3fbc87782391d912f065e092a09943205c9114c9d9fea441c11c8ece992b4b343cb8c5099274b1ca3546dbac2a0874b8d805908850ad636d82b52a1119d633a829e932702cc4c945bf927a16fa011c789004505763c3815c974f250409f444b88962a920cec19d062516fe1de85be8cb3196c32c8ba69903196c9ec4187830e06040e24675863a19d263ccaf7162a0d345534c75a38e472c24c9194984b05b47bc438b90de169c2ce91a886130c241c54b19a47646e20e1c1c3193d0c261848b190932309258cc30916324692630c50b0a2e32ba27dc1d509f5) (q (ReplayFast.packedGroup 6 0xd40ff41f583ea1f6423344eb820604040fa802912ae2c72233c27304e2205c29e44078c0e13ac2338861080d12de29b819488ff004400c807887ff014405d4239a1323af411c8fe4850b396c524828514990fe629b877087d70d7c14d434f9a423b6488c83eb22250c0e1818c4716910c0e7d88f5902de45d216fca6519da0d3c5b3429d8b663382105c5631a1107c65308c2683bb334c1ed89e683af12dc4a340cd8e721fdc88840bda2121cdc88540af9a523e3a056ca6b185102a62cf8597221d027e2cb81f080ef16ec10540058fc20012038c927028101ae0bf82de800b00b404f80cb00e201ac00281dd00ee04c408e8101053a293c342817f0b0a15f4af08169076a4ef203bc0cb015a0ed42ba8077000a15f449688f3034a15dc03895d10606077401680bd019a4f7454790611b5202a40b4865d08fe1fc45c640ad8196075c002960303ba58b4066806b00e223ec0658077060607740a080af015a01c4002802d2e32585cad28a3724120fe42ba857f162241841ae865118e9075e065807100ee0c0c0ee80cd2c5a580c0a0800503ae5c641fcc0af015a569451b91b109662a1436f4303800a032c09d974f025e01dc03881dd019a580c05480ad135a0fe41da841d0aea15dc41d847f06060ffa23fc1d727e10fe667580ca85eb136c062429d83162a2c0c3415f8f121e443b540058fc20014016809f87f2032a002c0cb00ee001404f802d0d8a53b4525415b9d5642aa089c47f19ad03b617a8b3727210016065815f053a0014091865f02b6044c03b807100d6027c9a380ed277a524c1da95d10aee28ec1b382f7188903b614e80050246197c0ad80ad00ee027c37c922525b603b462f82b882bf032c08981dd019a01dc038806b013e00b450883b5060615d425293d502be15a41ffc865260e2e320afc1dd0626156461991008227032c36280712ba20ed42bb81dd254e214c03b857527aa16d42be857904ee048c097806b013e00b41898559022606dc0ad8931170e0ffc6304113819601dc0ee86c5254e01c41da857527aa027cae8857710a616d42be8277025e19fc05489291202044c5c4815f1215214eae280a913bd1be6b0b85750df119ae26d866a8df35694b0b91b10afe16044988c508dcb06dc46e979e8d8b027c508446d8b465cc4ab243ff833a1c343c396da87f301dc2fc43d190fa2e5a1e5c8f5121a0a32173c5490791074e6c794b50795039e670829a8183074c5c8409f83ba4a9c3f0809f03ba58b4b0180cb26e627cc01685f90182137c4c680e7005a0b12073c1dd076a41842ba933c818300b44f985f9019658b49b984e101ce418204fc1dd2c5a580caf0809f13e600b406082c58bf25c62060c09f03ba0334065813113e600b4ad296c90966137c1ff8d2d25c5027e060802d13e617e416281dd019a02a4065813100e258b49b98277017a53b41da95d10aea15dc2bc857d2d8a277cb6489010cba343c37c84df0b06152c23885252f1a227c7d48f5322b6027c8a940c1805a27cc2fc82c503ba033405480cb026201c49b986c50dca0b9c0f981f7130a03041e895eb24060b6c82e42e7858a27cc0658131005a077406686c526e601c405486e505ce58b41fc846d275e505c429802d0bf2077468782c71a0e29cc4764853805a0b144f99373019601c409881dd019a02a437286c505ce11b49d785f90a96480a236c2c507f200b44f980cb03ba033409886c5015258b49b984e101ce34bc429846d2e722f743c38d650a95214e709864f14321082173c02d0bf209dc173919710b640a2372c3b52ba20a6c2bb89df06762ee45958baf174a5e345e546c58bf25694b6484b31f2243bc2ba90e905ce0ed4674458b8d8a2ef22c1c5f905ce06ec85742c5819604ec03b802d0bf20b141cd8583094a2fbc8574583819601dc2c580ad015200b42fc858324de3fdc7a2940320f1162e16280cb02760e6c01680770bf201c403581dd0dca37c4411938910a607d42c5972690a729445108a2b21791b9606580770b0700b4bc642e79a4631c2162c02d019601dc2fc8125027613840738d2f058a129459891e12c4a1e246d482e720c22cfc5d08b29173a2e3c5d181cd0dca3c7a173c2e7186a114461b40e780ee01c40ee81f301ce02b4494819929c6472468740e780ee53940f9806b1272039c11192090b02174449884c881cf01dca7281f303ba490c16180e714ae262a162c0cb09c200b403b85f9026204ec0389061058a4784b1287891b52160c05783ff06065c64b6484b31a6e4b8a2c1c0cb02760b1442991e1005a01dc2fc807100d625b2162c02d019601dc2fc813b20c213840988071058a02b405783ff06065c64b6484b30aea4b8c8d880af12522c8436b4303aba220ac7b785772d110b1601680cb00ee17e409d906117be260c0608981058a25dc4c283030b052f7e065802d00ee01c40358a5106ce34725eecfa1224e122489f493183ba24e44984b31805a129469784cd215d0b0e161924293bb277412a43ff97b62f4c5ef8b3117ba07341ff42e7972e0b9c61a4b45af22302a59fcb3f0a32145c5a24b3f989a147459f4c11975e4c145db49b393660a7a5fac28b1d2d291e1028dbd1f924bf41fa423b8476291a59ed4a5167a310a173cbf518220b9c61c4d2fac7e1382696c5752ef1308661a97131841311601680bd1889) (ReplayFast.packedGroup 6 0x1a2c2f680c701221fdc2d5818b0ece0f3427082e10a710f3632380c70ece0244005818b02660e6c1b842e18dd6252a0d3cd870912378a048c0c7083a27fc3ef80c708361a2c346802d0026024440781c1036e06f449d899281231f7c3218647018e107428485ed0d161a3430f80910a4a508c170846507fa4b8c1e692ab034d0f36a00891085c30dec1be8dcd1ade284c1b68b3905c20f341f28d4d2c2e374a170cd9502da3812048c02d00161a3434580c70c8e190c3ef80910c6616ac00b85ed005a004c985806f09c21bac1708273067a0da41468aa1158d0246009809112aa00a2048d2e10836138404884ac839b53a458081f90a061114229850d039a2a92281c50308922aac28a90e308564362281cb6f160614545ad40c78016031c00b802d0026007c007868b137a4b843ef8a030d1a140c23291471406140c31985ab0d161a34005802d0026257427045038c86191c1be837b067a0da46e540c7942e280c2f685ab0d161a34005802d002618cc32187df09c2147c063800d077e20ac20f8e130c2e140a50cd0cb03d23fd2286c7150a1a290a3bac7750892114c6464a178c8618cc3238a030bda16ac345868d001600b400984e11766147c170930b067a0da40e190ba941706dc0d7818e818f191c0168013018e282c49381949417031c01680130bda16ac501868b0d1a002c270930b03aa249c28f818f05c206e448d836893ff01d402240c7818e00b400985ed0b56280c345868d00161384985851f05c227fa063c02d002617b42d5859314061a2c346800b018e1c94270851f0a0711ac44d8502818f00b400985ed0b56280c005868b0d1a138428f82e104e6190c3468a0300164c2c265861f005a0a3459c8b3d018e2d6c09882bc94071a349d9499197fa1ba461545e78b56179a4bec3770fbd15360de82f913210ae66438bd92f020ae228dc54d2eb1141628d8bbe819b00a406487d51e1e141205ec97d019a02f239bc737216127ce2628c5f0f0e4caa4f4c891025e08a24f3cdbd040a04c4a94813314e126ce67f81da8e333fd47a1828922110afe38c82bf18b126b610a8a92931b16c43f78ccc8f3716acb4785f08e2f5b642d686af122d0d163cd87890f2a1a2c4f4401b803611d219ec3451912302c19e8c7a868b1cc463b8345069631b21cec7170739261623f82d2930701fca8d4957800a004c1b089488f5b001461f808707fd1eae10b94928e5710ec30a843c8e5315dca7746d9a00e19f47ff465f8f0e0bac3a344c18d3e356a20ac45308290e363d68307071910563d584dd00d2506a0a7d24f100e1f5c3ff8859006a180403f840527d202742718e18829706bc0de887c8017191c345868d12ae053c2f685ab098224641fe837708ca052c1228db1082a092432f841d08325ea4a5e81c722c61c34395800a8cbf1a2c3468957029e17b42d584c11232119420a814b048a1b640e3865e8db3106c4cb808f0e524f3c0ed465f882a260a260c4c12f5210540a7814b049217b4113868b005a05ec53f84190cbe071c21d44c1882a053c0a582490bda1a2c20d841d038e579a20ac14f12ae1a3434585ab005a004c51a87de8297191c43d814b029e255c346868b0b5600b400987df0c66119420a8b830db2130220ac68b029e052c2f681c7082a10744c1c241142d197ea7489451de21ec432f4981801e32da395c02d160246ac1ec8ecc882b052c20f94e92ba6050a0a5c14f0bda255c346868b0b5600b4009860f0b2611940a592db132e023c395895d042e524c20d87290829052e2d5814f12ae1a2c346802d002617b4307859308ca0ff420c822708360c240a58c5102f5052e4a28acf186a114c0a54977835e06f40a0414f829e1a343458e4b079d05ee43d870c829f05ec0a7496d8d1a280a0a7c647005a53a4721896d1de20ebc2d585d7012e0bfc4bb93112e8a106455e8abf1586458c35a87ab029e2ae24bbc02d1c8616ac009979719b525b601685ab002618cc7218cdb0e19255e34681b10c56379c3238a3310c91b662e381c714161b6211ac23501fd254e248817101f1251e2fc931114e124e62d38031046a0802498c00518e524b602a807892531254abe923101f102360468822921b1e1c3de819c921716b4476934291f7065c14f48f982be272a336c7870cd923ce1b284b691db1d5c3a583fd1811237e68a81948f9315fc2bb93f30f9123764fe818e8be730045718c57192e326c2f98c6e83af075c0e24481998a120447c48d9828a5282233c0352a7e119a463c03500623972363c5a70d8e080244fd51928c655da443cac700d22e3215ec28d057a2ce2282c4c709861e1c3c785050a7d21f601f814090c34b9c184485d840a36f4bbf83f484b30744906402784b2009a429c11d08f120ee40888a0860706541818b388fef1d844e347ef8f6a16b43a486310d16217460446d38b5a0a7c4a986d28fc34f3cb8b4705829a4e2a0d0c70511be221c42081a08ed71a8406b88c68e731b543a689b2840f2fc41038b8c895312a49b695848e0f1c1c66346f9ae1e236236fc8d926ae2072362c28f2b951a1624f81e88cbf1fbc813465da256216c801459fa1423f9c85690b30932216a2cbc78914bd15f63da82a30ed501e600280788ac704bc53f414f89aa1b8c1dc814e8ab30a7c175854281d34b9c97680e902810906120870c88cf)))) (q (q (ReplayFast.packedGroup 6 0x3694233846d069a29aa01bc38106fa552c6eb8dcd04ee08a46b7803700fe095c0b3809d0fae201c6e689e907c9095e12b8dcb045236f46e3942d168e3712114c22904af2de414d422984ee08a42cf8d6e84530e041be954b1bae37346b78da5045216a4233407d80fa095c1cf81b1037235bc50f818d05221aa203ec25f04ae0e7c6e6837d06f627a450f82911be2372c6d28d6f1bea25f42d485c12a2e01f440387d7288a059c47784551bb9097e4ae80f313d2187c1cf825720f637346d2825f1add257630f8257073e06c40dc82931ade41ec449c18d0d532ce42cfc8931b0d12b6037807500510e7e1cf8df11b0e37346d28a332ca255eca9a8dfb034e55646f643e58b8236921cfcdcd037e06c41c08d6f006e369451989e90b5207fc40387d7073e37d42568dbf2a2e1aa40e48dcd0b3e0f941f08d4d0262379a2cfcdf1070206c40df839f1bea12b46df8d6f1b9a36942d489e9006e28cc0ff88070fae1aa40b3897d285a371419d837d06f60dac4b1895d19c21d8c2cf439f9b9a36942d489e91ade00dc51981ff100622cc079837d07020dec12f8dbf2a96375c23394f12c09097e2d4803703fe201c42a839f100622cc3eb87ff102a545c12f86a892fb279c005496386fa0dec6b447f38c0611b212fc1c92492097c96886a92aee14743d18d770fe653324aecdbd05b60dfc1c0837b18a6318c37c8c68822f172408b49558966557221ec993087925467a380bf21e1252e52c8a809277001455947ed8fda03e2499d3f31975230646090f2925b24b40b8816f1eb924b6612917a92371a8499f4911925e24cc246849b23b523fe6e684951bcd23f620e81951cfa2ce2449c16d1b95217e20e819483cb217c44981e51dd9224e14382891cc5217e72c8bf51d491fde71d82fc8d030fc4340461d8ef217bc476861c8fd732cc58247df808224b23c6c3b50aea54ea3b7c593121215043b747818032004403c46a38d621a8a12dc5a304b500ae3c2802a8e0b201c01c87ea8a27144c3824779812223f22b3c7b70acd197e3dd922c84f31e5432f405980b209e214ec64105390876111858103e615d4578821c845f27ec11744f989f22702396c5b518391bae5548f6e8daf156c725468b8b0a2fa2322c66711fd18ae3da878c838f171c0e3461d828e2b1230cc0051561185e2c9840f0c39160e0a2942a8acf1c84b78455b8d2e141e048869486a716f4138417d828e07544fa405f80be05f434941dd83ba3bfa0e6cd59268505f69e4805f0f7a1a54332926328ea05f42fb85af052a0d4c210417d80be4f243de81cd02fa498c1e943ff90ae209c4048fe52136567c79841cd818a3e145fc802d158e4f245c681df110e22d460295f1243e081c7538781299105f66ac87bd005a004c2d789c282f71ec40bd90ea81570ffc055405f8c8e51d450393c90a0e0dec4b68751001604cc98c805f06de4ac42968ef280bf4f240be94750a0e0dec4b687510b564c440058781250a132c3de805f1c96187c19d802d240a1cb4b96841d08324ecc8b181cc8a0f017ca12417d80be281c9e482ff0f7a3e1401686970016392c3c0972d0bae10749d980c515662eacb748bb680bf1a2c02f856926d21e0420e93e080bf191c332855b2792199c33487910c86281ca3a87bd03be159c15e8419083a05f48768b5f0cf212b4093805f0a0e43aa2b3c02d0d69156e2ad878114224f247c28779211e156c3c09307005a2624560455b8f7a3e149e497490ef21a5a28fd2db13023642286c4b9042d140e7f784c583d24312261d76f04a912b6308828f1126288a232c64501221a2ca91931912da1724391891f0c3111162e3809126310f4e59684208667131426185cf078d0c6e0ea899c8383070433793ef101d09fe300958f10be216422a9244838309fc337880f037a06bc0db843b077a0c6c0e0833307a60eec01f83fd89c205021e6c29b14b60a52199c66f087604ec2e38575076a284213fc575076a10842ba83b5083e15d4337843b101e0ed413f8b79035e4e242e383330ab616042ba86d1164d0cce2c0866f08760ef4aed84710aea203c0d793890da215fc2e981bd0b0a0c6c1da827f16f22f9c32385c7250618ac09883331a2e01d497185828667093423f427f8aea0ed4337843b0b8e2844337843b101e489419981af0b9e171c0e0827f079a1eec14f868f0ace1d3c36a81a5027650944088371210a2544aa98b72879b09fc337843b244a0ccc2e7857f0aea3dbc554865084ff19bc40781bd08760ef42e385d3063616142c0857f0aea04ec0988be70dae09fc1e6866f08760f4e2e985c704990f3623f84a514824b9c680427f8b0215d4337843b101e06bc0de857f0ba6161409d8be70b8e07043dd868f0ace09fc299942510220dc43748b72866719bc2bf89972d12203a198d00707ae3ff217bc04100f10b86005934e857b1a5c33386a4818f065415e4091801602440638dbd040a27b2063c68b0d1a25f43ef868b0d1a031c0058091083a17b42d5802d0026161c20d83cd05c2071c270930b13da04cc0988a0507a60bdc4b1833106660604950822504c614c440842f787fa19140d282f687fb04b419e82b50522060402e84ea85c31a2c3468465018e002c04887f70bda16ac01680130dd6246c17084df0a725ce40888101020604b40c08ab6879b00b4009800b0d1a) (ReplayFast.packedGroup 6 0x3da067c151044e4184815817103ce15d408381d3062606746c787951992033a083c1e70af2089cba49061020e0014131830d1309098e091813506260bac1318875006e0a7c3a586d484c700dc1568c3a83cf00dc083815120c2089c002801303ce1ac4919892528661d5c3a589ab0625079e0a89061044e0014009893303a74f3c002805f25560a0a0b8c005002616d49f986d5290a50cc65d410782a25d24830813b260e098454f8491207a05c4306810713aa10bcb0387ed10ad041eba4822720c204d40028013008216d423f8915020e1e543c486b1073206720a8c2272e92418409d9307000a0a2c0a893cf04c611fcada92b7153e074c02089311582423a0e9c2272e924184091902b019e015c0e981e70625054695b803705160a3c83082272e92001403981232056004c0a88d6d13be24041898cbb0b6a1fdc0674151851618341308a9f02de5d24830828f04ee09fc0918135025e1d641ad89652a965c0c34881510e8643920a8c22702a10a2e01b90612e9201cc14593f304e10a2e9f986d5006e089cba4800520c201cc1398321279e04d4091828b00a240ac0098357062632ec0e982b78b6a033a145c0370f3e0adc48341e7ae92017c830813b000a14240f38283960a423a13fc2612e92418409d930709224adc54f4261ae9241840978a751f31097e1ba96ba84af017c1894001862e168c39d860306a220f441f8815100a09840008202846313ec6e44219a926265c39541e58cce524c60b41c789323e720a6d65915a5025601b835280070014a0381e10026097c6358003162a112410c8cf880070a2c13f825f10f6137c26587bb280e069400280030cd20794224855b05ad000e0f0825f18d61494002801300062c34224821919e1000e145827f03c2097c635850910f6137c3dd9407034a00141718873000605343d38094829b001412f87bb10f6137c0f08c6b0a1209fc14582e3034a501c439800300260864193409583921c540a69435115a509c4b4884b108a025442088cd089208c42ff40038e2a095c0018b1315b62c2c5678af70f421b8c0e59435115a509c42588430506187c420928f115217fca27865307f62bfc0e3868e85c709fc12b828b03c2097c635850910f6137c33b8005000609dc323865f1aa6194c1b98b1315ee072c17143738006072419382e3089233da193c44919a90b8e3d08715069a50d4a13884b1086211442088a9119a17fcb8586e30dc2166c52e873c85af2c4c5858abb15ee31e437185e914790ae633381c7838e458a145c1e104be31ac0028013034a2a9c224821916d509fe02f825faea208a212bc37306f2316a118d29f04fd08a60028ae283cb1eec334855b2be221ec26f84cb034a00140f28b6b19de2f4c67b8cd515fe072437185e90719079601b92c303c231ac292887b09be1eeca0381a5000a524c9128c870d920ae420d931d0bba30f41938bb115c6300403481e48433199c3dd922d2566156c90586d7083635645c241bf9ede43c479e8fef20e203f601a85a3113d019e79e8f9121da05bc2d3822910ae581c86281bf21e216cc20c90df17860e8c03f806701a6035c84986bb0e8609dc9a9867912320c842c882d70ce2086448f4067807207ac91380fd2ade1f9c03387d2837f1cd40df422b9fde3e4435f95d1083a3cf420c800d001e00448768b3321be2f0c03f822910ce08ac2b8869b080a138c23b422b91a2169c35f803903d61b3468990b7045617f43049071051e09cc18a8321104e424a115c03710ce0e8c3fe8403080a16dc21484e3078e11dc0d886b70d660b8c6c1422982de1fb20dfc5a70d7e493c9f488050ae2180445d86cd21be105c59941b999d64f820d8d0ef0b7243520d3c5a30b3a44320c6c2270aaa418209ec84f100a22ec37f849d0e6a15b204ec80511761302049d4ef0af2540a03ec0930f8500de09e8dfb006e53b4062809d00fa371c09e8dfb2a3e36f4102879706f608a204ec09d00fa371c0c6837f06f6544c189418d8bae01f409e8dfb006e0e041bd84cb071e1c240078a3311c221340c6833b070e1b549f98bfd0ec60f320c6ca331ade02741be81b103720e040c695570d5104f60df8de32a5636f40d3813d1bce01f46e382050f2e0dec09d8229849e06720dfcdbd1b4a069c6f8822d013a53ec6c341a79b4a02746c385a7034e06fc6e2952b1bc6036411441bf9b4a02746c381a70b4e035c0df8de30453122ca7c41bf9b7a04f46f3807d1b8e04ec6a680471b4a02746c381a70f5e1ffc01b85af0b4e00e41be8381105635bc519800d10d654046eb8dd32a960e843bd8dbe827b369404e8d870b4e125c09e8df1034e1ebc3828de32a5608ac6e241a7806e53a4448413d9b4a02746c380391b7a08b444b88050e0a22ec6f195332a56371204ec09d1be201f46e381331bce0fb46ee407d80fa37c404e82ff006e06fc0d894e902790276a94803680fb00dc04e951500f90276a09807d29da00da03ed5531bf500de6e680371b7a02746e382310bae08141bf8da5049a0f9c6f3807d0262361c07f8de32a56371416d8baa813b01f409780370bae01f45198da51b9a36f4116870b10b6361cb2881a711fe37ec696953a80fb00dc2eb8a28806f01f41cf8dcd06fa06c40dc83811b9636fcaa58dd7006e27dc1378df51ade17f42d0828b11260a2c1be837b13d2)) (q (ReplayFast.packedGroup 6 0x3dbc0ea88dc8cf70694002944b08ae0d7433a8697004e174629b8768804f187c3a8842f0ba2006c48f8bb715662ee45d680271749174650d85d104462d8c4ca4675a89600149528ac7034a301422980c517de3014a248bfc88af512c952867517de19d4a2583f90c3e001495281a517fa2b1c5c68c0524ea21244618643180e115cb9f4675a8960fe40ea81ad051a4cb4308854904e519c63218b048b133fbc7c887cf21e5155e6618b7d11ad1236ae9882b0cf6108a0e3c48d125e24440e38fce8a9b263c56b86ff11ca5c7213cc34b04f1045e2a69223022d13360bd8556846357243588dc904620d7436a41d789ea075a0f8c0910a690236044808c8147133441889b9143a07c403480a30b12303445a8c228cbb0f2421b82ec868331fc6378341193d17ae37f85eb1149189e9cd86268caf00e46d0460d800a004c40b82650c1918ae0028013020604740e9407183aa001400981bd00a202cc038461d800a004c03a806f03a518363ec81c48bff569c9f7833e8bc304440ea81d310fa4a222c8c55912bd0e0e29b939c86930e0c60c834912e9150e02e83968607525468f41518f6a12aa08cc5af280e54540a8817b02325e5c2fb85f926ee25c433285c50f6a150c143874d11ea1f8c181411982f605442d7940702321d943a5875711ea099c432922d0eda43aa0bdc763028e164208cc42302a25454a7485af280e106406585e10e9a0f943ac82eb245a1f74abf8119064605ea2f0d46511ea1de418185f10b8e1f8a0a8c64f0bc21ed414a829b06b605422f0c3e5053517062d193e703fd168668285a11f26120c7ce40a5814a03122dec7e51f2116e63db96231b3d16de2a494588b531dac11c45a19a0a121424e90fc8b3f3e7437f8f9881f303e47674037806e1dba066c0370199166e01b89568b2300dc4c64559806e1e0a2a9c03710dd023601b808c8a9300dc2de4547806e1ce22a2c03711f5150e01b88ec8a8300dc485453f806e1fba29ac03712d9149e01b86d28a3300dc2ac42e7806e0b9a275c03709d501ae01b806a89f700dc35544f9806e2772274c037134d139e01b8a7689a300dc33a4187806e061a267c03709f112be01b8a0e895700dc534449b806e18aa24ac0370e5905d601b8174892300dc5e2446d806e2702230c0371879062601b8188887300dc2a9442f806e240a202c03710710fee01b8a2c87eb00dc3af43e5806e278a1edc037136d0f5601b89c6878f00dc45e43bb806e208a1d6c03713b10e7e01b89c4873300dc4d24397806e25ba1c6c03713610e1e01b886880bb00dc02e4169806e05a2064c03701910e0601b854880e700dc039437f806e151a1bec0370a890dee01b854286f300dc2a04377806e14fa1b9c0370a690d8e01b852686c300dc2744353806e139a1a8c03709a10cfe01b84ae865b00dc2554267806e099a193c03707e90c7e01b83ba862f00dc1d642ed806e1b9a094c03702510bae01b839685c700dc1bb42d7806e0d8a156c03706c1014e01b8052853f00dc18f428b806e244a095c0370255037e01b80de850f00dc14f41c5806e0712141c7bb0a4a4eca0ebc03703ad09fe01b87b50e420e5a13cc88f08a62be213ac2cb0b25072632b94a505da118468d41c78936071a052cbb119362d345718c8b0f5207240524263837a5baa130c0370b7a09d210ecb9327322e72056ca2b0159080e5978c20815b2ce419f80ac8227044c32e41e78f7a156a0e9c03703aa20620b8c0370bda024401680130f6a0c7c30e4151806e16bc4158a69001e19a4b6e4135806e0e5c18e8252820f300460285190a162ce49078c0281f33b54247849d09323b3473d8ec32a5204cc7688ebf04ba095437f8ba081ef329ca1540ef8cfe087200dc0ef044e5d24830813b260e006c86680411262436c1ea908e80375d24830813b260e098424a80ef1fee006c56b957a81df5d24830813b260e0fb4847401b806e098430680332e92418409d93070036041c24b807301de03e409a828f1b220c5407b88271506275209ad74920c204ec98382610036041c24b95071fee44347d69098820f3fec5b2910e81f300dc306974920c201cc1308135025e40f40b680f9053623d459c94dd265a57ea07cc0f70c1a098481e816d00365d24830813b260e04bc4ea8f2f01f20f9c3f4910f1fee2a5440288a281ef2b34ba440ef8c1a006c13082272e92418409d9307020e40f4077815101ed03be01b800500e604d400980ef255e0cb40298029008206e20a8c16d024604d409d812f13e605449968b4f099e2d320a8c0370c2200140398d9104ea11fc167827905aa0c3435c870d10660a9a083c0372e92418403985e1064203dc1478d9081ef0984306803300365d24830813b260e340c08380f7221e43e493788ea81ef08b482680f72085041e7fb8ffb1fe203de37e8a908037006c113974920c204ec9838ff707ce0f6c7f58fed019f0104498401b806e006c0678151207a5d248308073045a03dc13b82872806443207bc151207a5d24a7682612e92418409d930713aa24a40b6860c803700dc0678151207a5d24002906100e6098409d93071faa412401c859d020e080c40392bb12a603dc54f80d301ae036481c90430d620b5413c86d5065e0cb400d8757053e20bc21c8cd8820f09dc1439403209503de1308fd500725d24830812f197a) (q (ReplayFast.packedGroup 6 0x1d740bf81850ea213444e483988163140c20c80b4810f009c00280130f6a021cb5795b0810f02444e8401581f2009c29b80b12896005433481350202040c3448ca1102e083c96d817d0c5606440488254802b02c4157853701f2009c0028013254a06940438771273a0cec1038aed0566488c10781bd002a132c5828cc71321081e01380f90a6e02c4043877125b604d40c8c17f0202040c40b8129084a54a412a40b183aa14dc002801302ae207c1ae826b040e06448f58926810f009c04382bb123e084405842bb8a6e03e40138023057605fc0808103102e04a41d68254857714dc07c8027026b07540c794d9036e187497e40b1855e075429b80f9004e0014009891f2446083c0db81bd016211e45f6819100ea1d74650837b120a1f6a043c1d50a6e03e40138611010e526c4fe818f02521d443ae8255026a4f7a157c1d50a6e03e401380050026043c6489621195a1bb4378854920b6081c31c8d90840f1c8c6ea415d8cd2156a07cc53702ba0b641ae8365040e03e49ce81d5031e06dc91192db08450576002815d05b20d9410381a5055e14dc2118b2d02990abe10382d906ba03e401382270e62059c2c492af0a6e0aea0a6c14d08a61154624420782ba0b641ae836501f2009c00281a502ce0abc103413fa9b2075409f818f036e1872157c7510eba1e5428c8767055e32c439742af8ece089c00987310b6610641d68cb1055e247405a420785b210bcb6782d902ba00141b2842f01f21d9c1ae8027044e069417d8167044e081a17dd741083e140c02784352e310576321815d05b2009c00280132d5e0bce1fa89d1139505c60b888f885b303e425b42bf82ce32c415dcfef21263e44599898723190abe599858921de43cc7f78f9124d6166401c876b2125081e20c851f03a732c405a415d8a6e416a07cc13301c20fe40c2835d067614dc9ce976301f2009c0028013254a069418781010206047c035812f102e264c1a9815d1ede54a44e58cc1089e502c6208990837f113c0df415d81c214dc21340f9978e19b207bc10303a50386ae981330ac502d633c90f31fde3cf486f85a708cd00d63218ce2804f512c013803501c202d400281a50a6e190c31b864923ea0d743ae87510202040c0de81af036e004c40b8993087205d4227904113de081a070c02701c202d401a944b023e04cc0c38c012ba62aba070c0b528964a945f792a5000a512c85980b5004e06940ea81010206038404b90ab0c560d4400b855300aa008c0ae90ad129e256c24783d081c3132c0988bfd158e23c460240b5a896009c07080f902fe02d407c835d004e00d4070944b010e263c08080f6810f021c6c840f781f20d7407b8027006a1d74257875102fe061407092a50206205c0ba930d0a9503e601a944b004e08e407c800500260a343088087179e5a2211cc157079503e60708027289602d609480b481ef03dc01a80e12896009c00292a5034a0cec1ae818502fe03e40e2810f0c161e443c480130a86152c4c78d9113ee005cb9493cf10a62c1404b808109962d5a07cc02702fe06143c887890f2a0384a2592a5037a1854136898f05f6152a070c0352896009c0028013254a069407087950f121e4407c835d030a05fc11c81bd0c2a09b408081030266264c1588945105a006c1898a8d17c509b615781748473009c10dc18500d503e607080f78a6e008a070c0052896009c01a81d501c218dc32492a5062603dc3ad949b051903de08181010026266c49185370e3a1c8c4848961043605f2070c035254a0c4c2178073800a004c4e44035a896009c01a83f906ba06140398f6f00d60404081811f102e2e6a039c02707f2062c01a812f28960014600888701f100d61fc944b254a1cc40b3835d00e62fbc7f390b321623ccc01a85a701fa419c96d90a51306038205ac3c7012d01ce013818b20b605fc0c2835d2896001400992a51ede1e742a5810f0cfe09b405a8478804f009c03987b50bf101ce0398537289619d422b876929b23dbc0ea85b680e7009c22b875d0ea20bac9a7802708ae1d4429a402788ae009c3ae86750f6a5e34937402780e6009c22b835d2896075408785b70a9236442e8407380e6009c33a845706ba06944b98ad70472554c4c7813b128a2f8c07b8a8c8473115c33a8f6f0ece29e44b982d91e32115c1ae833b254a06943988167175e2edc5d6881d108620dc15d82bf1c52246c24e8c1080e7009c16c867508ae0d74a258167003601cca048f6f12e62b5c53c876705e63c6464e849d12360974174823885e71554bc640738cea009c00d845706ba512c18c80730f1e0bbc17980c504ba0754076854d06ba15241548d9103121da2039d44b08ae0d7433a802700360c64398816707ea10bc14386eb29b2340c38c91ff13c21c7c13982f9093a01cc78c85a886330bc419682870dd6007ca3e42bfa13a3e247f290970b4e12743d79227100a0afc3e542bb86ba2eb419d82bb255e49cc9078bb4804f512c1c184570ece009c3c8867506ba1cc40b3867b0d1e0c641cb94091e3200644b98ad714f20b3c2cc849d0ed64192347c67508ae0d74a2592a5034a006c0ea818f02b258d4354467ba9b23fd47a1827b20ee07543cf43838706009e33a845706ba512c00281a50d2e009c33d87530e3e1a3a354cbaf176e2eb45da93ab17491a3e33a84572896) (ReplayFast.packedGroup 6 0x5dc213812102ea06dc0c3817082eb197c096802d002605d20bbc5ef012210245eb4175878e017405980b9124e089427081710586197421241718cbe48b43da853882cb0a6c14a87cd17c215240b2415faa52091c53f41518f8a48b2094c1b302a242440944151825214c436a41298daa5dc42f6802d002616b43da837d0a4e1abc70b97388247289c538410782a21b5204fd6d918ba360c2a0406b800a01aa041c3c707760112035c7631c061ac4035808305a901ae0358083802222ba035c7650d620b4c21180830b6a58dc04f806b2afe18ba04fc7650d620b4c2da87590e9a07dc3e4899a810f05bc7c840838b6a1ac43b287590e9a07dc043831d0105021e1ad83210b6a1d643a686b103ee021c17583810de2175448b893d00363dbc3989407089e3cf48788fef0fe641c2043c6b10b6a1d940fb80838b26104c211406b8d6207dc21386130b6a24f2013c4a5029a43ba00ad44b004e4a9404381d5002a020c035809f038a04a40a984b701621e7c7b78bef0eca056470081a502ce30040838c2d0aae048c26581188253020c25b80150eca020c0ea8087289604a47b793f311b904a600a876503aa020c035809f28961e1c0438795095607140a981591c0206940b3810702473e5c7fa90f7034e04a204fc1b729ba1d940c740838a6e512c013813f020604040ea8087002a06941188083013e064c0ac94e702464fcca4d412391ea041c091409f810e009ca258015000a004c95281a506761d643a680b102fe09b4329879f038a0ac417e8f6f13262fbc5c68bfd013e2b44537838517ed027e93a8843251e2b1c5f88bff287e2fe2041c103002a08c4a43944b004e04fc08081d5010e001400992a5034a1cc43c3878f0f2a51942558691067605fc0e280a1102e264c0ba835300363dbc1528619172e2e745c98b9f17162e545f7821d0dbe142c32c80831902520404f8430827f047c08e8121012d021e0ea80150ec61d84013944b254a06940ca91fb03264b740ac8155047257246c88bef010e35145fd4087a9ce1d8c3b0813313e6021a094c0d90cad048e7fa90f7221241dc85d825b212d009e00a80010b62065c00a80010ec61d840ca81290b621d243aa944b000a004c0d280270d5e04fc0918034827f4b34043cc41010d009e00a80010e921d5414383790ec61d842d880050026164c49a85cd004d04a600a80010ec61d84a2591fb23ea08e40ea81c4824714fc133411b823e11e2013c027049903e640d934a8183206c2fd40b5903622aa058c7590e9a0a1a043c10721fd01ae0d6876529b100ee035803b1fd501ae01e80391f1d00d60998176800314dc0ea944b002a00040ca93f3006a23747b740358a6e000409a813f027607540c78153002a06543a687591de6512c0d28e0127e6237401a800d008a16d42a2819702761d64b9c8ca71982461491683e4806b000429b819503aa005409a813f031e1d343ac830f05fe00d42a3889b0a8a12ac25c82b6806b001429b8001289606540ea8015026a3bcc0c781531c0204fc265833b05fe4a940d28035040622bc2ab40358996199c45787b10aae2fca000c53703aa005400280130202040c01a830f025e04cc9f98d2d0002165c035817f102e021c1938017049e16b4a878c952a2a3492043c001006a040c08081d50a6e165c03580050026264c0bf87890266249c787852f091a158a000d44b0202040c01a811f002a4fcc0398f6f026604bc29b823103aa06940b380870f0e1d640c9815929ce4b346208ff3217241d48819095000243fa043c4ab092a3c52039c1d50a9207d201ac03502fe00543ac81010a6e0754002801300e61e54255808704a901ce01a817f002a1d343ac81030a6e08c408081d5000a004c9c8828700e6021ea76837f0ab21092039c25509f216b43348d83124900d60818537002a05f403782550ef25dda013c24f024604bc445861d049d0056bb185370029008e0af866d02e1005603986430046001400a8073006a27dc0138227034a059c043841903a5021e0118005002a5d04039803513ee009c0d28cb1044e059c058407381f21dc482d835d00e6021c9579390810f416c0138023000a0054009939d0ee20bcc1ae833b241e16842f94073800a00540098027273a1dc482d82f306ba03e4039954f05a2360c1264073804600140098027273a1dc482d82f3034a089c15f403586ba0652011c03500461dc41ae8005002a021c0d2873102ce108c96d8b2d037d00d60118771030a05fc002802701f24e7482d8015006a01cc27c824b04aa172405a80b327b61524206844302360f2205ac02701f20054011877120b600d40028013124d01ce0098927016604a2027c8011195008e002801501f2009c009804f016a27dc011875d02fe06143a880c1049a09541cc805d063a00fc03983790c924f6c13a40c18046021c1d64035830a05fc2a9821309f1008e0118015016a27dc02780f9004e00140c8803503224f6c0604191a3ea1102060c013049a0954aa18c8700c204c44af9234816b005440f835d0c220754045404f800a00540438027044e06940b3804f103e0d74a01807b160a3fbc9a981fb1e79013e00a89f7000a4a9404380f9004e089c00981a502ce030405a824b049a04c4a748aaf009e02c2060c61f160a02c487990ed0132123c6038bf1180a03045fe40b58c6e))))) (q (q (q (ReplayFast.packedGroup 6 0xeaa091c02310f60bd4506410986d61c3c1b84107820e008c0af824b2a52158a083c1070046057c04885ed044e00b400982492a72090488190452156435c084860121c21564037803f1002257c84a880d21e9042633b91031fe6528caa2406b80d648ca083c02302be17bc0488227005a004c33b810722063fcca5195450bfa180430190e120ea023c084824b29de158a084c03f0c5a252c02b895e820f041c2f794ef01221082083c02302be024409187e1165a041c011815f0fc217bc04885ed005a004c04793010c3610fc4cb8c952da6199c0849529127d048e01185ef005a004c091861b19b5048e0488f6f020f0a5443240378e2e041a011c037004605d2058c8050ae21f2a055cf6f0f61008e01b8023012217b405587bb0cbe15742ad86630a4a108470f81692e5902ae2708037004617bc04885ed005a004c0558667245a0efc15187b5016204cc09c80bb0a72048c205840d008a164c4de828b086e533a091c037012202ac91687b509c202c436a813305fe0efc9e485090996458ca808ad48177199c204855f0966458a058c037012202ac91687b509c204440118a7102e24bc434192ff0a7102ae27080370bde02442f6802d002602ac18788d924860514161846b136a1c943118616815702c405584e102224f2401b8023012217b41138123048a04cc09c86d502fa064429c8139005a067c2c38663237e007c00c82d70176188c159419f833e5304117419f86c2055427b4191a792142401b84cb15a905f63ee802d0a5a05f42648263080a058c15a836b0eea29520bec4b32e59048e04880370fba4f2401185ef005a175c53881712f365ce4a96877513ca05f2058c03700460bfc09140ab805a1dd43988091044e19dc3f88fef0a9e43c201bc5ef006e2f340554037816200dc0118ecf006e02c42f78a3921da0f6486c40b1816254a401185ef0122089c33b8417105600349708191033e069c3f880bf07b23ce20d3c1a7017e437c2698fee834f3cec2698f20833f3b1c3008e5d0f8e3a420c8c0231e320244113867703221b3c0d38601033e3a6c3e38e64834f008c763419f8f3239643888e9c8323008c78c82270cee06447f68f3921a60a242d184f0832306441ec90de832318041ec8f3d0f8e3fba058c0230bde0244415800d25c2289201bc091005a004c28485ef0bda108c0e980371056003c0088b75081e0a0c2c9846b09c100de01b8091016207bc4a887350a12108c0e981a7093a00bc01680130d7e27441138677032207d4191856b116221dc0cf84e32b6e0a5461884491fdd07d60f780b11e7e02fc87441a783de02c4a94896a806f07bc05885090bde20ac00688c1006e069a0bbc03902ed07be01180911da619dc01181ef1cba54a404882270d9e3b542c681f51172118c73b41f58cee008c72e816f01221b3c24e858d0fa222da0f7c509071e00dc00681a7834e041a0dfc1bf03dd074e20680aa816302c42f7882b001a003c0e987870f7602ac970973883a7142405885ef1056003428381a78f2a1e24333918527665ce2058c5092a5217bc04885ed005a004c01b882b13a2003c00881a703a602c42118645276613820e9c5090bde02442f6802d00261eec21184e10392103c23585928163133c23683770e8212d427e40378bde20ac00885ed005a004caae87172a5a1abc25a87b5016200da0dfc505163e143c59241b3890612147ce41a78a1200b4a118ef3035106463d78803116605dc79f90fb051216320bbc7af100e4aec3ff887705ca067c28a923882a30b8c5ac40ab812248b43da87bd0cbe199ca948023099600b42eb80ab09c212cc8b184410812105c0db81af0d0626fc5b682ff03922d6c49b81a7150d02ae048922d0f6a1ef415195290046132c2f6802d0bae05440558aed052a3dbc5638191061e05dc19d8811066e0cf20bbc02d0cbe48b43de8ac702ee26420c8c24b148e07541b888111541054604881508157024491687b50f7a197ca9480230bde17b4113802d01564f3c564949327ae4894a5680612c72105c0c8820b0b7906460098197259e2fb426581c912562562055c0912a52008c2f785ed0bae48b43da87bd0cbe199c15187dd099600b4055842310c6157c28481af0a721a0c5b694dd05fe0cec0d981910fe230b20d9d22d0f7a197c01682770756064628480c5104a0644633838915d1069eb148ade8157265c980861b0155008ea7480228157240435e40238bde04a403a806f026e04940488023052a1524055855b0f76042412381a7279e0a5421384210c461024b698538834f17bc094807500de04dc092809100460a542a480ab0ab61eec08487dd2c3a188c1179738815700b400986670cd202aa0cbcadd08a62e620c8d62908a62b72011c0910fba091ca6a8022830b42847f390b30d0a3e2a0bbc177030a0e242248453183e197c61141858892114c617865f189505de2248453181e197c60940238bae02442658249025205dc011833b279200b4062818517fa2b1c1c48bf8830b53a49e480910252091c01681850eea4f3c1e94185834a16e41b84023a79200b401188f5018a2ff456386e91816306c39b909e82ef53a4098822702ed05f60628c6518fe58c464c4177a18a3fbc7c881e916ba127c09490f282e305c4a9485ef295a091c09141758122109a0b8c15f2a5217bca5680910bda) (ReplayFast.packedGroup 6 0x1ee017803121de011c7c88077096611d48498fef00f643cc599849f0d424314277841d082e410487887f10282437a03dc0390062255400888af2e75011e877803100723b2409980ff218a024c023407780723b24877804787be4352017c02f1f2201dc060804321de3fbc03d90a7008e22bc87940478b3a00c401c8ec912721bfc40288bb29d60f7c0239092818304cc1014077807200bc7c89529006201dcb96407b805e04cc7c840779ab2540a023cca921a900be01880391d9200bc02387e901f6035c8498bb124d64a141748c14808f201401880391d923fbc02390f30d5e048c2da8d4f21de0e3c2fc86d1002207dc13f8e00808f3fbc402803900621ebc65292850d3a13bcb964031a1d200e4764807b21e63fbc01880471f2255a40238f911fde01ec87980390f5e089c65292850d3a0452023c13321d201ec0b68047208243bc8798fef0d3e00e476490a701fe095449c90c5100a22ecab383df19ea435420b898a808f00e465290ef21e63fbc2d38ec9006207ac34f83a51bb616ec0238133214e24e437f85eb0ffe1b1c32a87a31016229c03b87130c420b74060416da1d201ec8799529218a121c06ec0390266305428140d184c63062043c0012eed01ee04390a721d200e47f78c1500f63e440b695290b5a4314a42909310521ffc06880dd05b60a94820416d81fe5454862407b80723b247f78087182a429c0d890e901e60364242807b21da16d409e90ef04aa3cf4427899f0ffe05b406890b707be1a8c86a909301ba105c16d898b2081021e874803902663e4406c813d21de021c7f78ca5133d06c60d88f912a2a048a101c0ff218906c687480d900723b2401780fb0fd2201409e90ef1a9e3fba09ec1f70b8e171469b94072e71048e01c973b04065cb201cc13b057253a415c94ed21e63fbc2d381311f2200e40f590a721de2dec42786ff100a22ec26090e9076a1e342d981b121e204f487684171e7a1fc486f814f024614942c796f321250ae60988f91218a0ae407fc3af01fe04c41d793e081ff2dec07f8f90810f3cf4079808702da43b495b90b6822b43a4879811521890aee2e3822e85730ae4094977685734314879813b1fde0ae40f185c905661fc4b2842b99fde431434290f281ff431487783e721d65cec07f8fef218a43bc1f390eb098a1224874953b2e3103fe7f790c51052201c42a80ff056f48fc87940ff9fde4314b8c80570ba6093403c801101fe255487442b588325c620dec00b037909be099800b04dd0ac600d87eb194909be09781bdaba63c52013c23316b60ac2010c6490c6e1d3c3b381470eb600844cd841b0a6214ac321864f000a06f48f3802704de138438689a084df0b0c4c5963e837b192431b874f0ece051c3ad802113361074298852b0c86193c00287610e620adc0de82c324860e045e882c9136a09bc15a41bd8e621d843b380050c9e190c29585310836107401081470c9218dc3a7875b13360adc4e4821305ce0ae415d866f0fea06f40fe82b5856a0a340a642bb960a13ec15a42b984325d2caa4824c856f2b2458d8c9111a62c1430a833f056b3cf487990c50a7643a2010c6430eb61d3c01082eb27bd00863b08021056a43ccaa990ee856b1d9c29897a7000a065c01042b38b5608ba010c75b0e9e00842d580f48043008420e90ab22861bbc1f6912c80431d6c3a78761083a480c7eb83812a7254ec25381311512008203ec07d27bd0ac61858ace855f3f9c85494fb21650a962d6828b8b9208ba143c7fb2595021e0438f3c84eb15fc2bb822e84db536497840f585d608ba03ec3c10bf100ce01980f500f909ae7a88f4d1eaa05dc7914267850e0c94196426386920d0a12dc2df145d092641d80c4848316ac12a423590e25832118d6a91595082e55a8305041508be2fb80010be1087e2d796d7117e17c210ec6c30875084618a803b16ee28244f091ff07fe0ec2105cac315f60c0457942078efe55b2102c0050025080e2e381f683ff001400985750afe26b20fec9b508b107de4288001272907d648f832f033907b60f6857c83df1a0ca948a7083db18f423293111ab21dda0e9c1ed2412074c5a141ed83da005438d41d38db60d5c0e98aed03db087c1c6832b1435074e30d89fd0652150a0d5c21f0035069e1d39368833f191c0c8c0010d2505f6102801a82eb06ac53e417188ea58fc935415f96aa1a2a0a0c601074616642dd81ed114e1ffc0fe41238c020e8c0ff85c10d821ffa08cc0430d62372429b8d8082270dc4063410b8002093a083c6110bb609ca048c0050026044494492cd0282015c075895e80f7429c7648f91218a08d4874403780020952011c0510885000609180231fe6008c09180372a523e5404880232792048c00080370bde0ed4083807b294619dc11394d1100622cc881898724964382083d529028601ec17f802d082e21ec1518ef124ba10b44ac407b82321b5201bc07b0246008c0168013044e3e5486481071e5e122401b90f4820f07a47f9407b804621ec0834001834a041c048815f0002075409193c90bda008c0168013044e560c085810d021e04441e4807b049204d4a51852d08e6044c59a86d51f0501ee0ea8167044e0114a5189a913b63a7c03d81fa82bf07540d281230bde008c048802d2a520ed4ac18565035a1cfc20b852d256e17fc15c94a30eea)) (q (ReplayFast.packedGroup 6 0x6342e99718818f106c0db89f1018d063600280a727aa0b249e28774814b041c09d812902620294002818d11ee08ac01080c5046e17a485742378b3e0c1c53d90cd221e441c7df923f256a3612115c015018a08ac01081852e8228642cf816f165506360028013139249b2052c00508fe04ec0178a9d014a4184b1f812902622b349738b40814b00bc54e968f027604a4098800501d611fc09b88f727aa063426f81a525ce085c97194930149063601b8aed017236442ec87aa820f00bc265813b00be0e6ca5f8d65000a1d7469c87872d1e03ac01b818d24da4f540838aec831b00141cd805f006e019497b9061279e2acc0628ba5031a2eda111c74705e2099a0c6c4531b2e485c12c402f827604dc01792830f7e56840028cb1003100be5668647000a0b140c68bb915661154017418d831a0edc09d80050a96031453384b115be137c1fb8c82831b2b34098813b1f1609dc09490b31fce5944850414788e63442094c1290daa1d843aa93b28253011c0948147000a006c5b88018825304a4016813b0446199c0c686b50031088e2d886432a5a08dc20d802d002618cc09d814715260494098812929da019426584e107aa34dc69587bd2c2e006c2ab8b51044508dea76950d083d088e5d48bc917b6007455d4147846e16c402a813b0446051ca3541bf837e115428d42378c9e16c402a813b28d6088e0f98581046e088a0a3c05502621d243aa8397063a1d8c0a387610b6204ec11b8919018d08de2c386b1140908aeb8e8f32844b1b648044203aa72321c53841e38efa32fa0d8c1d510b905ce0ca817282cb32cc00d414986d200541b3409b98aa5bb406240438396073c5514033806604cc02185630065020e14f83cc806f2c140184033807e078c01b82552eee00fc0f18005006e020c1cd8032810707a414a81b1007e078c125820d13ae040c12a85c9006e0a6c5b0976d0af2020c0a4809b25961bd41fa4149807e078c01b8005006732c4019408383c600fc12a81e9052a06c401b824b02062d8406282a9041a00142eb829b0676010c00880f3099604b40418121029205942b38a8719625c4c63f905f169506c60d8803f03c6095412585c9008600341018224836300fc0f1824b03d20044007870f059e2d6410681b083c7010c0f181e9007e010c008800d0bf235645388b592d26080e92194ff2e5907a601f804303d205b40f485ab007e00dc29441e98086078e01f93e08363161c480417996e250f435a416d8b56251a0a7cc8723e505065718c991a4e326a091cf0b002610f2033c81106e2019a08cd74109e64b8a08ac6690cce59d207fc7a70d5a25ea06ec01502ce27e434988e708324ec411991071e863fd485690e3046e1674233409d883a2de2049cb45180102468be900f05123d6a03bd0b9213e1c0c85e406780825744a7491ed0d2623d414d8c0680b722840624049813a1eba023c1290bf100f612d84dd1429008e02b80228073044404884c68063011c877803121d621fc01e90f329da00e2023c077007300e401e90f30b5a00c415d83ce807b00f40188a11008e089c01e90c51fde00cc7c88031079e171cb2882e10fe1011e01e80331f2200c487584970a0500f601890eb007a53a4a8390ee807b00c48758ec907e643bc2d7805a806700cc01e803121d643bca8390f2807b5454019803980622842019c03121d600cc874803908f6011a01cc03321d23fbc01890eb00ce429c01c90f30d3e169c38080930d963b24468803f000a53a440490c510520f3c1138c7280733fbc01990e9006243ac2d680392126012486284a9007901262d694ee80733fbc02490ed0232352401c90c4818316b4696822e809300c403b856300ee431401990e91fde5e943f88031001603042d68077218a3fbc02481e881833fbc03b90c5006643a401890eb21e61a7c03390a70e0205e204fc5c70565024e2d3870129ea24e203bc03129d23b242d790eb00b70f7401ec2bb21a900ce7f7803121d600cc876805b21e2019c853950f21e6123c38087350ada233c42a8047007a23a2033c12f2a5200c453f405b806243ac2d5805b025e53bc1f4405baa5200c42d5800500b501261138ee903c500ce01880330b561074002804900b7004c53f83cf00ae587458b823d0b22203a024c41d0062158a019c033008f54a48624033806643cc7f7803121d6124c01cc7f12af500ce2b794e6806300cc0189529005e00e4b964031808e00ca017c031006600bc01c809327c212ccad384f52a02016c1e34033806600e400c80310092093c2778076809300bc018841721be3fbc00c8001083a4d146c18f3d0fe243c40088e8b029d00ce7c88fef0032089c86280331052201c42a82b70032000401792b7028e027a019c0392e7500be01790f3024600bc87980310b6a55fa017d0ed005e3e4424e8fef0072019c764402f808e006401c8001005e43cc2d681330a5100bea9490c521da126406e401980723b24018802f00f6006486a80490742030407d90f301fe54a47c88b3304563cf468684171fde43c43f8959f21be07ac15087ff100e01fc019952e81ff00c403d803900325cb207dc1f7039a380413f85f8818300c4060802f00f60064008802501ca533c7c88275268a4314bb9849f21e61c5c2a040c1806201ec6ac847109c20a0c2fc40198966540400c8d5925cd) (q (ReplayFast.packedGroup 6 0x2463068549021e0e32044ccfb004d00d60ab8035004e0d640ea809b032500d60138dff02ae009c00e8101020606940ea80050026005436a80892ba20c7c0b6825d14c6024413489270b36017401a4091804e0d641484089804e0d6414980150daa009c0ab801d0202040c0d281d5000a004c1348927055a166c02e808114c600d68598d2f0a95009e00e8101020606940ea8005002604fc0138035002a02240ab853d0daa205c4c9809101263dbc2a480590f5a0ab42658081018a1c9c2c591fe81271b540498bef216502461aa94be8113009c00e813f0202040c0ea8089038a205c1a98f6f0202007409f80350122040c0ea8089038a205c00a8369017a03340c58353004e06940b3809d0daa024c600908122ba41548ab8f55201629bc28b80fc819b50c4936409d81220404081801d027e075404481c5102e00d400a8369017a4d447b18a408123007409f81d50202040c04481c5102e0d4c00a8035004e52fc19e909f1ede2fba044c03502fe52fc0ac817f0302005401a801d034a0cf40448bef04664482044c15902fe060400a8027034a070c0484035806a009c0c588f5002a04cc0d286d5011101ce02f8036806b00540998027003a04fc0808103034a075401a86d500e6205c095821b047205da039c01500e63dbc044c09310ca4412039cb5506a500d6039801d000a004c0808103027e07540d2803503520712039c0150daa19dc00280130202040c00e813f03aa069401a81c5102e04cc01380731ede528c2a48997019a1c32039c1010206007409f81d5034a00d40e28817002a04bc013816723ea0da4049910b1ff644447a482330b46231c9df8207132e41f201ac17f047200d2013c0e100e6009c00e8101020604fc0ea817f038a00140098993034a00dc0398027003a0404081813f03aa05fc0e28817002a0014009818b034a2f9436a809d178201742488999124e0224208841f01ee03744b9955315ad02760398027003a040400a8be503b202740c581a5000a004c0738171163203dc2a5863f152503de856898f0465039e4e7930d0386152c85640bd82fe062c00e81d51782057c273409d834a007403980270202040c09f81d502fe07140028013132618cc01b4073803a04fc08081030c2201ca013c0e1004d00d600a818102ae056419e8034804f07541c9828d003a2fbc00a909f067a324c04990b2803b0404081801d023e009c0c38817030204bc18780e703aa02741279783064d027600e81010206047c0138187102e04bc09980e7018e47ca04dc09d053500d636a8034804f0074013826f004e039c3494035812608cc8bf4027806a026c14d809b006a0074188811f025e040408181a503aa001400980150daa03dc05e8031089a264c095837502b21b9483d802681ef007408f8101020607540028013102e046c11b825e8137038400e4035800a004c0808103003a086c4c9881702fe062c08f812f0266039c0d281d5002a093c06381b100ba01642c09799124e4bb4044850101c21b5414a8f6f188208cc04991da803b0074a5f803501ce040408181d5031605fc2cd809b04aa1564ae984228137040408181d5006a05fc2cd818b0136156465b409b806a039c0ea809b04a100d6073803481e7321c08880f2803b0074073825481e70404081800500260184bcd899301ed026e944814e803b04c40d2800501ce005403780130c56047423c81010206264c00e814528561c3485586d50ff2031200ec0a1023a019407982430666116c00e90ab0136092c12c821109ba2c4c18192ee84b3347c6798b0f2cfa1124977424b89b6135c6858d3f16461124536409b99ca337200ecadd166a2e6404d84d704220074a55889d11023224bc885170945090e032870d2156065c56e8b99013600744414237800a004c66f40e781ce001400981010206264c0d28001006d039e07380010202040c09581d5078e166c1768461034a0014afa8036836b004c0d4c993006d039e00a81b7036a18740ab815502fe040c9a2800103aa001400981a9046e252418880e7067906a60d28005036e06d430e817f02b2060485d8aa1035108de081815902ae05fc0c08001268a0694bbb813309960014a5f834116fe208465881c30aa2226444482372f22442a11bccaf18f65a4422d84808457004c4d942118f661e92107c029041e24520ffc05f06e1035e06b977c83cb127c10841d183a210520ddc02d00be20c403489b882ef02f46054129890605da038c071187d046600081e48077161401d4115848632ca083c02d022903b618781fe818f330412a40a58d4e101a051c10f01d900ee2ba85be805f2b340638019014a0014075847f0262041c09d802f0252132c08c9209018a028c26f803b12fe54e2051d061006e2dc49e794030a9a028a08cc0192e31031e00c80a5000a11fc0988107027604a406384df0f764acc566803b0d4a11b2063c019014a04c4083813b02522b34270803b0966031c2a58af4818f06ec901403b80760e2c97181bb1f1642cc85790a9055e17a454840198bf200640f894e9026204a406384df0232000a063c019014a00140638b510ee9031e2fc8643005e006498c85c71ab216ac0838131000a03ac00981372806063410e80c7152d06360028774814b04ec2f380050026049409d80a50c6618fc5f388f7140a117c93d802f0032) (ReplayFast.packedGroup 6 0x5540a9808b008a018c04d97188117017c0ea8643012901ce321864703aa00e402f8095007201cc9f7805d011501ce02e83610016077202ec05f0072009c3238445015e239c319864303aa01cc053816900ba537405c96890cc20c4a057c0310c7e18cc0d28005036e055c4f58ccb00361ad4431841927c101ce0188445004e069401c80050b02174c00d86b5007601cc27092c880e716042e98445004e0694002803100361ad401d81d50072017427093ee80bb218c0e2841b29b1013e064865c804f017c01c804f03aa190c323809500ba059c1878073015e53740d68026815f49ac0ea86430c8e025402283692d960c8431f8633034a075400080050026063c20d8941174e13846958ca7018d025620e857b031d01ce0008227015e0e2c1a780d71109017602e804f8c86013c01887bb000200149f0810b0eea106408a404f8daa191c01c805f10220dc47c6815d00025cdc319841d009e04e4093809502e601cc47e8b3907e224b2039c28507e25cf2027c3ef0f8100e609981bc806f03143438b8c805717d410e402180be0082012cd830047027c5c240218042001401187b90c9e15a41889433061a077c80b803703a6006c0734023804200945bc8419000a15a401b821f000a0c4418680e10382008a012c021000a15a4b47802b06220c3401b802381ce2d440d5402191b601cc01c80210cce079a010c1df25061e1c1c98039004a03bc039802101d25a7c328860f0046572c5768a9d0566568c03a804f152e0feca9c964505d9013e4bb80b3009e5bd201cc0ef00e6573c0ef92830f0e1e2401c8101088206dc61f897703d20c7a080d53925820f6a077c10101de191c69b8a4a82030084077c05f2d1d01ce002856900e503a62d985ab1421008601280ef004203a412680552b46107c080840d03be5c1c1fd84372e310406bcd971881df009432683b481d30094a7494bf051e19343238d83004a091c3bb8005013e33f407785d70c7615a401081df19b6040407483088203315c3868140804b090498587bd09850086012802100be5a3c48782b3164d009632380250ad2106c002817512ee077c17680530fea00da015c00b0f3500962b4841b004a00ac2b48005025e0c4402f85f90562039a015c0210056062c96b402b8a7252fc02f81df06de2a7466880e501d20a5c94540258836193c5bc81e91bfe14e49508105269a0094072802a81fb001465840f78856100207ac1370a9212b2079ccb1006103be00084cc81cf05e401840dd89be406c3c3966a817b0004b0a811881771dd4018403d807a0a6c00a403d8c8e005617f802d000219dc05d800b11ea037400a87310f6a48b43d888651fe6440c0dd856b1d9a22e4a7488092afa432200ac0dd002a02ec00588f5007a219485c403d80160bfc01680310f6248b43de803d0179037643d80bb8bae02ec32180dd0af902ee09c8127017609d404a828d0002017c09d8015005a20444438ec0817b2ce450a84530461005607780150002356407388f5068a1a3405e89cd026653741b040e7a846039a077c1a5001623d4073d45505fe00b4071cbfd018a2b1c3258c048177039c05d800b01c5039e33480bb00161a543da82a30fba20cc0009493279e4f149bb929523de068a05dc0e70175038e47a80e281cf19a400087bd10da026c6dc40bb8cd2000405d88f5051a07c404d80bd03e902ee0008031005a02ec9bb869d292648a407187b1035e107463540bb8002175c06e81ed027619a4000972d0b8e027c3f092950dae5e6c03083c905461eec9e280bb23de14e421340e3805a00c43ee82a310661ec206ec5ad01ba038c3da80e70e9603d2073c0e70f6a165c25540e78f6a16b43a680f481c74d0c0008d5881bb037432186d481bb338420e80dd01c654547df80e70c9e00543b18a951671039e20c90e52a2a3e647a285b12a5a0a0487c40e383ee05ec69b40dda20e027c86c803129d20f6476740a38146538a066c3c3078a1604bd840bd8b8a0aca04ec0e3003a0412033c31100cd026e2d593108123538c11180a2811704ecb964089834a320a02ec0150da900d600d88f70371009e1ba84e8803b07540818027003a0d7ca2880352ba233846ff4035804e0fac00ec1d50206040400e80350136027402e81b7102e2484345838c80bb017404e802701360074080810303aa0a5414d817f06c602442cd405d8206574404d80f3004e022408081d5000a022c02e860d04ca0aac0ac822a80bb026c0138291003a07540bf805d01dd022e013809b011200740ea808b052205fc33f8bc081170a3c045409d8206027405e95d119c102f6013809b0202040c00280bd0026264c02c8294813b009c04d801d0202040c04e95d3105615d449080bd84360a6a04ec0270112158204dc027013a191c013809b0529027604d8027052a00140ea801d020602740bf831f02020694ae881b5038a0d8c1c3810d1a49027604d8291004d026e04480270202040c0ea809b0c1a09940bf815905364f3cae881da8137022404d8027051e027401a810303aa4d1400d80bd023e1ca413040bd804e02f439496d2817b00740d281d5002e1524275810f0222294a04ec0351c99026e0ea802701120a6c045c6110115022601a8027003a040408181d5000a0604044841d063e026c308860d04c2048408681111a49026e013818b0521)))) (q (q (ReplayFast.packedGroup 6 0x8e0568023029902b62d9882b001a574c1da8419002a050c26f86830fea2b82055c5b3002a1074ae983b504d9008e20c85b304ee1074011969f160a203cae98a0a804709dc00980ab160a2a742d98419004502ae13b841d0b665d7cb4f84190156072496a82088157574420e8015008208ec12a8b708117022c033808b005a02ec20c85b310c60ed400a86828117107400280f3159a02ac002803126d2065420c861f15c248940458aeb15be2a8c49b8ad9008639f432d86808117065430f8455197232145a9808b2bb61e9c1a68e7d195602fc6ba40ab802a00142d986c501e64da40d293b3076a0dac3c28338814b2dc40df8c9c813700140794007a9da001a042c70d170101fe1fa81890a7101f63c384b508d9018e00a807c809b094cbcd81dc8097075c23b40498b5e0a2a01dcb6106e1009e00e8134800f16cc1da841d083200ecae98f191d22001c76a85a70402201c013804b1d6a09ec024404b9e32169c10088070fae1ffc42c804d009609ec75d816f093a0a048c68eb919523ac2026ce891cf2021430484292ac6018c743404b88ce1e2c5ad816f1cf501267848e83093a2c22013d5d31d2200ec76a85a7083a10640138277051e39f42338ec6804f574c748803b000e3b5420e84190092018c0138ecf013639ea024c611000a10642d985cb0ca2501c07940079daa574c20e80071cf612747674007aba63c6474885a704021ffc42c803b083a1064003802700fe01247448e871d0a3a0427280f6809301fc1d185a70402201c95d87ff10b207ac00a80d501363b746b18f011e1a3c4421580d92472012405284030f86012c0b586f70df6181402680f881370a0476540279e123a0c0948f06800f574c748803b083a10642658ec7002a3b1403f845b1e32169c10088051176201c95d87ff10b2001c76e8d631d123c3406a842b080610042b886050c0e13b436588410dee1bec05a40079cf601fc78c85a70402201c44a87d725761ffc42c816f000e07ec8c680272de6138c20085230a421cccabc402784ee3b64013842b0432322a01dc5b329de574473a8e59002a398478c841d1cde00ec72b849d0832399c734800d0022026c73895011cca10acb67843b1915026e2d38201100a22ecab3869b25ce0f5c2598e648133005412a4087800a55d40a58440808f021c023408b839e072c55640478116011c00280130b5a07dc13a8d59128e170c2a08015084d02563ee8116811722bc09e801101f501ce2e48073045d020e430830901ca071a039c5ab0b9201cc03dc5af045d01ce039808b041a0174b868083194e5db42bc82d12f3648940478673190e091412381f300f6011410787d502864bf427780f080f701cc123808301165e6c9128673194e023c05c81f30066083c03d8a7e8117020c6438073048a091caa1805d01960a1c079408380e6091cb96407b825a037a039c5f900bb01742e482b308d2017400093110b5e00042aa914f2e59017601687b50002017400a922d0d2a19940fb9407018601cc2108613002e03ac970972c80e71ed434a86630fba498c916802d268a003c0418271015600c202ec6430f6a1a5433281f7280e1ed434a922d0002030c02e94e90f6a48b401680810d6a00c202ec02d14e2108407586128077395c7358e7502523962013ce5f1d6209ec749401580e600ec00a80012e32009c00a803b0002284409d805c80e70054013801d00e60754188807b0292055c4b3407b803a217a039c647007500ae30889972d12218a013c03b0c8e00ec3218027005620441b880150076000401890b507c642f2033c7bb083a4eca013c02700ce0052013c0270075018e25980cc8077001407980050076313ca039775007733842d99407083a4da422595cb2ba606949b48112806b160410a803a80570c4400ac015280e00aa00ac0150daa00d200ac063002a2a74015807b006201cc001407b802a34e404a4073a7665e74070878509be5d042d084191345018e00a9774806b00540158005034e0a9a00ac02b0c8e1eec9c78014805700c400280730056005409d8643006a106c07084190daa071c1d4403580e6018c015800500f61ad401a801480f7018c03986330c8600ac00286671966218c2e59425003620d403d808b012b10740dc408b835e06dc31f818f29de107a03dc371051901ce0318005160a2dc40b28063083206e2031c02b0bf2002c09d801480570a740028b790c8e10645828b71196600ac00d40398b5e0aea013c647002b190c039808b036e018c01388630072005429c4027811606dc01392ff0029009e0458419004e02540dc4039811606dc0138863002a025403d40158116018c02f816306da0054039808b02c2058c6c8805f00c60db401c92c90996009c30f800501360d1c35a80988137017c03180ad06da28c204ac2751ab207c4711801480f7022c01c92c9004e01ec002802700c601cc04581b710c61ad40e48c9c80e71eec9d9841d00e606e2045c07301161eec9d9841d0579022e0458073004e001404a8361194a006c0dc81990832458c58387b100b217a456b4095804e3c5420c801b13160772045c063004e017c0398039000a025426581390115025600293ef1e2a1064018887b10c61ad2045c23505fe06e420e8c6b129a0dc4550407380c6017c1b8801480c701740138647007200140098073036e) (q (ReplayFast.packedGroup 6 0x1662d1924f01624fa2022c03f034a026a01fc1a500b206440318537003a017c03382ff0a1200042968095007e0da40c181a500b2075412b86270cfe138405b80b9004248b45dd890d058e5bcc05594a1008a0ecc15d403f80620cec0d2801d06b2067c31384cb007e018402d8d1919690186bc88b68807f00fc0d2805b1a322fac0308d3f0bd2306a02dc08908a6016a01fc1a5007e029a04ac1a5012706340184001834a008400094e901821e046ac813b00c6142400e805f05fe46fc7c18093246a1c345b440938042000412b4067807a0082031c063034a016434940638002095c00e81d529b200040d280591ab2237c16085af084d008e056845100cd0056018801500c6024c02c80950046001c04e80c509be000c04f8455010e01fc04c806b11aa576c029409f812a008c26580070c3e32e46518b532bb65e44371851d069a32ac06d8572813b020c22a8c84812b001c00280308127069402c406387360162011c023000e018c04f8a4480cf114c0334059800e026a011ca11004600c2027c00708d100ce22480308023105c8b1400f800204c4a948133025a29c42e4800f1966199c08c80bd0172013c10192092b42356406f86f324860b54b1b8299072223d4049400f803a4a8400081312a5204cc53885c9025a025411095a10066003c0b181b7084256dc9bf400f800254a4098813314e2007409680952b4200cc008800f0842362c213403382660f1c02c8f6f00662fbc46240958b9200049508105062e027411080b9020e016404a4005800a2b82061c20501e900de0028036817f00140714043800a010a05dc005075102d600281968167081436e40af840a0c6a02cc00500b102b60028878815708144c940a7800a2092052c0050d6902660028936811f081411e408b840a2522043c00515dd020e0028ade80ff00145724029840a00a203cc005158d01de0028ad880e30014575406b800a2a8a033c005155901860028b2480b7001457e4053800a2b9a026d13b0cfa44f2011c005004500b6003922c8047001c01140138016004c0ea801d005600b402f854b021e490c1fe402d803a0754009802f005a013423f805b05a901362d28e4117dd004e01580130062001c0168775084e199c02095748027014c0158013099600b423f801d000e013401887750cce55d40208d11084235f402dcd590041014e00e802b005e014c47986d480a700b45638c0508a600c2026c02d075232640cd805f18fd004e016801d03aa00ac009817512ee42ac02985e10e1900fe68c839c806b001c59d402f804200b4003800129d203ac13a802f00aa1724988807903ee165401f82771ede28244f091ff03ca09ca017d4e9005e001c210804d006a199c000802d2aea00fc018802b02ea021c23e85c7009e077c02d4035800e53a42108277009a10243338427006a00ac03082190e0d018609285dd086e12e403f405b8416114c51f404d806200b40158774806b001c47a402f800e1e72015c035005e00c40168021000211fc43d8131008e00aa01ac00b10f61eec092839b000e152c22f8694805f010441585af2ced00ae14180030bbe051a012c0070d2900860038692803f04642fc400b8322001e003800b0042007c15a91628043001c43d80210c7e001c0058015003e5c641da804c804300c431f802d0c8e001c0058015160e2a643388021004a01dc03586330026025c35a8a05003634dc97b4019803a09b2003c019003e5c64018801f0832458c0038019005a005412a806704ba1ad200cc63f0062007c016801500021a3400c802b0832107410e931101024ecc35a402b800218fc00a8946804b00d40fc401f803e0004015401f804a00bc00f8643002a5e6c0a28a712ba2574c0068011135e022a015c01f002a5e6c126401f8c8600940168013002a199c015802f0002016c2e988e70c8e029c64384b909de015c03a89bd0daa007c35e82cb059a4f14aa14007805e089c032800680b700ac012802f00020292015c02b00020262015c09f002a00acb0a8a710b6653bc20c868310c500ae01280150a1a085c9e784bb077a482417c9405278a0b2405340258c8e0094005802d002a00ac04b8c73072a00fc54d806100b6191c00a802b012e00b423f8e1700ae004c31e87b50c620e7c39083771929016e0128015005a191c015809718e600fc54d83951c2e033c00595390b02173c038849b06e60e4404180d100b501c600a800b00c31b54124403584f21ec2015c02b190e0182015c015011e05140058647159200ac012802d002600d491a924313a61aec03885930c1e218c0db88c905a901c600a86670ab61ed40058db504260e5401680130b6201c4124408f804a191c03085d3190e5e6caa18ce70172184443193c5011e002c6da88e7259a00b400980150c7e029c4da846f066a12b496040a5802a0932012c00b280a009400a8097019e002c50840258016018464380251b6a4b32038c0710bc1018600a800b0499009625e84bf001600b400980150ba60184bcd8667085e079c012823d0bc20dc2012c0150c82009431a81fc804b0054126828f19cd008e01194070ce2106405280130b660092052c023280e10642d98015076a09543b94023815610642d9841d2ba60ed404580ad160a008c31d80af0f2219bc4da84ff002a018c26180a4815f00545828683101d) (ReplayFast.packedGroup 5 0x2d2004ca7100f6171401c83af04ee003c00580070cee0024040801b2156011ca9480311e3202941ec8011226a3ff489b84d92265006e26586988027008c032801300360024013802880370094005805f0f02008c003802a8027002c02f8023002600d42a540138026008c007800b02b6008c00d806500120ebc009801d02624adc0c2401b80ca00241d78007084d004e00d8013004a002c02f87810046001c014802b8a96043c936930d08be1e1c0a84029a9d2002c6ac800f0f02008c00390ab008e04c40188421084e35f468880ba8027019401180130012009e1f080308027017c00940258016003c00e8023004a009c01780c5171a301403c803709ba0744936930d0866028437696370775009e012800b0046007419d800f012e132c4bc8bb71276114c02f8bd4804b008c007802503de29c403d80390cca1104049402580ba007400081fe8047008c010801d00ba017c02283708047017c010800b04ea001c02e8023279e0094210840d00b624040ce40258016095c00e810f00420114003807b021252d2011c031001e063200ec021001e002c00388f5053600f41ca8bef017d00660008018801f1eec016800e802300e4008400f80624ed43dd800b000e00846ac8003050621ec26f81cd0056003c0368471140201ec33280248027299c01940018002004a00cc03f003100268508ebf010600240188ebf215653a41f690ae80130024018802729d2007480384171ea6454c01181311f15008e39a8058803b009ca74801d019e1f7c33e83d70662105c827822d0099007633e808d29da0104a74822707ae105c026805702621e34025801d00523e2c04a80d304d64af4005802302de4012026c3311e9644cc1448792809753b4098878d012a000a013d4ed008253a48ad914507ae105c89b8f5522ae24c4098878d0016009c7c5914d02de06cc0018022801353b4859808500620ed42bc878d29d20024025802101f9012e9d980dd0f0a268a004cacd29d21e3404e81311f16013402582270f5e200c45994ed0152014400497910f3a15aa026c67d009a333c7a94051876a15e42ba878d29d253b40548041159a01f4091806725ce41fc13e96950c5219dc223404b876a15e43c082f7026e0144025409da9d20cc2042c1311f1653a40208acd024a00c404e82252002122c0018c9b010a36d4264800b1261027604e9139199e3d3204ec79d11d502564a18f8a81073afc56690b080b3127402c402b827600aa030c033013a00c2019c095010601840198c7c812b029c018408983aa0694ab9407d824a030a033c79500f9018e00388e280c3001c32f405b800e1f7200ec01d015d))) (q (ReplayFast.packedGroup 4 0x3411381cf018a001c00e9571108e204c034817d047d00360109407010e00340d2806b0a3a08a2006c021001a03140088003280e021ca00893b0bca001c11486d52f22473a006c01100060084a03808700c2005403c8625069600340f14015804e031403080430042501c04c8011000600542f186f916c201da013c1a50041007e0188003818a1ea422a801f280e021c013807f0002178caed8053000600a626a86e32f22144422e81a0804f007c26f8455003e501c04382292f225d3c2b4806b0132018428e80432f3a149407f8052802f2204250400d834a010a002c00d002e01bc045400180020012012c0011935008e0008bb88043000404d401f800203f200ec0012f19006e0008b528033000463440138002323a008c00100e1003e0008ca28017000465c4009800232aa003c5f9000300040048021007e017c005825705de0074003866900260e440398148800f0024010800b001e585400f80928003017c00080090016001cb0a802100925cb2003c669003a0004003804f0025001e00c818b01110006004801d0016001c000878100aa017c00887b506e20dac00980a323e22d62009c0070075004600e800900161e0402f80010aaa001c048934100ba00ea004c02100460094009800b14e2002403d86650b5e003c01880630e8a) (q (ReplayFast.packedGroup 2 0x117444683e3002d000600f80c5000e008c01094070016069400d834d001a03b4002800f0022000400983c30772501c36a80252f2246ca008c021034a006ca03800b2bb6002446a8024800b0c3c0f084df246a4b2c2c189bb000a023c03a80b30cfd003601094070016069400d80c5003219ac012400794ce) (ReplayFast.packedGroup 1 0xc4000806100424da4284856909960314a03800300161e8401297910a66149400d80091c561c5400785130052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35148 : (runProg 6 (evenMask 217) (s35148,get4 s35148 0) p35148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7232 u82 82),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),Z4426,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),(R (R (R Z5333 u26 26) u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),Z6455,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3710,Z7433,(R u1 Z207 1)⟩,⟨Z1085,Z4694,Z1085,Z1085⟩,⟨Z2141,(R (R Z5536 u26 26) u90 90),Z2141,Z2141⟩,⟨(R Z2881 u24 24),Z6739,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z3919 u26 26) u90 90),(R (R Z7558 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1399,Z4878,Z1399,Z1399⟩,⟨Z2343,Z5827,Z2343,Z2343⟩,⟨Z3087,Z6852,Z3087,Z3087⟩⟩,⟨⟨Z704,Z4238,Z7730,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5187,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6087 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3242 63),Z7058,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R Z7256 u82 82),(R u65 Z29 65)⟩,⟨Z966,Z4492,Z966,Z966⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5366 u106 106),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨Z2755,Z6584,Z2755,Z2755⟩⟩,⟨⟨Z300,Z3762,(R (R Z7502 u24 24) u88 88),Z300⟩,⟨(R Z1151 u24 24),Z4751,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2157,(R (R Z5573 u26 26) u90 90),Z2157,Z2157⟩,⟨(R u49 Z2921 49),(R Z6760 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z595 76),Z4020,Z7639,(R u76 Z595 76)⟩,⟨Z1478,Z4898,Z1478,Z1478⟩,⟨(R Z2370 u38 38),(R Z5849 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3153 127),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4288 u106 106),Z7759,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5206 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R Z7111 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z65 65)⟩,⟨(R Z996 u24 24),(R Z4546 u124 124),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5406 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2792,Z6663,Z2792,Z2792⟩⟩,⟨⟨(R Z377 u24 24),Z3828,(R (R Z7521 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1257 u26 26),Z4781,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2236,Z5628,Z2236,Z2236⟩,⟨Z2971,(R (R Z6795 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4136 u26 26) u90 90),(R Z7668 u104 104),(R u76 Z614 76)⟩,⟨Z1504,Z5085,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5931,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3200,(R (R (R Z6954 u24 24) u70 70) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z754 79),Z4324,(R Z7802 u104 104),(R u79 Z754 79)⟩,⟨Z1810,(R Z5240 u106 106),Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R Z3316 u124 124),Z7139,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7389,(R u65 Z130 65)⟩,⟨Z1048,(R Z4654 u106 106),Z1048,Z1048⟩,⟨Z2095,(R (R Z5509 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u63 Z2826 63),(R Z6719 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R (R Z7541 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z4818 u26 26) u90 90),Z1356,Z1356⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5737 u106 106),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3023 63),Z6829,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4180,(R Z7690 u104 104),(R u79 Z659 79)⟩,⟨Z1541,(R Z5141 u106 106),Z1541,Z1541⟩,⟨(R Z2501 u104 104),Z6011,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3220,(R Z6996 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7848,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1829 36),(R Z5297 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2660,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2660,Z2660⟩,⟨Z3397,(R Z7193 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R Z7236 u82 82),(R u1 Z15 1)⟩,⟨Z924,Z4446,Z924,Z924⟩,⟨(R u102 Z1899 102),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7451,(R u65 Z233 65)⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨Z2145,(R (R Z5541 u26 26) u90 90),Z2145,Z2145⟩,⟨(R Z2885 u24 24),Z6744,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3980,(R (R Z7562 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R (R Z1415 u12 12) u26 26),Z4882,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2348,Z5832,Z2348,Z2348⟩,⟨Z3095,Z6859,Z3095,Z3095⟩⟩,⟨⟨Z713,Z4250,Z7736,Z713⟩,⟨Z1629,(R Z5192 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R (R Z7275 u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z972,Z4500,Z972,Z972⟩,⟨Z1977,Z5372,Z1977,Z1977⟩,⟨(R Z2776 u38 38),Z6596,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3767,(R (R Z7506 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1167,Z4763,Z1167,Z1167⟩,⟨Z2191,(R (R Z5577 u26 26) u90 90),Z2191,Z2191⟩,⟨(R u49 Z2932 49),Z6767,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z602 76),Z4028,Z7646,(R u76 Z602 76)⟩,⟨Z1482,Z5057,Z1482,Z1482⟩,⟨Z2378,(R Z5855 u124 124),Z2378,Z2378⟩,⟨(R u127 Z3164 127),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4296,Z7767,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5215 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6199 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),Z7115,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R (R Z7317 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1016,Z4626,Z1016,Z1016⟩,⟨(R u36 Z2037 36),Z5412,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 Z2796 102),Z6672,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3832,(R (R Z7526 u24 24) u88 88),(R (R Z401 u70 70) u104 104)⟩,⟨Z1274,Z4787,Z1274,Z1274⟩,⟨Z2241,(R Z5656 u106 106),Z2241,Z2241⟩,⟨(R Z2988 u26 26),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z618,Z4144,Z7674,Z618⟩,⟨Z1514,(R (R Z5103 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5960,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,(R (R (R Z6958 u24 24) u70 70) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),Z4352,(R Z7824 u104 104),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),(R Z5261 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,(R Z7155 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3680,(R (R Z7400 u24 24) u88 88),(R u36 Z160 36)⟩,⟨Z1057,(R Z4662 u106 106),Z1057,Z1057⟩,⟨Z2109,(R (R Z5518 u26 26) u90 90),Z2109,Z2109⟩,⟨(R u127 Z2841 127),(R (R Z6724 u70 70) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z4822 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2304,(R Z5750 u124 124),Z2304,Z2304⟩,⟨(R u63 Z3037 63),Z6835,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,Z4192,Z7709,Z676⟩,⟨(R Z1548 u90 90),Z5147,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2505 u104 104),Z6023,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3224,(R (R Z7017 u70 70) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z811,(R (R Z4404 u26 26) u90 90),Z811,Z811⟩,⟨(R u36 Z1833 36),(R Z5308 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2667 36),(R (R Z6383 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3417,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R Z7245 u82 82),(R u65 Z21 65)⟩,⟨Z950,Z4458,Z950,Z950⟩,⟨(R u102 Z1906 102),(R Z5345 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6551,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3745,(R (R Z7489 u24 24) u88 88),(R Z244 u70 70)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z4714 u124 124),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2149,(R (R (R Z5564 u26 26) u90 90) u124 124),Z2149,Z2149⟩,⟨(R Z2907 u88 88),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z3994 u26 26) u90 90),(R (R Z7566 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1437 76),(R Z4886 u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2354,(R Z5838 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3125 63),Z6870,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z720,Z4262,Z7747,Z720⟩,⟨Z1645,Z5196,Z1645,Z1645⟩,⟨(R u113 Z2539 113),Z6136,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7286 u82 82),(R u1 Z38 1)⟩,⟨Z979,Z4510,Z979,Z979⟩,⟨Z2001,Z5396,Z2001,Z2001⟩,⟨Z2781,Z6619,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R (R Z7510 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z4768,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,(R (R Z5581 u26 26) u90 90),Z2214,Z2214⟩,⟨(R u113 Z2947 113),Z6780,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z606 76),Z4038,Z7655,(R u76 Z606 76)⟩,⟨Z1494,(R Z5066 u106 106),Z1494,Z1494⟩,⟨(R u102 Z2388 102),Z5863,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3177,(R (R (R Z6946 u24 24) u70 70) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4304,(R Z7779 u104 104),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5228 u26 26) u90 90) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2572 113),(R Z6215 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z7123,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7338,(R u65 Z115 65)⟩,⟨(R Z1020 u82 82),Z4634,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u36 Z2047 36),(R Z5417 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2801,Z6684,Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3849,(R (R Z7530 u24 24) u88 88),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R Z1283 u90 90),Z4795,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2247 36),(R Z5689 u106 106),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6803 u24 24) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4162 u106 106),Z7680,(R u15 Z634 15)⟩,⟨(R Z1525 u26 26),(R (R Z5111 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2475,Z5979,Z2475,Z2475⟩,⟨Z3212,(R Z6978 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4370 u26 26) u90 90),Z7833,(R u15 Z767 15)⟩,⟨(R u36 Z1821 36),Z5267,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2635 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z7164,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3686,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u76 Z178 76)⟩,⟨Z1072,(R Z4672 u106 106),Z1072,Z1072⟩,⟨(R Z2130 u106 106),(R (R Z5526 u26 26) u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2850 127),(R Z6728 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3879,(R (R (R Z7550 u24 24) u88 88) u104 104),Z455⟩,⟨Z1382,Z4827,Z1382,Z1382⟩,⟨Z2326,(R Z5818 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3062 127),(R Z6841 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,Z4202,(R Z7715 u104 104),Z690⟩,⟨(R Z1552 u90 90),Z5169,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2518 49),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,(R (R Z7021 u70 70) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4412 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1837 36),(R (R Z5313 u26 26) u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6390 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3452,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R (R Z7250 u82 82) u104 104),(R u65 Z25 65)⟩,⟨Z961,Z4484,Z961,Z961⟩,⟨(R u102 Z1956 102),(R Z5356 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3758,(R (R Z7498 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z4722 u124 124),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2153,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2153,Z2153⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6754 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z556 79),Z4002,(R Z7615 u104 104),(R u79 Z556 79)⟩,⟨Z1464,Z4890,Z1464,Z1464⟩,⟨Z2361,(R (R Z5845 u106 106) u124 124),Z2361,Z2361⟩,⟨(R u63 Z3137 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4270,(R Z7753 u104 104),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),Z5202,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),Z6147,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7307 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z986,Z4530,Z986,Z986⟩,⟨Z2022,(R (R Z5401 u106 106) u124 124),Z2022,Z2022⟩,⟨Z2788,(R Z6652 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z346 79),Z3817,(R (R Z7517 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1181,Z4776,Z1181,Z1181⟩,⟨Z2223,(R (R Z5585 u26 26) u90 90),Z2223,Z2223⟩,⟨(R u113 Z2956 113),Z6787,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z610 76),Z4124,Z7661,(R u76 Z610 76)⟩,⟨Z1499,(R (R Z5074 u26 26) u90 90),Z1499,Z1499⟩,⟨(R Z2397 u106 106),Z5867,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3196,(R (R (R Z6950 u24 24) u70 70) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),Z4312,Z7787,(R u79 Z749 79)⟩,⟨(R u36 Z1770 36),(R (R Z5232 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2597 49),(R Z6223 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3294 127),Z7132,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z7356,(R u65 Z126 65)⟩,⟨Z1025,Z4646,Z1025,Z1025⟩,⟨(R Z2054 u38 38),(R (R (R Z5429 u26 26) u90 90) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6714 u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R (R Z7535 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z4799 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2254,(R Z5730 u124 124),Z2254,Z2254⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6811 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z648 79),Z4170,Z7685,(R u79 Z648 79)⟩,⟨Z1534,Z5127,Z1534,Z1534⟩,⟨Z2479,Z5999,Z2479,Z2479⟩,⟨Z3216,(R Z6987 u70 70),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4378 u26 26) u90 90),Z7844,(R u79 Z787 79)⟩,⟨(R u36 Z1825 36),(R Z5290 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2652,(R (R Z6372 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3380,(R Z7183 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3701,(R (R Z7408 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1081,Z4682,Z1081,Z1081⟩,⟨Z2137,(R (R (R Z5530 u26 26) u90 90) u124 124),Z2137,Z2137⟩,⟨Z2860,Z6733,Z2860,Z2860⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3885,(R (R Z7554 u24 24) u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨Z1390,Z4855,Z1390,Z1390⟩,⟨Z2338,(R Z5822 u106 106),Z2338,Z2338⟩,⟨Z3080,Z6847,Z3080,Z3080⟩⟩,⟨⟨Z695,Z4212,Z7726,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6079 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R Z7031 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z877,(R (R (R Z4416 u26 26) u90 90) u124 124),Z877,Z877⟩,⟨(R u36 Z1844 36),(R (R Z5327 u26 26) u90 90),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6396 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3460,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7233 u82 82),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),Z4438,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1894 u38 38),(R (R Z5335 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),Z6471,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3718,(R Z7437 u104 104),(R u1 Z211 1)⟩,⟨Z1086,Z4696,Z1086,Z1086⟩,⟨Z2142,(R (R Z5538 u26 26) u90 90),Z2142,Z2142⟩,⟨(R Z2882 u24 24),Z6740,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z496 76),Z3926,(R (R Z7559 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1401,Z4879,Z1401,Z1401⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨Z3091,Z6853,Z3091,Z3091⟩⟩,⟨⟨Z707,Z4242,Z7731,Z707⟩,⟨Z1606,Z5189,Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R Z6091 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z7062,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7260 u82 82),(R u65 Z30 65)⟩,⟨Z967,Z4494,Z967,Z967⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z5369,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨Z2764,Z6587,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R (R Z7503 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R (R Z4754 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2159,(R (R Z5574 u26 26) u90 90),Z2159,Z2159⟩,⟨(R u49 Z2926 49),(R Z6761 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4022 u106 106),Z7640,(R u76 Z599 76)⟩,⟨Z1479,(R Z4899 u124 124),Z1479,Z1479⟩,⟨(R Z2373 u38 38),(R (R Z5850 u106 106) u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3154 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4290,Z7760,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5207,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6168,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),Z7112,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R Z7314 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1004,Z4550,Z1004,Z1004⟩,⟨Z2029,Z5408,Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z6667,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z378 u24 24),Z3829,(R (R Z7522 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1259 u26 26),(R Z4782 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2237,(R Z5630 u124 124),Z2237,Z2237⟩,⟨Z2976,(R (R Z6796 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z615 76),Z4138,(R Z7670 u104 104),(R u76 Z615 76)⟩,⟨Z1508,(R Z5086 u124 124),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5935,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3201,(R (R (R Z6955 u24 24) u70 70) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z755 79),Z4340,(R Z7819 u104 104),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),Z5243,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),Z6344,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3666,Z7391,Z139⟩,⟨Z1051,(R Z4656 u106 106),Z1051,Z1051⟩,⟨Z2104,(R (R Z5510 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u127 Z2834 127),(R Z6720 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R (R Z7542 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1361,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1361,Z1361⟩,⟨Z2295,Z5747,Z2295,Z2295⟩,⟨(R u63 Z3024 63),Z6830,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4186,Z7694,(R u79 Z660 79)⟩,⟨Z1542,Z5144,Z1542,Z1542⟩,⟨(R Z2502 u104 104),Z6013,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3221,(R Z6999 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4398 u26 26) u90 90),Z7852,(R u79 Z792 79)⟩,⟨(R u36 Z1830 36),Z5299,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),(R (R Z6378 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3399,(R (R Z7195 u82 82) u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7237 u82 82),(R u1 Z18 1)⟩,⟨Z941,Z4452,Z941,Z941⟩,⟨(R u102 Z1900 102),(R (R Z5339 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),Z6539,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7459,(R u65 Z237 65)⟩,⟨Z1096,Z4708,Z1096,Z1096⟩,⟨Z2146,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2146,Z2146⟩,⟨Z2886,Z6747,Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3982,(R (R Z7563 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1425,(R Z4883 u106 106),Z1425,Z1425⟩,⟨Z2349,(R Z5833 u124 124),Z2349,Z2349⟩,⟨Z3096,(R Z6864 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z716,Z4252,Z7737,Z716⟩,⟨(R Z1630 u24 24),Z5193,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),Z6131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R (R Z7276 u82 82) u104 104),Z35⟩,⟨Z973,Z4502,Z973,Z973⟩,⟨Z1978,Z5393,Z1978,Z1978⟩,⟨(R Z2777 u38 38),Z6607,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R (R Z7507 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1168,Z4764,Z1168,Z1168⟩,⟨Z2197,(R (R Z5578 u26 26) u90 90),Z2197,Z2197⟩,⟨(R u113 Z2940 113),Z6776,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4030,Z7647,(R u76 Z603 76)⟩,⟨Z1483,(R (R Z5059 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u102 Z2382 102),Z5856,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3165 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4298,Z7771,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5222 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6203 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),Z7116,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R (R Z7318 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4628,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2038,(R Z5413 u124 124),Z2038,Z2038⟩,⟨Z2797,Z6675,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3842,(R (R Z7527 u24 24) u88 88),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1277,Z4788,Z1277,Z1277⟩,⟨Z2242,Z5660,Z2242,Z2242⟩,⟨(R Z2989 u26 26),(R (R Z6800 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4146,Z7675,(R u15 Z621 15)⟩,⟨Z1515,(R (R Z5104 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5963 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,(R Z6973 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),Z4356,(R Z7826 u104 104),(R u15 Z761 15)⟩,⟨Z1817,Z5264,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z7157 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3682,(R (R Z7401 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1063,(R Z4664 u106 106),Z1063,Z1063⟩,⟨Z2121,(R (R (R Z5519 u26 26) u90 90) u124 124),Z2121,Z2121⟩,⟨(R u127 Z2846 127),(R Z6725 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z4823 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2312,Z5751,Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z6836,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,Z4196,(R Z7712 u104 104),Z682⟩,⟨(R Z1549 u90 90),(R Z5165 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2510 49),Z6024,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3225,(R (R Z7018 u70 70) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4406 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1834 36),Z5309,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2669,(R (R Z6384 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3418,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7246 u82 82),(R u65 Z22 65)⟩,⟨Z951,Z4460,Z951,Z951⟩,⟨(R u102 Z1907 102),Z5348,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2738 113),Z6555,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3746,(R (R (R Z7494 u24 24) u88 88) u104 104),Z249⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4716 u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2150,(R (R Z5565 u26 26) u90 90),Z2150,Z2150⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6751 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3996 u26 26) u90 90),(R Z7590 u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z4887 u106 106) u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2355,(R Z5839 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3126 63),Z6873,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4264,(R Z7748 u104 104),(R Z721 u70 70)⟩,⟨(R Z1653 u88 88),Z5197,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2540 113),Z6139,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R Z7287 u82 82),(R u1 Z40 1)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨Z2002,(R Z5397 u106 106),Z2002,Z2002⟩,⟨(R u102 Z2782 102),(R Z6632 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R (R Z7511 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R (R Z4770 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,(R (R (R Z5582 u26 26) u90 90) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2952 113),Z6782,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z607 76),Z4046,Z7656,(R u76 Z607 76)⟩,⟨Z1495,Z5070,Z1495,Z1495⟩,⟨(R u102 Z2389 102),(R Z5864 u124 124),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3189,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z746 79),(R Z4306 u124 124),(R Z7781 u104 104),(R u79 Z746 79)⟩,⟨(R u102 Z1757 102),(R (R Z5229 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2573 113),(R Z6216 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),Z7128,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7340,(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),Z4636,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u36 Z2048 36),(R (R Z5418 u26 26) u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2806,Z6688,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3854,(R (R Z7531 u24 24) u88 88),Z406⟩,⟨(R Z1285 u90 90),Z4796,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,Z5698,Z2248,Z2248⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6804 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4164 u106 106),Z7682,(R u79 Z645 79)⟩,⟨Z1528,(R (R Z5112 u26 26) u90 90),Z1528,Z1528⟩,⟨Z2476,Z5991,Z2476,Z2476⟩,⟨Z3213,(R Z6979 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4372 u26 26) u90 90),Z7834,(R u15 Z768 15)⟩,⟨(R u36 Z1822 36),(R Z5285 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2636 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,Z7169,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z179,Z3688,(R (R Z7405 u24 24) u88 88),Z179⟩,⟨Z1074,Z4676,Z1074,Z1074⟩,⟨(R Z2131 u106 106),(R (R Z5527 u26 26) u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2852 127),(R Z6729 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3880,(R (R (R Z7551 u24 24) u88 88) u104 104),Z459⟩,⟨Z1387,(R Z4836 u124 124),Z1387,Z1387⟩,⟨Z2327,(R Z5819 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6842,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,Z4204,(R Z7717 u104 104),Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,(R Z7027 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4413 u26 26) u90 90) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1838 36),Z5316,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2695 u124 124),(R (R Z6392 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3455,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R Z7252 u82 82),(R u65 Z26 65)⟩,⟨Z963,(R Z4486 u106 106),Z963,Z963⟩,⟨(R u102 Z1958 102),Z5360,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2745 113),(R Z6576 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3759,(R (R Z7499 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z4724 u124 124),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2154,(R (R (R Z5569 u26 26) u90 90) u106 106),Z2154,Z2154⟩,⟨Z2912,(R Z6755 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),Z4004,Z7633,(R u79 Z557 79)⟩,⟨Z1465,Z4894,Z1465,Z1465⟩,⟨Z2364,(R Z5846 u106 106),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4282,Z7754,(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),Z5203,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),Z6148,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7308 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z990,Z4534,Z990,Z990⟩,⟨(R Z2024 u104 104),(R Z5402 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2789 102),Z6655,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z349,Z3823,(R (R Z7518 u24 24) u88 88),Z349⟩,⟨Z1235,(R Z4777 u106 106),Z1235,Z1235⟩,⟨Z2224,(R (R (R Z5586 u26 26) u90 90) u124 124),Z2224,Z2224⟩,⟨(R u113 Z2958 113),Z6789,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z611 76),Z4126,Z7664,(R u76 Z611 76)⟩,⟨Z1500,(R Z5081 u106 106),Z1500,Z1500⟩,⟨Z2401,(R Z5869 u124 124),Z2401,Z2401⟩,⟨Z3197,(R (R (R Z6951 u24 24) u70 70) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4314 u26 26) u90 90),Z7788,(R u79 Z750 79)⟩,⟨Z1791,(R (R (R Z5233 u26 26) u90 90) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6227 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),Z7133,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z7361,(R u65 Z127 65)⟩,⟨Z1027,Z4648,Z1027,Z1027⟩,⟨Z2083,(R Z5457 u106 106),Z2083,Z2083⟩,⟨(R u63 Z2815 63),(R Z6716 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,(R (R Z7536 u24 24) u88 88),(R u1 Z420 1)⟩,⟨Z1343,(R Z4806 u106 106),Z1343,Z1343⟩,⟨(R u36 Z2256 36),(R Z5733 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6815,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,Z7686,(R u79 Z656 79)⟩,⟨Z1535,(R Z5131 u106 106),Z1535,Z1535⟩,⟨Z2492,Z6000,Z2492,Z2492⟩,⟨Z3217,(R Z6988 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4380 u26 26) u90 90),Z7845,(R u79 Z788 79)⟩,⟨(R u36 Z1826 36),(R Z5294 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2654,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2654,Z2654⟩,⟨Z3392,(R Z7185 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3703,(R (R Z7409 u24 24) u88 88),Z194⟩,⟨Z1082,Z4684,Z1082,Z1082⟩,⟨Z2138,(R (R Z5531 u26 26) u90 90),Z2138,Z2138⟩,⟨Z2862,(R (R Z6734 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3886,(R (R Z7555 u24 24) u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨Z1392,(R Z4857 u124 124),Z1392,Z1392⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨Z3084,(R Z6849 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z696,Z4224,Z7727,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5183,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6080 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4418 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R (R Z5328 u26 26) u90 90),Z1871,Z1871⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6398 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3465,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7234 u82 82),(R u1 Z8 1)⟩,⟨Z917,Z4440,Z917,Z917⟩,⟨(R Z1896 u38 38),(R (R Z5336 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6506 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7441,(R u1 Z213 1)⟩,⟨Z1093,Z4698,Z1093,Z1093⟩,⟨Z2143,(R (R Z5539 u26 26) u90 90),Z2143,Z2143⟩,⟨(R Z2883 u24 24),(R Z6741 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3950,(R (R Z7560 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1403,Z4880,Z1403,Z1403⟩,⟨Z2345,(R Z5830 u124 124),Z2345,Z2345⟩,⟨Z3092,Z6855,Z3092,Z3092⟩⟩,⟨⟨Z709,(R Z4246 u124 124),(R Z7734 u104 104),Z709⟩,⟨(R Z1627 u24 24),(R Z5190 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6103 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z7067,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R Z7263 u82 82),(R u65 Z31 65)⟩,⟨Z969,Z4496,Z969,Z969⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5370,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z2768,Z6591,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R (R Z7504 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),Z4760,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2162,(R (R (R Z5575 u26 26) u90 90) u124 124),Z2162,Z2162⟩,⟨(R u49 Z2927 49),(R Z6762 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4024 u106 106),Z7642,(R u76 Z600 76)⟩,⟨Z1480,Z4900,Z1480,Z1480⟩,⟨(R u102 Z2376 102),Z5853,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3162 127),(R (R Z6906 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4292,Z7762,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5208 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),Z7113,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3615,(R (R Z7315 u24 24) u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨Z1005,(R Z4622 u106 106),Z1005,Z1005⟩,⟨(R u36 Z2035 36),Z5409,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2794,Z6668,Z2794,Z2794⟩⟩,⟨⟨(R Z379 u24 24),Z3830,(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z379 u24 24)⟩,⟨(R Z1260 u26 26),Z4783,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2238,(R (R Z5636 u106 106) u124 124),Z2238,Z2238⟩,⟨Z2977,(R (R Z6797 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z616 76),Z4140,(R Z7672 u104 104),(R u76 Z616 76)⟩,⟨Z1509,Z5087,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5955 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3202,(R (R (R Z6956 u24 24) u70 70) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z757 79),(R Z4344 u106 106),(R Z7822 u104 104),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),Z5247,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,(R Z7152 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R (R Z7398 u24 24) u88 88),Z141⟩,⟨Z1052,(R Z4658 u106 106),Z1052,Z1052⟩,⟨Z2107,(R (R (R Z5514 u26 26) u90 90) u106 106),Z2107,Z2107⟩,⟨(R u127 Z2837 127),(R Z6722 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R (R Z7543 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1364,(R (R Z4820 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2300,(R Z5748 u124 124),Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R Z6832 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,Z4188,(R Z7698 u104 104),Z669⟩,⟨Z1546,Z5145,Z1546,Z1546⟩,⟨Z2503,Z6015,Z2503,Z2503⟩,⟨Z3222,(R Z7004 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4400 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1831 36),(R Z5301 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2665,(R (R Z6380 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3412,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R (R Z7241 u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z948,Z4454,Z948,Z948⟩,⟨(R u102 Z1901 102),Z5341,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z6547,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,(R Z7469 u104 104),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),Z4710,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2147,(R (R Z5562 u26 26) u90 90),Z2147,Z2147⟩,⟨Z2896,(R Z6748 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3986,(R (R Z7564 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1426 76),(R Z4884 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2351,Z5834,Z2351,Z2351⟩,⟨Z3097,(R Z6865 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4258 u26 26) u90 90),Z7738,(R Z718 u70 70)⟩,⟨(R Z1631 u24 24),(R (R Z5194 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),Z6132,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R Z7283 u82 82),(R u1 Z36 1)⟩,⟨Z974,Z4504,Z974,Z974⟩,⟨Z1980,Z5394,Z1980,Z1980⟩,⟨(R Z2778 u38 38),Z6611,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R (R Z7508 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1171,Z4765,Z1171,Z1171⟩,⟨Z2209,(R (R (R Z5579 u26 26) u90 90) u124 124),Z2209,Z2209⟩,⟨(R u113 Z2943 113),Z6778,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z604 76),Z4032,Z7649,(R u76 Z604 76)⟩,⟨Z1490,Z5060,Z1490,Z1490⟩,⟨(R u102 Z2383 102),Z5857,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3166 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4300,(R Z7776 u104 104),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5223 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6211 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),Z7117,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R (R Z7319 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4630,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2039,Z5414,Z2039,Z2039⟩,⟨(R u102 Z2798 102),Z6679,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3847,(R (R Z7528 u24 24) u88 88),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1280,Z4791,Z1280,Z1280⟩,⟨Z2243,Z5662,Z2243,Z2243⟩,⟨(R Z2990 u26 26),(R (R Z6801 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4158,Z7677,(R u15 Z622 15)⟩,⟨Z1516,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1516,Z1516⟩,⟨Z2454,(R (R Z5974 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3210,(R Z6976 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z762 15),Z4360,(R Z7829 u104 104),(R u15 Z762 15)⟩,⟨(R u36 Z1819 36),Z5265,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2633 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3683,(R (R Z7402 u24 24) u88 88),Z173⟩,⟨Z1070,(R (R Z4668 u106 106) u124 124),Z1070,Z1070⟩,⟨Z2122,(R (R Z5521 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u127 Z2847 127),(R Z6726 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1375,(R (R (R Z4824 u26 26) u90 90) u124 124),Z1375,Z1375⟩,⟨Z2318,(R Z5752 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6837,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,(R (R Z4198 u26 26) u90 90),(R Z7713 u104 104),Z688⟩,⟨Z1550,Z5167,Z1550,Z1550⟩,⟨(R u49 Z2511 49),(R Z6031 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3226,(R (R Z7019 u70 70) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4408 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1835 36),(R Z5310 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2680,(R (R Z6386 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3420,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7247 u82 82),(R u65 Z23 65)⟩,⟨Z952,Z4470,Z952,Z952⟩,⟨Z1923,(R Z5350 u124 124),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6559,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3747,(R (R Z7496 u24 24) u88 88),Z258⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z4718,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2151,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2151,Z2151⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6752 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3998,Z7594,(R u79 Z551 79)⟩,⟨Z1447,(R Z4888 u106 106),Z1447,Z1447⟩,⟨Z2358,(R Z5843 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6875,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4266,(R Z7749 u104 104),(R Z722 u70 70)⟩,⟨(R Z1654 u88 88),Z5200,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,(R Z6142 u104 104),Z2541,Z2541⟩,⟨(R u127 Z3257 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R Z7291 u82 82),(R u1 Z41 1)⟩,⟨Z984,Z4522,Z984,Z984⟩,⟨Z2015,(R Z5399 u106 106),Z2015,Z2015⟩,⟨Z2783,(R Z6636 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z343 79),Z3814,(R (R Z7512 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z4771,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2218,(R (R Z5583 u26 26) u90 90),Z2218,Z2218⟩,⟨(R u113 Z2953 113),Z6785,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z608 76),Z4048,Z7658,(R u76 Z608 76)⟩,⟨Z1496,(R Z5071 u124 124),Z1496,Z1496⟩,⟨Z2390,Z5865,Z2390,Z2390⟩,⟨Z3194,(R (R (R Z6948 u24 24) u70 70) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),(R Z4308 u124 124),Z7782,(R u79 Z747 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5230 u26 26) u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),(R Z6219 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3292 127),(R Z7130 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7342,(R u65 Z117 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4638,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u36 Z2049 36),(R (R Z5420 u26 26) u90 90),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2808 63),Z6691,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z411 1)⟩,⟨(R Z1286 u90 90),(R Z4797 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2250 36),(R Z5725 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z6805 u24 24) u88 88),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4166,Z7683,(R u79 Z646 79)⟩,⟨Z1529,(R (R (R Z5113 u26 26) u90 90) u124 124),Z1529,Z1529⟩,⟨Z2477,Z5995,Z2477,Z2477⟩,⟨Z3214,(R Z6981 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4374 u26 26) u90 90),Z7836,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1823 36),Z5288,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2645,(R (R Z6368 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3376,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3692,(R (R Z7406 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R (R Z5528 u26 26) u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2855,(R Z6730 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z466,Z3881,(R (R Z7552 u24 24) u88 88),Z466⟩,⟨Z1388,Z4851,Z1388,Z1388⟩,⟨Z2328,(R Z5820 u106 106),Z2328,Z2328⟩,⟨(R Z3068 u124 124),Z6843,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z692,Z4206,Z7723,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6067 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R Z7028 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4414 u26 26) u90 90) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1839 36),(R Z5320 u106 106),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2696 u100 100),(R (R Z6394 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3456,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R Z7254 u82 82),(R u65 Z27 65)⟩,⟨Z964,(R Z4488 u106 106),Z964,Z964⟩,⟨(R u102 Z1967 102),Z5362,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2750,Z6579,Z2750,Z2750⟩⟩,⟨⟨(R Z272 u38 38),Z3760,(R (R Z7500 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨Z2155,(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),Z2155,Z2155⟩,⟨(R u49 Z2914 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u76 Z593 76),Z4006,(R Z7636 u104 104),(R u76 Z593 76)⟩,⟨Z1470,(R Z4896 u124 124),Z1470,Z1470⟩,⟨Z2367,(R Z5847 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3151 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4284,Z7755,(R u15 Z728 15)⟩,⟨Z1659,Z5204,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6151,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3263 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R (R Z7309 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z991 u24 24),Z4538,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2025 u104 104),Z5404,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2790,Z6656,Z2790,Z2790⟩⟩,⟨⟨Z353,Z3826,(R (R Z7519 u24 24) u88 88),Z353⟩,⟨Z1248,Z4778,Z1248,Z1248⟩,⟨Z2229,(R Z5601 u106 106),Z2229,Z2229⟩,⟨Z2961,(R (R Z6793 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z612 76),Z4128,Z7665,(R u76 Z612 76)⟩,⟨Z1502,Z5083,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5870,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4316 u26 26) u90 90),Z7790,(R u79 Z751 79)⟩,⟨Z1808,(R (R Z5234 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2608 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3299 127),Z7136,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7380 u104 104),(R u65 Z128 65)⟩,⟨Z1038,(R Z4649 u106 106),Z1038,Z1038⟩,⟨Z2084,Z5484,Z2084,Z2084⟩,⟨(R u63 Z2823 63),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3862,(R (R Z7537 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1350,(R (R Z4813 u26 26) u90 90),Z1350,Z1350⟩,⟨(R u36 Z2259 36),(R Z5734 u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3018,Z6825,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4174,Z7687,(R u79 Z657 79)⟩,⟨Z1536,Z5135,Z1536,Z1536⟩,⟨Z2493,(R Z6004 u104 104),Z2493,Z2493⟩,⟨Z3218,(R Z6989 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4390 u26 26) u90 90),Z7846,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1827 36),(R Z5295 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2657 36),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3393,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3706,(R (R Z7410 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1083,(R Z4688 u124 124),Z1083,Z1083⟩,⟨Z2139,(R (R Z5534 u26 26) u90 90),Z2139,Z2139⟩,⟨Z2871,Z6737,Z2871,Z2871⟩⟩,⟨⟨(R Z484 u26 26),Z3907,(R (R Z7556 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1393,Z4858,Z1393,Z1393⟩,⟨Z2340,Z5824,Z2340,Z2340⟩,⟨Z3085,Z6850,Z3085,Z3085⟩⟩,⟨⟨Z697,(R Z4226 u106 106),Z7728,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5184,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6083 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4420 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1886,(R (R Z5329 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2700,(R (R Z6399 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3467,(R Z7229 u82 82),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7235 u82 82),(R u1 Z12 1)⟩,⟨Z922,(R Z4444 u106 106),Z922,Z922⟩,⟨Z1897,(R (R Z5337 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u49 Z2717 49),Z6523,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z7443,(R u65 Z232 65)⟩,⟨Z1094,Z4700,Z1094,Z1094⟩,⟨Z2144,(R (R (R Z5540 u26 26) u90 90) u124 124),Z2144,Z2144⟩,⟨(R Z2884 u24 24),Z6742,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z512,Z3978,(R (R Z7561 u24 24) u88 88),Z512⟩,⟨Z1412,(R Z4881 u124 124),Z1412,Z1412⟩,⟨Z2347,Z5831,Z2347,Z2347⟩,⟨Z3094,Z6857,Z3094,Z3094⟩⟩,⟨⟨Z710,(R Z4248 u124 124),Z7735,Z710⟩,⟨(R Z1628 u24 24),Z5191,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R Z7273 u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z970,Z4498,Z970,Z970⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z5371 u124 124),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R Z2774 u38 38),Z6595,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1155,(R Z4761 u106 106),Z1155,Z1155⟩,⟨Z2189,(R (R Z5576 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u49 Z2929 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z601 76),Z4026,(R Z7645 u104 104),(R u76 Z601 76)⟩,⟨Z1481,Z4902,Z1481,Z1481⟩,⟨Z2377,Z5854,Z2377,Z2377⟩,⟨(R u127 Z3163 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4294,Z7765,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5214,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),Z7114,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7316 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1006,(R Z4624 u106 106),Z1006,Z1006⟩,⟨(R u36 Z2036 36),Z5411,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u102 Z2795 102),Z6669,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3831,(R (R Z7525 u24 24) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1273,(R (R Z4785 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2240,(R Z5648 u124 124),Z2240,Z2240⟩,⟨(R Z2987 u26 26),(R (R Z6798 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z617 76),Z4142,Z7673,(R u76 Z617 76)⟩,⟨Z1510,(R (R Z5102 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5959,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3203,(R (R (R Z6957 u24 24) u70 70) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z758,Z4348,(R Z7823 u104 104),Z758⟩,⟨(R Z1814 u100 100),Z5260,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,(R Z7154 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z147,Z3670,(R (R Z7399 u24 24) u88 88),Z147⟩,⟨Z1053,(R Z4660 u106 106),Z1053,Z1053⟩,⟨Z2108,(R (R Z5517 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u127 Z2840 127),(R Z6723 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R (R Z7545 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z4821 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2303,Z5749,Z2303,Z2303⟩,⟨(R u63 Z3036 63),Z6834,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z671,Z4190,Z7702,Z671⟩,⟨(R Z1547 u90 90),(R Z5146 u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2504 u104 104),Z6019,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3223,(R Z7007 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4402 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1832 36),Z5307,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2666 36),(R (R Z6382 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3415,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7244 u82 82),(R u65 Z20 65)⟩,⟨Z949,Z4456,Z949,Z949⟩,⟨(R u102 Z1905 102),Z5344,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7472 u104 104),(R u65 Z239 65)⟩,⟨Z1111,Z4712,Z1111,Z1111⟩,⟨Z2148,(R (R Z5563 u26 26) u90 90),Z2148,Z2148⟩,⟨(R Z2906 u104 104),(R Z6749 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3992,(R (R Z7565 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),(R Z4885 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2352,Z5836,Z2352,Z2352⟩,⟨Z3124,(R Z6866 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4260 u26 26) u90 90),Z7740,(R Z719 u70 70)⟩,⟨Z1644,Z5195,Z1644,Z1644⟩,⟨(R u113 Z2538 113),Z6135,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R Z7284 u82 82),(R u1 Z37 1)⟩,⟨Z978,(R Z4506 u124 124),Z978,Z978⟩,⟨Z1989,(R Z5395 u124 124),Z1989,Z1989⟩,⟨(R Z2779 u38 38),Z6612,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R (R Z7509 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1174,Z4767,Z1174,Z1174⟩,⟨Z2212,(R (R Z5580 u26 26) u90 90),Z2212,Z2212⟩,⟨(R u113 Z2946 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4034,Z7651,(R u76 Z605 76)⟩,⟨Z1491,Z5062,Z1491,Z1491⟩,⟨Z2384,Z5859,Z2384,Z2384⟩,⟨Z3175,(R Z6935 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4302,(R Z7777 u104 104),(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5224 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6212 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),(R Z7121 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7334,(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4632,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2040,(R Z5415 u124 124),Z2040,Z2040⟩,⟨(R u102 Z2799 102),Z6683,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3848,(R (R Z7529 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R Z4792 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2244 36),Z5683,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z2991 u26 26),(R (R Z6802 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z630 15),Z4160,Z7679,(R u15 Z630 15)⟩,⟨Z1520,(R (R Z5109 u26 26) u90 90),Z1520,Z1520⟩,⟨Z2465,(R (R Z5976 u24 24) u88 88),Z2465,Z2465⟩,⟨Z3211,(R Z6977 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z766 15),Z4368,(R Z7831 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1820 36),(R Z5266 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2634 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,Z7163,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3684,(R (R Z7403 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1071,(R Z4670 u106 106),Z1071,Z1071⟩,⟨Z2125,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2125,Z2125⟩,⟨(R u127 Z2849 127),(R Z6727 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1376,(R (R Z4825 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2319,(R Z5817 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z6839,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,(R (R Z4200 u26 26) u90 90),(R Z7714 u104 104),Z689⟩,⟨(R Z1551 u90 90),Z5168,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3227,(R (R Z7020 u70 70) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4410 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1836 36),(R Z5312 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2686,(R (R Z6388 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3451,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R Z7248 u82 82),(R u65 Z24 65)⟩,⟨Z960,Z4482,Z960,Z960⟩,⟨(R u102 Z1955 102),Z5352,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),Z6571,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3756,(R (R Z7497 u24 24) u88 88),Z261⟩,⟨(R (R Z1126 u70 70) u88 88),Z4720,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2152,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2152,Z2152⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6753 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z555 79),Z4000,(R Z7598 u104 104),(R u79 Z555 79)⟩,⟨Z1452,Z4889,Z1452,Z1452⟩,⟨Z2360,(R Z5844 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3128 63),Z6878,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4268,(R Z7751 u104 104),(R Z723 u70 70)⟩,⟨Z1655,(R Z5201 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2542 49),(R Z6144 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7293 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z985,(R Z4526 u106 106),Z985,Z985⟩,⟨Z2016,(R Z5400 u106 106),Z2016,Z2016⟩,⟨(R u102 Z2787 102),(R Z6649 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3816,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),Z4773,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2219,(R (R (R Z5584 u26 26) u90 90) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2955 113),(R Z6786 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z609 76),Z4122,Z7659,(R u76 Z609 76)⟩,⟨Z1497,Z5072,Z1497,Z1497⟩,⟨(R u102 Z2394 102),(R Z5866 u124 124),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),Z4310,Z7786,(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5231 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2594,(R Z6220 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z7131,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7351,(R u65 Z118 65)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z2050,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2050,Z2050⟩,⟨(R u63 Z2811 63),(R Z6713 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R (R Z7534 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1287,Z4798,Z1287,Z1287⟩,⟨(R u36 Z2253 36),Z5728,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6808,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,Z7684,(R u79 Z647 79)⟩,⟨Z1530,(R (R Z5114 u26 26) u90 90),Z1530,Z1530⟩,⟨Z2478,Z5996,Z2478,Z2478⟩,⟨Z3215,(R (R Z6985 u70 70) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4376 u26 26) u90 90),Z7839,(R u79 Z786 79)⟩,⟨(R u36 Z1824 36),Z5289,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2647,(R (R Z6370 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3378,(R Z7176 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3697,(R (R Z7407 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨(R Z2134 u106 106),(R (R Z5529 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2859,(R Z6731 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3882,(R (R Z7553 u24 24) u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1389,(R Z4852 u106 106),Z1389,Z1389⟩,⟨Z2330,(R (R Z5821 u106 106) u124 124),Z2330,Z2330⟩,⟨Z3075,Z6845,Z3075,Z3075⟩⟩,⟨⟨Z694,Z4210,Z7724,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5176 u106 106) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6071 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R Z7030 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4415 u26 26) u90 90) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1843 36),Z5323,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6395 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3458,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7255 u82 82),(R u65 Z28 65)⟩,⟨Z965,Z4490,Z965,Z965⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5365,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨Z2753,Z6583,Z2753,Z2753⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R (R Z7501 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1142,Z4728,Z1142,Z1142⟩,⟨Z2156,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2156,Z2156⟩,⟨(R u49 Z2920 49),(R Z6759 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z594 76),Z4018,Z7638,(R u76 Z594 76)⟩,⟨Z1471,Z4897,Z1471,Z1471⟩,⟨(R Z2369 u38 38),(R (R Z5848 u106 106) u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),(R Z6896 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4286 u106 106),Z7758,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5205,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R (R Z7310 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),Z4542,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2027 u104 104),Z5405,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2791 102),Z6659,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z366,Z3827,(R (R Z7520 u24 24) u88 88),Z366⟩,⟨Z1254,Z4780,Z1254,Z1254⟩,⟨Z2230,Z5604,Z2230,Z2230⟩,⟨Z2965,(R (R Z6794 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4134 u26 26) u90 90),(R Z7667 u104 104),(R u76 Z613 76)⟩,⟨Z1503,Z5084,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5871 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3199,(R (R (R Z6953 u24 24) u70 70) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z752 79),Z4320,Z7795,(R u79 Z752 79)⟩,⟨Z1809,Z5239,Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3300 127),(R Z7138 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7387,(R u65 Z129 65)⟩,⟨Z1046,(R Z4652 u106 106),Z1046,Z1046⟩,⟨Z2089,(R Z5486 u124 124),Z2089,Z2089⟩,⟨(R u63 Z2824 63),(R Z6718 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z4815 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u76 Z2275 76),(R (R Z5736 u106 106) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3019 63),Z6826,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4176,Z7688,(R u79 Z658 79)⟩,⟨Z1540,Z5137,Z1540,Z1540⟩,⟨Z2496,Z6007,Z2496,Z2496⟩,⟨Z3219,(R Z6991 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4392 u26 26) u90 90),Z7847,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1828 36),(R (R Z5296 u106 106) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2658,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2658,Z2658⟩,⟨Z3395,(R Z7191 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3708,Z7426,(R u1 Z201 1)⟩,⟨Z1084,Z4692,Z1084,Z1084⟩,⟨Z2140,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2140,Z2140⟩,⟨Z2880,Z6738,Z2880,Z2880⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3910,(R (R Z7557 u24 24) u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨Z1394,(R Z4876 u106 106),Z1394,Z1394⟩,⟨Z2342,(R Z5826 u124 124),Z2342,Z2342⟩,⟨Z3086,Z6851,Z3086,Z3086⟩⟩,⟨⟨Z703,(R Z4228 u106 106),Z7729,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5186,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6084 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z887,Z4422,Z887,Z887⟩,⟨(R Z1892 u38 38),(R (R Z5332 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),Z6431,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3488,(R (R Z7231 u82 82) u104 104),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35148 ok35148)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s30301 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539279) (lf 6936777503711955402790) (lf 90117)) (node (lf 3020234789) (lf 1008926174237950042) (lf 3020234789) (lf 3020234789)) (node (lf 127008023044231) (lf 8855301942174068244526) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478765) (lf 7231754255613330292744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033287691) (lf 3441023) (lf 111063828348996) (lf 5033287691)) (node (lf 24741897609229) (lf 819734305340571664) (lf 24741897609229) (lf 24741897609229)) (node (lf 1974497) (lf 8855446081551400173658) (lf 1974497) (lf 1974497)) (node (lf 8389566579) (lf 8707908112678497615880) (lf 8389566579) (lf 8389566579))) (node (node (lf 10805715081) (lf 774711497837576227) (lf 9002893916859104002108) (lf 10805715081)) (node (lf 7852236821) (lf 8855419025868775440412) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357895706) (lf 111057050353684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 13153894420) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 864791194952532022) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 981877086065737768) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 16376389748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 15570108452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3318163) (lf 101166478721066) (lf 1335435)) (node (lf 8486322024707362447522) (lf 131954482577520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1477237858288320580) (lf 8265006136212335362102) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1080994218402152620) (lf 828737101985251336) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652990688889487364) (lf 878294295977984016) (lf 120960775323736) (lf 9887652990688889487364)) (node (lf 129753983303820) (lf 1008885489422041104) (lf 129753983303820) (lf 129753983303820)) (node (lf 16309182611) (lf 1004393985495842824) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 990868890009763852) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 1080971124227833896) (lf 8117540278809540624454) (lf 3691175955)) (node (lf 135802102669479) (lf 8855211866882985787432) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 122608834625572) (lf 15101305051) (lf 15101305051)) (node (lf 8658034785) (lf 882806686598234132) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 927843788759089210) (lf 270363) (lf 270363)) (node (lf 106115557187741) (lf 7600878308063751618604) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 1044940129259290680) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 972878680487821348) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 8707746001783609655338) (lf 13221568645)) (node (lf 10920940896786378424328) (lf 6715371526736136437776) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663173) (lf 8043708263219759530048) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 7305676339897124077576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611119757) (lf 1008895936393117712) (lf 9002857882564526833714) (lf 11611119757)) (node (lf 1071961176664260750) (lf 756690507627036700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184259268) (lf 1062972116733624328) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389615675) (lf 115458116829196) (lf 8389615675) (lf 8389615675))) (node (node (lf 14564139169) (lf 927848737165393964) (lf 14564139169) (lf 14564139169)) (node (lf 8120639529) (lf 8264961092519480180776) (lf 8120639529) (lf 8120639529)) (node (lf 1827023) (lf 1062940778773078054) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 1044943972181000212) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 963875884313002048) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 8265069181109560524844) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 990900775847247908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 108863999754296) (lf 13355901063)) (node (lf 102816082665643) (lf 8264916043329066860560) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 105561438748736) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 8560090965708674318344) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 878301993364799516) (lf 7969885253729721565240) (lf 13892706439)) (node (lf 3825623061) (lf 783712105391308828) (lf 3825623061) (lf 3825623061)) (node (lf 9076798002144061571222) (lf 6375637012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 9003074034455920082956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361547) (lf 864786796906020910) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 8855301938875533361192) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 14966898758) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 1062940778772611108) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 94566322470956) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1062964968028889170) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 1098999263142838308) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 7969822193439333613606) (lf 286739)) (node (lf 88858040197222780681601030) (lf 119854821228611) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 927837188803641390) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 8559919828922833928200) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 89619861889040) (lf 129755526299716) (lf 11476770955)) (node (lf 59926403964941) (lf 8043645186436697161744) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 1080983765658763354) (lf 1728595) (lf 1728595)) (node (lf 16443654372) (lf 882782497342128140) (lf 16443654372) (lf 16443654372))) (node (node (lf 5570224147) (lf 783718697226534947) (lf 8560262131081817030716) (lf 5570224147)) (node (lf 1499191) (lf 1008892086760243228) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 127550328922132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 14496235540) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 981884785264377910) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1080956277599633448) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 1004410480989077554) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 846774590507466788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 111062083518506) (lf 7158066364012550996100)) (node (lf 1384489) (lf 6346382602065745772560) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1008906380142968886) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 990866690986508296) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 127558113624156) (lf 86321394720907)) (node (lf 25841409253391) (lf 79173159682064) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449555) (lf 1004400582565707784) (lf 16443449555) (lf 16443449555)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 107213658980392) (lf 9003056051943247773766) (lf 1499287)) (node (lf 9076653869361651925142) (lf 6862972514117985091624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 122610042732580) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 1062950674377408532) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 981886984287633466) (lf 221207) (lf 221207)) (node (lf 105565801365676) (lf 819749698503360556) (lf 105565801365676) (lf 105565801365676)) (node (lf 7986798663) (lf 990895278490615868) (lf 7986798663) (lf 7986798663)) (node (lf 3457327) (lf 1098979471933243428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 101167015591986) (lf 2617319431)) (node (lf 128105521160329) (lf 7895963147455695224848) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832722117) (lf 8265105220901695832128) (lf 14832722117) (lf 14832722117)) (node (lf 1657386792662171752) (lf 103363220307976) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 89619862323216) (lf 8560181060790966075442) (lf 1140973575)) (node (lf 3959873587) (lf 7600833263271384809500) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 765688908842614796) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250203) (lf 129751768203276) (lf 16846250203) (lf 16846250203))) (node (node (lf 118759605141654) (lf 981891932693938220) (lf 118759605141654) (lf 118759605141654)) (node (lf 12416639145) (lf 7084387486198430908456) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 1004411579963850794) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 1098997064119549972) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1008911876090232867) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 8265105209906579554348) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098345) (lf 1062958370959122502) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 945866977925742628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1140924423) (lf 3187075) (lf 120958627840056) (lf 1140924423)) (node (lf 129205167038635) (lf 6862972500923845558288) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339913230) (lf 8265123242996786741326) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 7305757404690416893960) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 8117513249515194957880) (lf 9346855575561)) (node (lf 7852236851) (lf 837755300919853084) (lf 7852236851) (lf 7852236851)) (node (lf 6510288983) (lf 1564692) (lf 6510288983) (lf 6510288983)) (node (lf 1007735) (lf 101158828146708) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 981880387217866798) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 8043708250025619996712) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 14966997074) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 846770192460890148) (lf 3326229) (lf 3326229))) (node (node (lf 1581217) (lf 1080977171206242382) (lf 1581217) (lf 1581217)) (node (lf 1630403) (lf 819750797746552878) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 1044953867785855064) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 93469628776486) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 9002839861568947552294) (lf 1204357)) (node (lf 100617059377319) (lf 1080987068958376032) (lf 100617059377319) (lf 100617059377319)) (node (lf 4765294601) (lf 8855419035764380090414) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 801715503818244104) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476885643) (lf 113260637044803) (lf 120959567364166) (lf 11476885643)) (node (lf 59927477723149) (lf 864770301614358544) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470404365078690807826) (lf 123153624793184) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896951) (lf 9395535884) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 65424633159703) (lf 6420241649148895789096) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 1564708) (lf 1810525) (lf 1810525)) (node (lf 1827007) (lf 16375513108) (lf 1827007) (lf 1827007))) (node (node (lf 121508719763613) (lf 1080963977066709046) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221912093) (lf 6862972516317008347180) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 990889780932476978) (lf 7852564549) (lf 7852564549)) (node (lf 3375401) (lf 945853783786012708) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 129753781469226) (lf 4630585349)) (node (lf 31338833174537) (lf 7084252365015470014480) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328513094792527882) (lf 8855301948771138011194) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 91268592222216) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 864780748316999696) (lf 134155988795496) (lf 11610988683)) (node (lf 11142328850567594852366) (lf 6862945485923151052828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832836805) (lf 1004411577682149384) (lf 14832836805) (lf 14832836805)) (node (lf 113643749955258445950943288) (lf 7231889365801174908940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 878297596391964716) (lf 9003074085033454960744) (lf 12282159239)) (node (lf 4362543159) (lf 8264925063722461151272) (lf 4362543159) (lf 4362543159)) (node (lf 1810589) (lf 129749620613156) (lf 1810589) (lf 1810589)) (node (lf 141303352131776) (lf 1098981670956531732) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 778263) (lf 1080966176089964602) (lf 778263) (lf 778263)) (node (lf 105565801250972) (lf 7600923344060025405484) (lf 105565801250972) (lf 105565801250972)) (node (lf 16577798375) (lf 945863680263340100) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 1098981670956531748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 115460666966066) (lf 4765048839)) (node (lf 1044936279962468488) (lf 756683910288834576) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1941701) (lf 8855419045659984740416) (lf 1941701) (lf 1941701)) (node (lf 132507192107241) (lf 115457848393736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 9002983983354093436978) (lf 5301985295)) (node (lf 133603213631667) (lf 774704905868115996) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003799) (lf 846753702135431180) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366109) (lf 7305793435686459179020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1080971124496269356) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8264979106917989695528) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821465) (lf 12819300408) (lf 17248821465) (lf 17248821465)) (node (lf 3293453) (lf 801731996492808228) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 1080969474624847936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 141300197728441) (lf 8265123224305089069100) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404841) (lf 1004418179181199434) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 990907372917112868) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342520455) (lf 3416479) (lf 107764756545596) (lf 11342520455)) (node (lf 129205167022219) (lf 8043564121643404345360) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165199) (lf 1008919574550937678) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 7969876220142187741192) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 1008895937198424092) (lf 8707854095871248138296) (lf 1224996691971784712)) (node (lf 4094107685) (lf 864776898415689756) (lf 4094107685) (lf 4094107685)) (node (lf 15101272279) (lf 122607492284436) (lf 15101272279) (lf 15101272279)) (node (lf 974943) (lf 127550328438804) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 1008913530592428078) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 927833890537193512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 14764728412) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 12348489764) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 113260637421646) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 8264979110216524578862) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1062977062656868447) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 101166210285606) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 8560262118987189125158) (lf 1204359)) (node (lf 100617059360903) (lf 123158389555296) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159877) (lf 1008901982364893230) (lf 7047159877) (lf 7047159877)) (node (lf 16175177957) (lf 1098953083653881864) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 10939760707) (lf 118760812511306) (lf 1155085)) (node (lf 130303739125901) (lf 8265123208911926280208) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 122604673466376) (lf 16309215443) (lf 16309215443)) (node (lf 113038991888536552793096246) (lf 891789696731217932) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1946329107) (lf 1008898686447255592) (lf 8560262135479863541828) (lf 1946329107)) (node (lf 101717107957927) (lf 7600833269868454576168) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 105015708942372) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 972875381952888852) (lf 8658067569) (lf 8658067569))) (node (node (lf 990895282853224602) (lf 100066497888310) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107757) (lf 8855220876281263800364) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 882806688410271800) (lf 16443580645) (lf 16443580645)) (node (lf 3506473) (lf 1098976173398310948) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 9002839863767970807850) (lf 2483200005)) (node (lf 57728185999397) (lf 702640714760290320) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 981886981401952314) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 8707610875103090622472) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611021453) (lf 963859940119330832) (lf 8560118010396182773810) (lf 11611021453)) (node (lf 131403384971407) (lf 8043537106642709839900) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854691524) (lf 972852292678778888) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 113643749955257345633878072) (lf 103363488743436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563860617) (lf 878304193461829676) (lf 14563860617) (lf 14563860617)) (node (lf 66524816023607) (lf 6863008542915004121128) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 882796792805621798) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 1044942872669356052) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 102265521143866) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 8855301941074556616748) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1044942872669577284) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 1098986069003108388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3309943) (lf 129754318340146) (lf 13355786375)) (node (lf 32438747504683) (lf 7084324422609508073488) (lf 32438747504683) (lf 32438747504683)) (node (lf 1941645) (lf 1008911877701107776) (lf 1941645) (lf 1941645)) (node (lf 17248952557) (lf 129751499767816) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 774704902311346204) (lf 9002857885863061717048) (lf 13892722831)) (node (lf 1089971177395601554) (lf 7600842270470639566876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441649815) (lf 1004421473555382284) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 8707754992490189996044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 107213927448620) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 7600923341861002149928) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 13154902084) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 945847186716147748) (lf 3440913) (lf 3440913))) (node (node (lf 4362346513) (lf 107215269593152) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151776) (lf 1008900882584829996) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080992019110461608) (lf 1044946171204460618) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 1044953867785797668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 127555966140476) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 783705508321542160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1974479) (lf 8855446079352376918102) (lf 1974479) (lf 1974479)) (node (lf 16309182643) (lf 8117477194329896861704) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 89620667629596) (lf 7305793462074738245692) (lf 9731956873)) (node (lf 7852204069) (lf 8265069172313467502620) (lf 7852204069) (lf 7852204069)) (node (lf 1794139) (lf 107764957872148) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 11408850964) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 95668451377198) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 963862687556223016) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 15839256684) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 13556596772) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 1080981569252753494) (lf 417827) (lf 417827)) (node (lf 5839118407) (lf 7600923345159537033262) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 6272523563778688778248) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 120957419880486) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 9002812839971183280166) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1008926176385433690) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 864786794020339758) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 7305541231908302716936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3473791) (lf 118760409858116) (lf 5033517067)) (node (lf 59926403964965) (lf 837748703850086416) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843345) (lf 1008926171352268890) (lf 1843345) (lf 1843345)) (node (lf 8389599349) (lf 9003056017858387312648) (lf 8389599349) (lf 8389599349))) (node (node (lf 720655664502898824) (lf 774711505823563816) (lf 7969885255928744820796) (lf 720655664502898824)) (node (lf 7852040213) (lf 981870488727535644) (lf 7852040213) (lf 7852040213)) (node (lf 121510733439131) (lf 115455096930324) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 13288128532) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 878307492667850806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 8855446054063609479208) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 15838576676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3375457) (lf 103365502009386) (lf 1597579)) (node (lf 8486285992611741450374) (lf 10939760760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477237857080344584) (lf 8855301946572114755638) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1957999) (lf 882780298319003656) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 774708755769425936) (lf 127557845188696) (lf 9887652997286160605194)) (node (lf 1062952877763674252) (lf 1008885489690476560) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056095482002) (lf 12818907144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 1044912086343516172) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 92367030124579) (lf 8560262136579375169606) (lf 5838921751)) (node (lf 135801968418983) (lf 774711502937882664) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 111057050353700) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 891813885987192852) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 927848738104918074) (lf 270359) (lf 270359)) (node (lf 103916399599773) (lf 8264961094718503436332) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 1044936275599810616) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 990893079265738788) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 8560181056392919564330) (lf 13221601413)) (node (lf 101716168335497) (lf 6862945479326081286160) (lf 101716168335497) (lf 101716168335497)) (node (lf 1810635) (lf 8265069192104676802624) (lf 1810635) (lf 1810635)) (node (lf 1974385) (lf 8560054936911655288840) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 1008913528579162128) (lf 8560172053591711318066) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184308420) (lf 1099000913752653832) (lf 134155184308420) (lf 134155184308420)) (node (lf 8255135803) (lf 118756651761676) (lf 8255135803) (lf 8255135803))) (node (node (lf 14564139145) (lf 963864889196724268) (lf 14564139145) (lf 14564139145)) (node (lf 66524816023593) (lf 8855256902879259574312) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 12819185706) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1098987168514752532) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 963877535526600768) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 8855364991469339918380) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 972886377069330495) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 1044943972181000228) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 111063023042616) (lf 13356032135)) (node (lf 96218878664843) (lf 8855211853688846254096) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 8265105228598277226574) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 9002812823478508863496) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 8117459206319666413624) (lf 13892968591)) (node (lf 7852204083) (lf 7084369465202851627036) (lf 7852204083) (lf 7852204083)) (node (lf 9076798002144061472918) (lf 14965571604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 91262015537172) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 878307492130979886) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 864783495485456424) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 13557555274) (lf 1892581) (lf 1892581)) (node (lf 3227925) (lf 1098969576328445988) (lf 3227925) (lf 3227925))) (node (node (lf 12953329821) (lf 981897979403911246) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1099000918718709842) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 1062977062656868388) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 8117396146029278461990) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 119859854639194) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 927837189072076846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 8707493781512778776584) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624254603) (lf 94568939282476) (lf 134153572876356) (lf 13624254603)) (node (lf 33538124849165) (lf 8265006115321614434320) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618214931) (lf 119855089909850) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 1044912086343385100) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 783718698635870248) (lf 8560280145480326545468) (lf 5570453523)) (node (lf 31339772796967) (lf 1080949680529866780) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 129755190755348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 14764703764) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730843) (lf 981891933365026870) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362575917) (lf 1080956277868068904) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 891817741525762098) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 882803388063301668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3490145) (lf 115460130095146) (lf 872488965)) (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081278475) (lf 1080963974181027894) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 878301992559493136) (lf 129757136912476) (lf 9731940491)) (node (lf 61026049810471) (lf 6346436651858344083484) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787653) (lf 828737104602660872) (lf 14832787653) (lf 14832787653)) (node (lf 66528305946681) (lf 6789149493632830849036) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 92369916493864) (lf 8560280153176907939914) (lf 1761431)) (node (lf 9076653869361651826838) (lf 7084333443002902364200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 120952655151140) (lf 1843421) (lf 1843421)) (node (lf 17248952545) (lf 972880879511109652) (lf 17248952545) (lf 17248952545))) (node (node (lf 221199) (lf 981891933633462330) (lf 221199) (lf 221199)) (node (lf 105565801365660) (lf 7084387488397454164012) (lf 105565801365660) (lf 105565801365660)) (node (lf 7986798631) (lf 1004411581708681284) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 972880879511109668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3441009) (lf 103366038880306) (lf 4764852231)) (node (lf 101166412513416) (lf 8043537100045640073232) (lf 101166412513416) (lf 101166412513416)) (node (lf 13624713357) (lf 8855401031261475225664) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200723052) (lf 107761266884616) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 107212048367632) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 3959840787) (lf 8043555121041219354652) (lf 3959840787) (lf 3959840787)) (node (lf 65426915254343) (lf 12818939916) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250171) (lf 134149814779916) (lf 16846250171) (lf 16846250171))) (node (node (lf 118759605059720) (lf 1008900885470511148) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953526441) (lf 7600896320263237877800) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450662432) (lf 990885382885965866) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3211529) (lf 1044956066809085972) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 1008911880586788928) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 8855401020266358947884) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 1062972120894373958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 990902974870536228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751602697) (lf 3219847) (lf 127555697705016) (lf 2751602697)) (node (lf 129204227498123) (lf 7084333429808762830864) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893198023) (lf 8855419053356566134862) (lf 13893198023) (lf 13893198023)) (node (lf 16846332147) (lf 8117414143935113560072) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 963859940924637212) (lf 8707809059874974351416) (lf 10035172900632860393480)) (node (lf 3422855189) (lf 8043645193033766928412) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769431) (lf 778260) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007727) (lf 107756703219732) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 1008901980485435427) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 8265069178910537269288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 14496292952) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 882798990016725028) (lf 3375389) (lf 3375389))) (node (node (lf 1843361) (lf 1080977173353726030) (lf 1843361) (lf 1843361)) (node (lf 1663171) (lf 819750798014988334) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1062968266563772504) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 6936741474914936373286) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7231970444888118886438) (lf 1335429)) (node (lf 96218610196615) (lf 123156242038880) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159879) (lf 981880384600621102) (lf 7047159879) (lf 7047159879)) (node (lf 16175177963) (lf 882780298318872584) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 123156241842243) (lf 127556637229126) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 8265069165716397735952) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512451469747699730) (lf 131949717815408) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798679) (lf 801717702841630732) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 864783498371137576) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 6715389554328785485864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 778276) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 846774590507466772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 1080971125167358006) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 7084333445201925619756) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 1044940128856637490) (lf 7852564517) (lf 7852564517)) (node (lf 3408169) (lf 972875381952888868) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 134151828045866) (lf 1409392645)) (node (lf 57728185999399) (lf 8043483056850111528976) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519691862294538) (lf 864793391090106426) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 6789149491433807593480) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 878307490117713936) (lf 134156257230956) (lf 9731940485)) (node (lf 11142328850567594819598) (lf 7084306414808068325404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482329) (lf 1004413776705437704) (lf 16443482329) (lf 16443482329)) (node (lf 113643749955258445950812216) (lf 7305676342096147333132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 8855220874082240544808) (lf 3825655849) (lf 3825655849)) (node (lf 794719) (lf 134155384815652) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 891820483057057812) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 1080971125435793466) (lf 778255) (lf 778255)) (node (lf 532543) (lf 7896071249239915102252) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 972885278027612228) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 891820483057057828) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 118759201898546) (lf 9597689991)) (node (lf 1044936279962468488) (lf 756683910557270032) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1613965) (lf 981890279936835648) (lf 1613965) (lf 1613965)) (node (lf 16175194349) (lf 118756383326216) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 878294296783290396) (lf 8560280139982768406578) (lf 9731956875)) (node (lf 133603213598867) (lf 774704906136551452) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 882782499154460684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366077) (lf 8560172032700990390284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 94568939716652) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 8855274917277769089064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272225) (lf 12348809272) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 828753594659684388) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 1080971125838446656) (lf 2214830097) (lf 2214830097)) (node (lf 869299194305118368) (lf 8855419034664868462636) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789388457) (lf 972888576562495562) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 1062964968028782628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3441021) (lf 108864268189756) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 8264925050528321617936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714383) (lf 8265123247394833252438) (lf 16040714383) (lf 16040714383)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 1008913529384468508) (lf 8707908139066776682552) (lf 1224996691971768328)) (node (lf 4094107669) (lf 864776898684125212) (lf 4094107669) (lf 4094107669)) (node (lf 1777879) (lf 105015708942356) (lf 1777879) (lf 1777879)) (node (lf 909407) (lf 134148203511828) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 1080959579020197934) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8265105207707556298792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 14967079004) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 12616957988) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 113262784905294) (lf 303139) (lf 303139)) (node (lf 1876165) (lf 8855274920576303972398) (lf 1876165) (lf 1876165)) (node (lf 15906726059) (lf 630578715964833800) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 103365233573926) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 8560280133385698639910) (lf 1335431)) (node (lf 127005875364007) (lf 131952335061104) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973254153) (lf 1080959576134516782) (lf 5973254153) (lf 5973254153)) (node (lf 132507057823917) (lf 747672307484622856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944059559947) (lf 734172510832263184) (lf 120959835799626) (lf 15944059559947)) (node (lf 130304812884109) (lf 981863891657768976) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 74773166325768) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 909804095509135372) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329093) (lf 1008913530189774888) (lf 8707854102468317904964) (lf 1946329093)) (node (lf 101717107957911) (lf 7895981175048344272936) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846489067610) (lf 107764957872164) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067553) (lf 1044932977064558612) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 107214598537270) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 783720901215895596) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 909828286174543928) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 846777889042399268) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 9002857878166480322602) (lf 4630683653)) (node (lf 57727112224777) (lf 702640715028725776) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698504331) (lf 1008908579434659898) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049477) (lf 963877532305375248) (lf 9002839868166017318962) (lf 95118293049477)) (node (lf 131403384938639) (lf 8264898035527627112476) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960776290500) (lf 1004421473286946824) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056315) (lf 107761535320076) (lf 2056315) (lf 2056315))) (node (node (lf 14564139159) (lf 864785697394393132) (lf 14564139159) (lf 14564139159)) (node (lf 66524279136297) (lf 7084369471799921393704) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 1004411579695415334) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 1062957271447273492) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 107214866972730) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 864785694508711980) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1062957271447494724) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 909835981346619428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 134152364916786) (lf 11208351879)) (node (lf 32438747488267) (lf 7600833256674315042832) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832672909) (lf 1008911877969543232) (lf 14832672909) (lf 14832672909)) (node (lf 17248952553) (lf 134149546344456) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 878296495806578716) (lf 7305793459875714990136) (lf 11745222795)) (node (lf 1089973376418857106) (lf 8264925057125391384604) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 990868890211549196) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 8560199054298754662412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644171) (lf 819750800632234030) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648923) (lf 7896071247040891846696) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 13154115652) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 972868784883023908) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 105564056027200) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620231119008) (lf 1008900882853265452) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108541542568) (lf 1004421478253002834) (lf 128108541542568) (lf 128108541542568)) (node (lf 3293509) (lf 1062968266563715108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 3359103) (lf 129754989428796) (lf 1138699)) (node (lf 8633913991695749628042) (lf 7084369458605781860368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695889) (lf 1008923972597448790) (lf 1695889) (lf 1695889)) (node (lf 9224480056519836713138) (lf 8560262102494514708488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 107212853674012) (lf 7969876248729490063420) (lf 88520417976457)) (node (lf 7852204053) (lf 8043744272225569259548) (lf 7852204053) (lf 7852204053)) (node (lf 51133398278219) (lf 107758515421204) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 11945787412) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 107214061666350) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 8265123222106065813544) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 15838576735) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 14093533220) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 117658683899990) (lf 1368227) (lf 1368227)) (node (lf 6912860231) (lf 7896071250339426730030) (lf 6912860231) (lf 6912860231)) (node (lf 9224444023324234301610) (lf 76974940848136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440975) (lf 127554489745446) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155655) (lf 3195219) (lf 6936804525309719674918) (lf 155655)) (node (lf 1368103) (lf 1080983768276009050) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 864786794288775214) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930605) (lf 7453115184498247565320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3506559) (lf 120959433146436) (lf 9597722763)) (node (lf 33538124898317) (lf 7600923328666862616592) (lf 33538124898317) (lf 33538124898317)) (node (lf 1974417) (lf 1008926171620704346) (lf 1974417) (lf 1974417)) (node (lf 8121131109) (lf 76968230027276) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 774711499381112872) (lf 8560181066288524214332) (lf 1204243)) (node (lf 11363716799950966112292) (lf 8855446047466539712540) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 120410684874907) (lf 122609640030228) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 13556596756) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 1008898683561574440) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 860290894866645042) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 16375513124) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3408225) (lf 107763548586026) (lf 1335443)) (node (lf 8486322021408760414342) (lf 13087244408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477237858288320520) (lf 864791192066850870) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7584211051) (lf 891787497707962376) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652997285959254020) (lf 878296495001272336) (lf 129756868477016) (lf 9887652997285959254020)) (node (lf 129754989961356) (lf 1080943083460100112) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832836819) (lf 9127583752) (lf 14832836819) (lf 14832836819)) (node (lf 1112522164304265398) (lf 1062926485121433612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237139) (lf 92369916461096) (lf 9002983994349209714758) (lf 1237139)) (node (lf 7010591510958326464662) (lf 774711503206318120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810651) (lf 122609640030244) (lf 1810651) (lf 1810651)) (node (lf 8657969249) (lf 990893079265738772) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 963872585778118714) (lf 270351) (lf 270351)) (node (lf 106115557073053) (lf 8855256905078282829868) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274567) (lf 1062950674377728056) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 1044936275599491108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 107761535877253) (lf 3285391) (lf 8707755008982864412714) (lf 107761535877253)) (node (lf 128105521160359) (lf 7084306408210998558736) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941707) (lf 8855365002464456196160) (lf 1941707) (lf 1941707)) (node (lf 62129856946281) (lf 97865662087176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 9002893911361545863218) (lf 1171471)) (node (lf 8781505959233624260750) (lf 6715389547731715719196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 76972189581324) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 120955675049996) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165808402568) (lf 963877534184423468) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115288719529) (lf 819747499211669544) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695256) (lf 860285396771553322) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3318163) (lf 990910671452045332) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 981890282822516800) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 927836089292013612) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161895) (lf 1004421477447696454) (lf 7584161895) (lf 7584161895)) (node (lf 3350935) (lf 1062958370958917668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 115461069619256) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 774698308798349328) (lf 129204361732267) (lf 129204361732267)) (node (lf 43435743043599) (lf 8855401038958056620110) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 8560117987306438590472) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 8560181064089500958776) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 819740902141902876) (lf 4094058533) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 91265840758804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 294932) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 927837191689322542) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 864783495753891880) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 13556768842) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 11408850980) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 1008919577168183374) (lf 15100813469) (lf 15100813469)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 990910671653404760) (lf 7315742795) (lf 7315742795)) (node (lf 3375433) (lf 1099005860212703268) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 8560118003799113007142) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 119857707188314) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973270597) (lf 8265105211006091182126) (lf 5973270597) (lf 5973270597)) (node (lf 13429788193594314407980) (lf 74769206771720) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476787339) (lf 102265520676922) (lf 111063962566726) (lf 11476787339)) (node (lf 59927477723173) (lf 8855301925681393827856) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026183699) (lf 1080987063925211232) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 1062926485121302540) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 9003002003250161090620) (lf 12013723795)) (node (lf 30239992635415) (lf 1080949680798302236) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 129749620613140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 15570108436) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638221) (lf 1008906383028650038) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575901) (lf 92367299215400) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1004411580500721714) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 891810587452260388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 118758665027626) (lf 1409359877)) (node (lf 22542605918217) (lf 6715317483540607893520) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063694914) (lf 100063880609846) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927759) (lf 1098953083654012936) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293049483) (lf 837759150552727568) (lf 134155183489116) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 6420223628153316507676) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443482323) (lf 882780300131205128) (lf 16443482323) (lf 16443482323)) (node (lf 66527500640313) (lf 8560036924712169029644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159251) (lf 107213659013160) (lf 8560280160873489334360) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 7600842277067709333544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 127556167467044) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 990895278289027092) (lf 17248952513) (lf 17248952513))) (node (node (lf 778267) (lf 1008908582051905594) (lf 778267) (lf 778267)) (node (lf 864795044787617948) (lf 8855274919476792344620) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 990895278289027108) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 107764085456946) (lf 2617434119)) (node (lf 127555698237606) (lf 8264898028930557345808) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832722061) (lf 963875881427320896) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723048) (lf 108860778528776) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 89619862355984) (lf 8117540267814424346674) (lf 5301739535)) (node (lf 7718002739) (lf 8264916049926136627228) (lf 7718002739) (lf 7718002739)) (node (lf 65426781003847) (lf 9396019212) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 7305739392490930634764) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320429704) (lf 1008913530458210348) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105565532897448) (lf 7896044225443127574568) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305049) (lf 12819251250) (lf 15101305049) (lf 15101305049)) (node (lf 3178765) (lf 1099005860212703252) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 1008911876090257472) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705568800) (lf 963864886311043116) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161833) (lf 1098987173548294214) (lf 7584161833) (lf 7584161833)) (node (lf 3473729) (lf 1044946171204288548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 129754720993336) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 7600842263873569800208) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893197967) (lf 981897976786665550) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 8560136001704948105224) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 8560262128882793775160) (lf 1224988445433233416)) (node (lf 7852154917) (lf 8265006121918684200988) (lf 7852154917) (lf 7852154917)) (node (lf 8120901719) (lf 1826836) (lf 8120901719) (lf 8120901719)) (node (lf 1007711) (lf 108856349065236) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 1008901984982138926) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8855364989270316662824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 14967046232) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 891806189405683748) (lf 3391773) (lf 3391773))) (node (node (lf 12953329809) (lf 113260637388878) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 7084387489496965791790) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1062972122102333528) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 8560054953404329705510) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 8560136018197622521894) (lf 1597573)) (node (lf 127005338443943) (lf 123158389522528) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973270537) (lf 8855446057362144362542) (lf 5973270537) (lf 5973270537)) (node (lf 132507057873069) (lf 891787497707831304) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 131952334995523) (lf 129755660517446) (lf 13624500363)) (node (lf 103915460059277) (lf 927820696129224720) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470512453668770955282) (lf 1004379691844468744) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986798647) (lf 828739301008506892) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 927848736896958504) (lf 8560199085085080240196) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 6862963506918730334248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1826852) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 882803388063301652) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228684) (lf 100066497855542) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311901) (lf 7600842279266732589100) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 1062954527366152242) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 990889780730806308) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 6936777505910978658346) (lf 2483134469)) (node (lf 57727112241161) (lf 8264843985735028801552) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 864793391358541882) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 6936723444023752441864) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293082253) (lf 927831143100301328) (lf 6936804531906789441586) (lf 95118293082253)) (node (lf 96218744414351) (lf 7600815248872875294748) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449541) (lf 945830694914506760) (lf 16443449541) (lf 16443449541)) (node (lf 113643491687329514818043960) (lf 97865930522636) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429905047) (lf 878301994438541356) (lf 14429905047) (lf 14429905047)) (node (lf 8120639543) (lf 783718702192640040) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 12819152934) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 909834881834975252) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 102265521111098) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8043645201829859950636) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1004421477313478724) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1044942872669356068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3424627) (lf 120958225186866) (lf 10134560903)) (node (lf 127555698237576) (lf 6420241635954756255760) (lf 127555698237576) (lf 127555698237576)) (node (lf 1941725) (lf 981890280205271104) (lf 1941725) (lf 1941725)) (node (lf 16175194345) (lf 120955406614536) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 774704900767768604) (lf 9003056040948131495986) (lf 9731956871)) (node (lf 837769598262853778) (lf 6862972507520915324956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 1004411577950584844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329235005) (lf 8707745985290935238668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 107213927415852) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 837761897721184296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441441) (lf 14966784056) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375377) (lf 846767993437601828) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 105561169854499) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 981879285088993324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 1004421477716131914) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178821) (lf 1098993765584617508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520453) (lf 3473789) (lf 118759872987196) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 8855220860888101011472) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 981902374564741206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 7969885227341442498568) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 1080953531236483100) (lf 9003056044246666379320) (lf 79724190736521)) (node (lf 7852236857) (lf 7896134290838605381660) (lf 7852236857) (lf 7852236857)) (node (lf 15101272279) (lf 101161445556244) (lf 15101272279) (lf 15101272279)) (node (lf 115457138689183988937637950) (lf 11140382740) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069845) (lf 95668451344430) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548349) (lf 8855401018067335692328) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 15570821224) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 13153894436) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 1008923975214694486) (lf 319523) (lf 319523)) (node (lf 1613957) (lf 837765196256067630) (lf 1613957) (lf 1613957)) (node (lf 16040943787) (lf 630578717038575624) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 107763280150566) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 8707908129171172032550) (lf 1597575)) (node (lf 127005338427527) (lf 131954482544752) (lf 127005338427527) (lf 127005338427527)) (node (lf 7046995977) (lf 1080959576402952238) (lf 7046995977) (lf 7046995977)) (node (lf 16175177901) (lf 9127100424) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944059559941) (lf 878287698908119056) (lf 127556905664586) (lf 15944059559941)) (node (lf 103365704237196) (lf 981863891926204432) (lf 103365704237196) (lf 103365704237196)) (node (lf 16309248211) (lf 122604673597448) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 945832893064970252) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891726479364) (lf 1080956277062172707) (lf 8707908145663846449220) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 8043555127638289121320) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567305453124927516) (lf 107758515421220) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067521) (lf 1098976173398310932) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282651873420) (lf 864793393975787578) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570745373) (lf 783720901484331052) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 945857083193573432) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 909828284765110308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 7305793452179133595690) (lf 4630814725)) (node (lf 57728185999369) (lf 6346436645261274316816) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 102262903865402) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 6936741458422261956616) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 981874338628845584) (lf 7231970451485188653106) (lf 10537246853)) (node (lf 855780147877691534) (lf 8855193845887406506012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134155184308434) (lf 1044909887320743944) (lf 134155184308434) (lf 134155184308434)) (node (lf 8389615731) (lf 108861046964236) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416458889) (lf 878307491996762156) (lf 12416458889) (lf 12416458889)) (node (lf 4362543145) (lf 7896026211044618059816) (lf 4362543145) (lf 4362543145)) (node (lf 1827035) (lf 945847187588923430) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 1098986069003108372) (lf 3252619) (lf 3252619))) (node (node (lf 1564833) (lf 927847087293972544) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 864785694777147436) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 945864778902454308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 103366441533496) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 7895981161854204739600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 1080969471739166784) (lf 15906414733) (lf 15906414733)) (node (lf 1153054011731837160) (lf 7305712368694143107080) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 7969876246530466807864) (lf 13892706443)) (node (lf 4094107699) (lf 8855220867485170778140) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061571270) (lf 1044912086343999500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 9002920912068589207564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 878301994572759086) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 8043645199630836695080) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 14966882372) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 990883183660941348) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 107215269625920) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 1080958476622889004) (lf 1597507) (lf 1597507)) (node (lf 131957033582760) (lf 990907373118521426) (lf 131957033582760) (lf 131957033582760)) (node (lf 3342661) (lf 1098997064119549988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885787659) (lf 3383707) (lf 134153036005436) (lf 2885787659)) (node (lf 1417261) (lf 7896026197850478526480) (lf 1417261) (lf 1417261)) (node (lf 16175079631) (lf 1080981566367072342) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 9002983960264349253640) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 89620667662364) (lf 8117450201319434911804) (lf 9731940489)) (node (lf 4093943829) (lf 8265105201110486532124) (lf 4093943829) (lf 4093943829)) (node (lf 51133398212635) (lf 108858027065364) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 12348489748) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 837769597188259894) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 8855419032465845207080) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 16376127604) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 14496235556) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 117660831383638) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 8043645202929371578414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 6789032397843495747592) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 129753513033766) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155659) (lf 3227987) (lf 7453313359374526644262) (lf 155659)) (node (lf 30239724216359) (lf 1080983770423492698) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 8855364992568851546158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792429613) (lf 8117197971152999383048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403029131) (lf 3539327) (lf 127556503011396) (lf 10403029131)) (node (lf 59927477723179) (lf 7896071233846752313360) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406352) (lf 1080983765390327898) (lf 131956429406352) (lf 131956429406352)) (node (lf 8389566565) (lf 9395404812) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570207763) (lf 878296496611885096) (lf 9002902924058358759484) (lf 5570207763)) (node (lf 11363716799950966112276) (lf 1008892086491807772) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029675210) (lf 118753631862804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 14093533204) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 1008898683830009896) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 882810542271004722) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 828760191729549348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3440993) (lf 108863060230186) (lf 1597587)) (node (lf 8486322024707295297670) (lf 6198808649475800924176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477237858288304136) (lf 864791192335286326) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7584211047) (lf 972852292208590856) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997286160605188) (lf 783715955024183312) (lf 134154915053656) (lf 9887652997286160605188)) (node (lf 1433647) (lf 1080943083728535568) (lf 1433647) (lf 1433647)) (node (lf 14564352197) (lf 14966390792) (lf 14564352197) (lf 14564352197)) (node (lf 66528306077785) (lf 1098955282677268492) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237127) (lf 92367030345768) (lf 8707854103567829532742) (lf 1237127)) (node (lf 9076653869361651925158) (lf 6715398561528040243240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 118753631862820) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 1044936275599491092) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 963877535123947578) (lf 778273) (lf 778273)) (node (lf 864795044787617948) (lf 819749698234925100) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274535) (lf 1099000916973879352) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 1062950674377408548) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3375473) (lf 8560199070791429079082) (lf 1105927)) (node (lf 128104447402121) (lf 7600815242275805528080) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663117) (lf 927847084408291392) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 101164197019656) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 1080971122617221136) (lf 7969885250431186681906) (lf 1140973579)) (node (lf 1466419) (lf 7084324429206577840156) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 860280996711710732) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 127552744914956) (lf 16846315707) (lf 16846315707))) (node (node (lf 118757994446984) (lf 981879287706239020) (lf 118757994446984) (lf 118757994446984)) (node (lf 12953526455) (lf 819747499480105000) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 882798991828877354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 1044953867785797652) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601592) (lf 927836089560449068) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161893) (lf 990900776048754758) (lf 7584161893) (lf 7584161893)) (node (lf 3375425) (lf 1098987168514752548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3539321) (lf 118759604551736) (lf 1122313)) (node (lf 102815948431499) (lf 774698309066784784) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339945998) (lf 963883578277150798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 7231970428395444469768) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187857) (lf 878307490923020316) (lf 8560199078488010473528) (lf 1187857)) (node (lf 4094058517) (lf 7084387479601361141788) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 105014769303572) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 97859890610196) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 963877534318641198) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 7896134297435675148328) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 14966931530) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 828755793682972708) (lf 3293461) (lf 3293461))) (node (node (lf 1319057) (lf 1008919579315667022) (lf 1319057) (lf 1319057)) (node (lf 1614019) (lf 8855256906177794457646) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1004423677678944344) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 1099008059235991588) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 8707691956389057855526) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1080987066810892384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047012421) (lf 8855401021365870575662) (lf 7047012421) (lf 7047012421)) (node (lf 13429788191944845590572) (lf 9126969352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624270987) (lf 105564055560256) (lf 118760544075846) (lf 13624270987)) (node (lf 59926403915789) (lf 864770301345923088) (lf 59926403915789) (lf 59926403915789)) (node (lf 12470512453668972421186) (lf 1080987064193646688) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 747674506507878412) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 878301994170105896) (lf 9003056046445689634876) (lf 14161207443)) (node (lf 65424633258007) (lf 85770229448732) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 134155384815636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 15838576660) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 1008913531129298998) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140541) (lf 6715398563727063498796) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1004421476105519154) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 909824986230177828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 127554758180906) (lf 2483101701)) (node (lf 57727112241189) (lf 6862891436130552741904) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256455500754599946) (lf 8265006138411358617658) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 6272640657369000624136) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 878304191582781456) (lf 129757942218856) (lf 10537246859)) (node (lf 11142328850567594852390) (lf 6715371533333206204444) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400389) (lf 1004410478170505224) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445950943320) (lf 93467883945996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 9003056061838852423768) (lf 14429642899)) (node (lf 1515577) (lf 8043564134837543878696) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 127550328922148) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 1062952873400696852) (lf 17248821441) (lf 17248821441))) (node (node (lf 188431) (lf 1008913531397734458) (lf 188431) (lf 188431)) (node (lf 103916332482716) (lf 837764097012875308) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040927463) (lf 1004413780731969604) (lf 16040927463) (lf 16040927463)) (node (lf 3375413) (lf 1062952873400696868) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 111062620389426) (lf 4764917767)) (node (lf 127554691580040) (lf 8855193839290336739344) (lf 127554691580040) (lf 127554691580040)) (node (lf 1810629) (lf 8265123235300205346880) (lf 1810629) (lf 1810629)) (node (lf 1657395039200706664) (lf 111059801817096) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239499) (lf 107212048400400) (lf 8560262125584258891826) (lf 3154239499)) (node (lf 102816619585683) (lf 8855211860285916020764) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834326425623) (lf 801717705861644300) (lf 47834326425623) (lf 47834326425623)) (node (lf 1130536563082215610) (lf 8560117989505461846028) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 118759605141640) (lf 1080958479508570156) (lf 118759605141640) (lf 118759605141640)) (node (lf 1531963) (lf 8043618178033072422952) (lf 1531963) (lf 1531963)) (node (lf 141302345474265) (lf 14966734898) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 11140382756) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 1008913531800387648) (lf 1564815) (lf 1564815)) (node (lf 106115557171361) (lf 963864886579478572) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032745) (lf 945866978798223434) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 1098989367538040868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907719) (lf 3391869) (lf 134152767569976) (lf 9731907719)) (node (lf 129204361715851) (lf 7895990169053459496976) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714439) (lf 1008919574282502222) (lf 16040714439) (lf 16040714439)) (node (lf 16443662515) (lf 9002857859474782650376) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 8560280143281303289912) (lf 1224996691971784716)) (node (lf 7852154901) (lf 8855301932278463594524) (lf 7852154901) (lf 7852154901)) (node (lf 8120967257) (lf 105015306240020) (lf 8120967257) (lf 8120967257)) (node (lf 974959) (lf 118753161674772) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 1008901980485607470) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 927833890268758056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 14765514844) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 11945787428) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 113262784872526) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 7600896323561772761134) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1062970465587028060) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 97867675353126) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 9002857875967457067046) (lf 1138823)) (node (lf 127005875314855) (lf 123156242071648) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047012361) (lf 1008901982096457774) (lf 7047012361) (lf 7047012361)) (node (lf 15906726061) (lf 1044909887320129544) (lf 15906726061) (lf 15906726061))) (node (node (lf 7453250302387237781643) (lf 13087211555) (lf 134153707094086) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 927820696397660176) (lf 130304812884139) (lf 130304812884139)) (node (lf 14698602707) (lf 74773166194696) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 882782497342259212) (lf 7986667575) (lf 7986667575))) (node (node (lf 945853788618670227) (lf 981877088682983464) (lf 9002920942854914785348) (lf 945853788618670227)) (node (lf 93696104730989123407757334) (lf 7084324435803647606824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 122607492284452) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 891810587452260372) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084556) (lf 107214598504502) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094009373) (lf 8264925065921484406828) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1099000916571226162) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 1044932977064558628) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 6936804527508742930474) (lf 4630618117)) (node (lf 31338833158153) (lf 8855139796094808195088) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698537163) (lf 8855419042361449857082) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 8560036922513145774088) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 927848735286345744) (lf 8117396152626348228658) (lf 10537279629)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482309) (lf 1004418174752014344) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445145505848) (lf 101164465455116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 837764099630121004) (lf 12416376969) (lf 12416376969)) (node (lf 35737953558569) (lf 783718702461075496) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 14966636582) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 972885277557686292) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 107214866939962) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 8265006130714777223212) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 1062957271447273508) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 127555295051826) (lf 11208302727)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 1810573) (lf 8855446067257749012544) (lf 1810573) (lf 1810573)) (node (lf 16175177961) (lf 127552476479496) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745239183) (lf 774708756574732316) (lf 8560136028093227171896) (lf 11745239183)) (node (lf 1089973376620322978) (lf 7084333436405832597532) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 909804096918732812) (lf 119311441748167) (lf 119311441748167)) (node (lf 68726792364093) (lf 8560181039900245147660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 94568939749420) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 837761897989619752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005191840) (lf 12617244732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408145) (lf 909818389160312868) (lf 3408145) (lf 3408145))) (node (node (lf 6509830173) (lf 105564055994432) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 8855446056262632734764) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080992019110461608) (lf 990902975072010314) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227973) (lf 990910671452045348) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11342585993) (lf 3506557) (lf 120958896275516) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 783705508053106704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843407) (lf 981902374833176662) (lf 1843407) (lf 1843407)) (node (lf 16846315699) (lf 9002902895471056437256) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 1080971123422527516) (lf 9003074058645175894072) (lf 9731956877)) (node (lf 3825508373) (lf 8043708243428550230044) (lf 3825508373) (lf 3825508373)) (node (lf 1843417) (lf 105015977410580) (lf 1843417) (lf 1843417)) (node (lf 2105595) (lf 1044926379994693652) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521685) (lf 107214061633582) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362575931) (lf 963862687287787560) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 15571083368) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 13288128548) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 837765196524503086) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 6124949611188743929864) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 118758396592166) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3342685) (lf 9003056034351061729318) (lf 1204363)) (node (lf 6715398561535624495238) (lf 131952335093872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159817) (lf 95665834098734) (lf 7047159817) (lf 7047159817)) (node (lf 15906676909) (lf 801715503818375176) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 756694357259911184) (lf 134153975529546) (lf 24740957921293)) (node (lf 129754989961386) (lf 8855446040869469945872) (lf 129754989961386) (lf 129754989961386)) (node (lf 14698569875) (lf 747672311309844488) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 972854491231846412) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1080956280485314600) (lf 9003074065242245660740) (lf 1237015)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 122608700391460) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 846777889042399252) (lf 8658034801) (lf 8658034801))) (node (node (lf 990895282853224588) (lf 878307492936286266) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557187757) (lf 7084369473998944649260) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676933) (lf 972878680957845560) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 945857082320945188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3260781) (lf 8560172049193664806954) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 6420223621556246741008) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634058124478159274122) (lf 7896134310629814681664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 7231889363602151653384) (lf 16040714415) (lf 16040714415))) (node (node (lf 11610988677) (lf 981891930814890000) (lf 7969840214434912895026) (lf 11610988677)) (node (lf 1071961176664260774) (lf 756690507358601244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134154915823812) (lf 1062924286098661384) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389615707) (lf 111060070252556) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563942537) (lf 927836092177694764) (lf 14563942537) (lf 14563942537)) (node (lf 8120705081) (lf 8043600163634562908200) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 972868785353195558) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 972886377069330452) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 7896134299634698403884) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 972886377069330468) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 107764488110136) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 8043555114444149587984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970471896088716) (lf 1080969472007602240) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986913395) (lf 7969795155348894924808) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 3825623077) (lf 783712105122873372) (lf 3825623077) (lf 3825623077)) (node (lf 8191327264458147414166) (lf 1062926485121916940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 8707908114877520871436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 837765199141748782) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 8265006128515753967656) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 13288333382) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 1044926379994693668) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 963883580894396494) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 1080958476891324460) (lf 565315) (lf 565315)) (node (lf 131957033566376) (lf 1044950569250971730) (lf 131957033566376) (lf 131957033566376)) (node (lf 3162439) (lf 1044956066809085988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033271307) (lf 3408255) (lf 108864805060676) (lf 5033271307)) (node (lf 33538124898341) (lf 819734305072136208) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174932113) (lf 117656066654294) (lf 16174932113) (lf 16174932113)) (node (lf 8121131123) (lf 8560280116893024223240) (lf 8121131123) (lf 8121131123))) (node (node (lf 10805715085) (lf 107212853706780) (lf 8560172059089269456956) (lf 10805715085)) (node (lf 7852236837) (lf 8265123215508996046876) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357961242) (lf 122608834625556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 12616957972) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 878304194132918326) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 981877085797302312) (lf 4094124077) (lf 4094124077)) (node (lf 1597603) (lf 16375513183) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 14764703780) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 117660831416406) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 8265006131814288850990) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 6936606350433440595976) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490127) (lf 134151559610406) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p30301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc8e451eb83fa47aa8d8c1db236146463949190a38717ac8e151af8cf246ba8b7c3df22dd14b60f2852ca2db07fc8b6518d876a46328cbc53d232d458e1e09162857f0f0415f42c587820b1223ac54108e909ce0fe827284ef07f413b427583fa09d2283c53d0a0d10fe1f5843e864f0efc193432b877e0caa196c3bf06590dce1de837286db0ef41b6436b877a0daa112c1fb044908860fd8220844f07ec113427983fa09e285dc08d21750b560ff82d485b307fc16c44a387da128a10fc1fb043d10261f4840889cb14fc27244e38a7e138a270c53f09c10c961df832486530efc1945141877a450216bc1ff05ad0b6e0ff82da84f707f413d440b87d2102a203c3e9080d100e1f48402880b0fa420244dd8a7e137226fc53f09bd0f561dd83d487af0eec1eb43d387760f4a2abc53b0aad143e29e850e8a1714f428545098a7a1422286c53d0a1947a61f49208a3a707f48e9457f8afe47a28b5c53f22d5460e0ff9182a2eb0efc8ba460d83f6183290fc87110de1b7290ec5990d11486e02d82228583087c11285b90581486622b82a0a42f3e143688f7e8eef1ddc0da52158b32175c909c56f0d111e564308794902320b440847b590c21ed2908c6370cb9483e0b18194a41b078c1ec520b83d20f6215dc71305760742904c0630b7e102a903c0df01b600a2902c571003a088a901c5330e52151a900cf0b20ee05e476251ff82da034c0e851fd83ae20bc0c187738fa61dca8f6c1dd23d947ee0f381448a9714cc2a551f98b6a176a8fbc6330c6216028fac3bf02520c928f9c82710bf218442f51f18b6a175a8f7c3ed07ce12fa056c161015a06528f6c5330e52151c8c983caa3d70fac2fc8580a3d315c400e822486df0ef41b751e7836e07040a2425d8bce01f42b0825d10721e863e287a0a3cb47748f1c1df038206628f0c0570449477e2de85b90e2547760ef8144a3b70a4474851d982520caa8ebc3e90b66101a8adc1fb0b6a08823d2d15b0f49475606582b286e30ef41b8419b82c6066a8e9c5f9012a09e28e8c7170d061b72161c3c10585473e1dd81e307a5472e8e59118a39b0afc31ec63d0c72160288cc1f700fa097a889d1cd2232105c889479b85121e6a8e6c41d0822448a1edc72f07b5472e8ac874ca39304ac27051c7806e46fa8e2c1b70382051a8e1c1f70106097a8e0c66d097546fe2c683f08f3716342f383df03ee01f401b825f0f360fc23edc8210fb546f60db81c102991d9e4108766a287167434447698f8a1da23cec5bf22851d6e0ed87250a6618ac1dc80cb069e208c414887d109e1dd43d2887b0eb621348dc82b301de03c4325864d04ae169c024807d0056179c2c1825f0f3e1e7441088570e8620cc3c6800b0ac208340908691036a1bd40a886bb06e146ee39781ef07b146e631583b901960ac28dbc86f10e221228dac62b0c0a192a8d9c71d079146c629987250a91447e0f683d8829f053c2c9858f223d053e7db858b1f71052e0a581b9029d46be08a84a2862b0edc18a5191876646428d6c3e900ba038c20551ab8a7e452c014815f03a146a63e391a790fa1e928d2c825234721c43b651a18c9a456c3fb422383f6088a8a1c1fb2285467e1dd83daa33b055c280519b8c5619328ccc62b040e0aca8cbc6c5093a142a8cac53303ba46442a491938f9e20ae416882aa32307741e6518f825207a41a3814ca31b1b0c0ae83548d970ef436586310e2514b629d852d0aad462e29e83bd0d9a1c4a8c1c679022a0b62435c0d7033f07b4081419d833a06dc0cf47818ac2460c307474b8f0221ac3a5518981fa01e28c3d1770f0520f6368860e8e7b1cf441e860aa30b15848c1c83b10d220c28c0c5e50c1545fe0f481488ecb077c0a447418fb21d043b2811ca2fb0d7c0e8517b8c1e45e63eb917790ae20f28b9c18d01f6030a3cdd1730f3545d6351813506511fae3f5917390d21f528b8c7eb10d21dfa8b7c59100760fc28b6c6770d9a0b6a8b5c6a3026a13828b4c8450ec9459e3f588690e9945960dd81b905861c2419551638c6e0b0a8b0c7b110fa216a308c089018518362da8245063e017c112455b8c22156c306515f8bca183a8aec3c105811e3e2a0863f08e91d263a4878ea2b721f442347df90d21faa39ac7350fbd4566434879a901304ac0e847e18e82202239cc7390fc1455e3f78857100d455622990708fe71c64326478b90d61e2a15ec3c105791d163a287f28f1321a43c4515390ae1e728a8c0f3229f20a48a6c84f0eb5452e097813300514526098812d0051451e093812500510f661dd83d8a28b032c078514380c608928a0c3a103c60f621e5c3b3079544fe89f833f06620cf45a2513fa27e30941998b62a27f0cd41a08b3aa27b3abc1479030a2773a447c182891ec942ee0fd82b504e53e261478eca9f0f1bf437d83e907d611d273ac40f083a106473a420383e6080a17ac1fb0ade0b4411342dd85ba42ec7c48fb105be430216ecf8705ea0b741788f98a26f44dc17a82f11f0944e637f86f702c60dba7c4c2e305f23e2286ccf7305da412a85dd0d91f0f42ec17482ff1f0d42ee7d482e5217544de7b882ff20dd43667cd90b505da436289ac05b00be0742742c3490252052a6f9d1351be600ac0178e849be744d470680351be544d60168033007237d2143c287051a3d92899c1dd0791) (ReplayFast.packedGroup 6 0x4640a9531ba44a151a264c7c502ae1afc0da84c909fd4c668d18184a62f077492d529984ee09cc2fc9298a62b203c4135313902a2092988c3cb030a1dc43e7530f819a03ba986c72d24154c2e396911ea5ab055496a51998c5646643d2864aa613057c0b08028a5ab0e2496a530780de00a2982c469082619323bcd14d0ef14c0e40a87f8a603211c32552ff8b9a01ac8d952ef8c56032c4118829234e453442691b925de03ba97ec75310854bee34d871288cf18bc23352f98ce61c4a97bc1e325eb1cb41ec52f38c5e0ac2978c1e303354bbe144864aa5db482422f52eb8f9e20ac2a552e9806e0292973c4970a161c0427052e5819618ac8da52e3872a1c741e552e18fce109296fc0cb01dd4b7628c92db8e36152294ed20b04c21bdc37d837103864a7296cc829109a453441191a7019618ac8cd886f046a03c294ac39525294b5e3818370a5ab1b041ab52d38be609d2404c53f10114b4638e92cf87961b7c966c8450f914b2e3f48828a59309641ab52c78ffe20e2962c80f09a949f60b2927ca587059493b524da49a192a960c6f70df6143428591d3093e481c8ae52bf817a065a913c725244e46c231cc2bd058618e413c52bda29e152a95dd1a70ea94ae60e48144a56f07ac2ab52b5a2920caa959c0d108d1497e28c925ea52b075494a52b18e5a21e2957c6cd0a1d21e60f48878a4db1464302871b03ae49b42a4415382a6060a92fc1d7013e46c492f882903564534077461b8c361602956c69702461352955c0772553079c08152a782520ca292ac62924a94a960668469082e1932951c72f03de21e2950c0cb253f0f2c93380eea53b09848ae529b90a6192a94cc16f0a1921e61a5919e8ee71dcc43c529782ba1b0c1ab52958a32496a949c1bb0392051a948c05704454a3e21b8508a51b489c2a4528b8b6a088a944d26707954a1e0b2850ca50b18a4233528380d603c2940c1570a2e49fe35f8500a4fb10dc286527ba30e183a92fc1d724bd49e6060927783be065a924c6c110fe18ac12c8847234e1eec92482b0a4eb050c8cf5273886e49c60b786cd0a19193e38484e28c93193c3728648a4df0754935526d904a20a4422884d0dbe1bac325526b8e4e0f2a934c0f124cf1d743e7526581ae4572931c729079549860bd8f0ca4bf46c492ed1a50309496e3949257079549660a581290699495e8c98548a4ab033423352538b32176a928c84d0c99493e31483f908d1214e3e88852a49b49042a5524b87f21092924c1ab06ad491e8ed8078a48b1734314864ca4871524920c82b10a148fe3fb8754a47b18dc8ae523b8c7e457291cc1eb246d48c627b81eb246148de27b8556a46b18bc15952338b3616cc2ed52318a56155a8d9c0f1236619323b7d14d0edd48be3f087d8a45b0e7c16d522b8d7e13fa914d1b70dbd05360e4814ca44f1b7c912c8451049488e8d89221a29e03c23d0c2351f010f6e1dd83da8efb1e843be51ffa0da408482f879b1d6d476e029805503a147663a1877aa3ab165c2eb51cd83d2467a8a8d151236146fe0da8838a36b03bc32591b38ebe214a8cec0af0051465606680f0a3133b1c8578289205d45ce426864aa2cb18dc15f51338f8620ba443c1150cf20b6a442c6dd0b161b7a3adc3bd0eb50aee1e082ba84bb07dc12e42c183f60b02441c3bf23b122061e091cc90ff1c648da483d8b1620f243ec3b3232921ee29e91fe90e30a348ed486f87724752434c3b3236521861ef91be90af14d48ce484f837a4592416c03f22e5208601f9188879b0ecc1e642b187720ac212fc1f704bd10d61f18434902f07648a245498a66152218bc3b7062d08360fa820c841707d4105420983ea0822107c1f5041d0ace1dc82b2855b0ee4156443187c610c2189c3b706250d4e1da8352855f0ee415747d3876644ca1e4c3b307910f1e1d983c6878b0ecc1e243f187be0fc2249c3e509250ff61f083fc891f0f94247449187ca1242280c5350a01119e29c84668eeb1f4c3ba47d18fa61f423e1c7d30f851ee63e987b88f5b1f4c3d6475f8fa61d7a0dac82d03691dc641687708fff20b43ff47c5905a205a3aec82d0eb9002e3e2800a8f0f1f143c347538f8a1d4a3a1c8210e851d464108750909b213c42647fd909e1ff23f4c84f0fd11ea642787a88f2f213c3cb466790c2199a407c861101d1f9e43087e6908b21c4437481590e220523dec8710f791e8e43887a2906b21f441a474790fa1d1a409c87d1025203643e880c8fef21f43fb47bb90fa1eea3d8c87d0f612076422881c9037215c40d47ef90ae1fba3a7c8570e9d20c643488308e6721a4399480390d2200a37ac8830de9216644386f490ab21fc37a4839910a1bd241bc8810de920d643d86f48d33216434c466790aa199a2b0c8350ac120ce4198560906320c42b0477d907215823bdc8370ac106d63bd81b48ef31de40da47758efa06d23a3c7750369002e3a3800a8e871d0c005473f8e7e002a39dc73b00151cde39b800a8e671ccc005476d83ae14cc2a4882510e21db40aa818310de1b0436e882310fa1eec1778354a41311ac21f4355876a0d521abc3b506ad13fe29a84fe89a714dc26944d58a6e1352234c53908d110be1f1842e88670f8c219442d87c610b224ac3e50929151e29985468a8b14cc2a2520383ba480a1edc1ef07b547860fd91e0a393)) (q (ReplayFast.packedGroup 6 0x82a104c3090411387e3de83549c23384417682ef1c19384670883031c3d50462af8494a81f0d648e9540d8ed204729f4c56f04494dae13b856d044536560a0813b03a136160b2850e9b070d6416d4d5980fe35162f284309a87179c14491189a170c641124cf78b4e4daa679c31905b133be351938c99cf00f42ca83f08ccb34446a1866519ce0b941758cf699cf33bc17e8d849997051c12481488ccb332c6888d591a86199414d93e88ccb19946738d0b05d63652673c595007a0fc43ee87871a8a33bc673828319e535161758d450506360a9f4c3bd07760ea2988c1d52621199614a93e88217042c3324cf38b2a00f41df83bb04060b7c114834d19e5360e2ca803d077e0eec1f887dd0f0e080c17b8229069a360a332c6650929502e9fd88388c1f179c30754098fa2219aa01c72307994fe61ca8bae9a87350c6885187a30e210430753f58f12082a9f6c5e70c154f5e0b9811ca7070fc48bc860aa30f1f6c8b74d799a6a080a6bac59727e935be1de83bf27c9358e00f82d49a8733a41de83bf06060b5c3378d7c9a6b4fb43c24cf9851e080a41ec5e71079331e03f84fb0865328e8c3860a8e0f33e422987071aea344469a82290476328a383cd750e0e5024688858904061dfc3c287830fbe1d448bb8cc70e0e33e4a048d111aea16246658441089e358c6b7915f0bca4e0a663cd7908a233e2383ccf907de344469a8d430e0e331a6a1cd3504fa364c68882811a85328e9eb8ca299f34fe467c8d34998f34d413e8d931a22331c14194028e0f11742258707280550266888035007a332c2298d58a80f01fc2184d75a7f235d2a02c79f0ea24f82a01cd3504fa364c6ac8d791a8611741408ccaa7f30efc69a83c122b6091c0e581bd048a05129fac6570ba937362f5877d2385097e8ac825e9b270ef41df83c104ea4fd41394d8ba7a61e944374d87844e015c12a4d1b8aea1a2267ccdcd1b16346c6c382eb19f1362e68894031b160bac6744d8b9b9a4fe46c5840f1b25500e6e682ed1a9937361de83bf07820b5c16a856f0032089a6c5c3bd077e362c9f28dcca80301f405047078e0e0ef438783bf078209f4a00856d0bf6089c00b8272a8030ef41e0827d050609d46a153ff8bf2025413d53fd8bd610c23a5c74b04054fee29c80d103694fe61df83c127ef16fc0318226a7eb15b400b8226a70701fc9c180a4a7d701fc9f553f380b210229f8c0830bd610ca9f7c07f01494fb63ed83f0a7d71e143a880a4a7d30ef41e093dca7cf072c0de8144a7cb19bc16b53e3a5fa02929f0c07d01494f7e3a78782a7bb022413953db8b6610229ecc6650216124a9ebc3bf07824f5602b821ea7a718ac32553d1871e21a29e7c3b50d8220d29e6c727253f076494f53cb83fa07ec15f52f98cee4be29e4c6c10dbd4c9e0149207264d4f1e0f5812b0aae1be427153c58d1a13b4357446781a2119a9e1c12b028d4f0637c87090cb94d5628986bf0e36075c96e839b26a94efe0f483d2a77b05bc366850aa6af1c6c9ab53bb81a6035401453b982c2057c983c073260d4ede93383cca76b05543608354a7671a8419653b18e36144c2a453af83ca155a9d6c72927514eae1d283d8a61f076c98753a983b6152a9d3c69702460c5a9d2c2c30c721bec8a053a38a3206129d0d0930822421a9cfc2371f014e7691286e0a737391c835823b1ee14e66413882910be213435b86ef0c8d49760eb81570a2a49742a353979d8e0a3c7c053959d6e0a3c7b84bd58b922e0a565cacb17aa14545694acb8a26146456553938b922e3263fc4ef09d231d42898c7ea7233df4852828f1d854e3e30286e0a71b04d4272538b8d7e4a327c4cf851f1242ca9c4c68d0d654e1e089810f03a14e1624b84dc986f1b0435f8c36a707145c2195381877a058c0e8537f9ee63ae41409022a683048c9a0537d8baa09428d4d1a90561498e0ee9262a6f70cc453f530183b246e439391a70f8e0f322efc835260117762ee85630bbd4de621f845ea6ef03340e99375a5ba4dce8a780eea6e3048c34b81b50f6e0c5210cc0df04320b0a39fc2cd05961cfc3f084948ef31de4077536f807e030a9b6c49709c14d969b2816905a94dae024820ca68f18fc9a35365a3064d9416b53698bee09e29b3c6bf0dbd4d9633b850aa6c71ff4414419b81820e8c0cd53618a62057c9ae819901820ea29afc3250d3a0b6a9aec15f032d4d6e09a84e2a6b304ac27153578a8e4d5691286dc8a5b13dc2965353819a032c604528d8e364a329a8d20705854d3e1f683eb0a114d3629883a5269703040ce53498592412a9a3c0e305854d1659a89251252059495f92c0a687058c0cc519d8a620704093812524ee4afc8ce53418d2e0c5299fc43b267b05b4286533b829601d48a38148a60b18a43aa875d0fee214498253398e32074c302809f23694b1696287faa66f048c34b91bea66b05a40e8533389e6138a998c6c10d7e30e2997c345233e4ca637c86fb26511dce3b98184a65b1494939532b8a4248da913c52b246d45ce302871b2362489c41486eb22e51db628c876ca64f098c8ae532184220afc15e8709264d085629286fb0dee038c21b82c308ea141c10a821326414ca610882c3264f07241955325892e45aa991c5bf00c61022990c49708114a761cf929ca63f098491dc0e324754c763a987dc82a7) (ReplayFast.packedGroup 6 0x109a901c38d2405545e2d683fc80db01240365515826a0caa9fad3f50efd544e0b983b081d7453c075420b8b5a082a18bc7b1062d54467a382eb219d53b608894ecaa1f0754a86c39510d14f7e29892769cc71104227850c800300d400093df040538660ab877326cd38467088e1905d6398aa85d1710865542601c8202aa0f13dca6d538f8a3249f4912938e8edb1c6c3b65505880e037c15e54bba9ea018ca5d5503866a29eaa80c193076153fe5b0833916853e3602f82249ddb3f1c77682ef1f19539604394e4a9fb221c19654fb8e425322a7cc49b005153de0b78372a9eb018c11154f38df621e2716ce111c5953c61e494090d6d505634194150a9539c673d8e751ce118e60e18639057953be03084d9081153b61ad82daa9d70b24a4a54e98e2e1a0c35954e780ae0154196543b801a50eaa6ed4dd174e0cc45dd4f5185de3d42a72c1870185534e12485dca5c30d2c2ee524b83ba534a3f2c68d09da1f92406d2e10ff51f961fc924b09aa20343f254dfa9be2c62965d2cb0a95538e35b87e98fd2218a31cc35f012218e2a70c35f04f1537e1fc8b1aa9bb0cd419f8b9ea9b714aca3d54d987f21352a6bc1dd09de534aa6ac1c90205480e90191930fa5534e39492eb0fa553460f6919ea99f153424354cd803e030aa65d38709455326277874fa896152a053c74f0f19028e34786b68003029c00080a2a98f01648eb51f3a3e6152aa62c85f1095530e06b82bc975f530c1c78377175d530e5d58383177952d6a5a8b20a98306dc0e18102a97f043416c54bd80b2101aa5dc63f21a952e623790d4a96f2d941ce8ab2a96b172459154b3800e0292a32c31928ca342aa58c01704ed52be0488276a95b0adc13a54ab82be045a036c02f00d937361f18dcca64f4f2c99353718a6e4dc212ec28904b952a601d83f0a717144c9c54d8b8c56362aa53d397215d4e3e38c938ea747075c9d1519d83724672924c38724914a860ec92a08edb0e0c3b6548582225212a36c51528d933e601a8cf8a94b00dc1f853fb87724fea95fc531257d497e1ce925ea4b7076c92d5499848e5262a51c72d233d4e36351938ca8270e449374cf7846a33da9e3c12928254ed627a93c6a5c70e249da52dd83aa4b8a93ec1d725b9471e294927c87bf0f7c8e347d38e521f4aa50d4a1294626e41bd88fca9470df41ca88e2a94326744ed838911c9527e0ff81fd075252761d8949b82c60dca9adc6a326b552662cc91f8a92f16bc2d88712a757078c9d554918a4e5242a4ac68f0629506e1d182612835524e2a4936308d1524624b948f82ca142aa46c1df028d19ee38487030cf647daa45c5710ad21752a44c5cf0b92247aa43c06108094e7e0e081b9032d43562db8406a19701740e84f4da7363d0e11e939e9e373c6c78c82e51ddd3c6e17e82e71f253c5e78b82ed05d63d0a78bcf170606432a6d0cda121aa0c0c78d4da185da0bac7a6474b8e0e08bc1158da080db08b43a5806ca90b071c0e29483a5f20b6aa40c54101b207429c6d38d026a12a42714de789d6379a403c81b100d0c1e1648306a54b18a406687cf0f9a1d743ff884d254a03c243ec72910f951fe30287190c9551f6066862908d151ee0f7872f0aad182e6ac85e508c233c43055479811209e299ac1e710f64c1c29e9334a85718a4a15546d82ae47a29ecc1db276147a60eb81849bcf1c849c44d1786060bbc68b4af79a6e06fc0e3946d28f212bc9ec91e919b2376c25b819719da379c0bd853f0a7a15042208af71ba94f6622994789b1f131c9ec4d299b1e0bac6945479a8da517c69b5477868e0522a3ac53f0a7a51ce33684a2a8e319bc679546f8cde1a22a36d46d096a3572a36c40f1a6d504627d9411198d51ae2f28008a8d3001408e4afd8a2e2bf28f4c4131a6f14fc2a08d6123d234daa33c1cd037e051aa32c01905b116962d285a31ac214fc2a08402a8c7090c8f05461811209da63ac4c718e9517e209840f1b6945460ed915099130b641b94b0d99122c323cdc34f0f3532266448515191d4c761f8931d01493486a218d20a8bb1624101545b8be609e2246c733091a20c2678c643090d338e67882ed19c5516629d853f0a7a320c2748c74a8af32dca218dc0a8ab32cca218dbea8a703340ed92bda57a03c2004c4fb07c6331c3f887450fc21dec0048494a8a317cc310544fa482192a085c4fb0215360e3378d8295f70a249f0931d10c12bde27d8af707f22beaa26c73b0fde3562a25d1f30d6d012e0258732a8931fac43054478bca201c3f087ef0fb210cc0008860a88b179427d842ca88714fc2a0941ca883041c08e483d851220f2a1fc575094550f61a783aaa37f14f42a08741812a17e421f44cd8cde0b6a232c033020e0f943a091c688c7133c266846508c646faa1dc017018550e61ac83a8a86f14fc29e91aea86b14fc29e8541080610142b68017087d50ce1ac83a69af300f46bc52f381a24bca63bc51518ed50c60eb94290a9146a6068862f235150be393862903b250b692883cca8571c948d89429a4821932a13c74f0e7550960d1854aa8471c9c1e35251a4a21f32a10c1dd0e521afc289838f27a2507e96686dca35f0fb48d7541d80b21012370c71b0dc1506e366816f06e14b3e38e86bf259d50662f293838b1a4e0aa0bc1fb049950568f986b2a8270d24195420b80a2))) (q (q (ReplayFast.packedGroup 6 0x417c20e8e469c07380c2078e08a01b214caea4f5f81064ff26fcc27f1bf13d4e7488ee502f63dfa732c05123b138de8a391fa9c670d0c19d8b9e9c43164c8594e1b8b1244c211bc2371c6638ac70d82331c4138ce7198239045638da719ce331cc908de7a9823d046208dc7af4f53a01a3d4c11a8fa4a01b08ec116900cabf316342c38fe2abef16242c78595223957d62dc82229c6708bc71955f385063be2af8d02d05064292718c7a11cae38c470e47a1abe21e847a755f1847608b47fd55ef9cae08e470e4e31847608bc71855ed9cb257ae70e82831c75423e84790830822394aaf4d08f1ca6105c85155e7a05e41e413f8f80a7434e8472b8e4d081e392a9d0d3a1082e107483f54ffa9fe2e22af2cb5f15760dec5a8557faafe13b42778b72a0531794814527b851e49eaaf1c58d029d49be84490950822396273ace7524de424c2069086a4df104c20c907e9ceb423c841840f21450a1e143926e9ce339c473a95e19cae106c84355dfabbe3e0273ac41f1cea392aaefd02f050642ba818d02505063dd2813cf770506409a143c287206209fc7c1526fa04641ec1418f72a4a31c9c928926eabbb547c2e49428abb7172432655d98e4e0f32aebc68f06255756393864aa483490432455d3a5d64642ae8d06721461aa48534ed788223b5a926c7252499573e0ee95cd8e52152c8c99262ab97214c93555c98d7e055c28b84fea26749f489992d4987b0ddc61e55478b3a51baa0ac49909e6551a965c7212829379e39084eb23e6379a3e1c1c10392025c8a347b38f6652523dcc70f0e1a17d413d92cb011a07421dac3b50d1e0cd416488590f721f0cae3d4952b8b06a41aa5225a44a4742ae1d40929d1570630e9588ab7f07f414e55bd87362a42addc88719dd387e028820c98630e3c61847b39c3e1eca1c0c38107062bca943c523250d56e61c783831865438639190e0ab6f1a0c38b81d9067e4f44a0493889f3713d40a44c27866a309a575c51315d53c7e78f90b505d63e6aadac1dd0a9530c61c18c30ab6709541268071044d03ae07585488e9f1c8434684eb0e9d56c642f86830d69540e1d5829e97d30cc45f4537ba6f6540c547537b867e4deaad7c68f067253c2a8bc0512a2d524e38d9492ab5b076ca7d55ab871e0e3451d557988ae51ea328c6512af129f63468a7cab53149425184bea637103c77650e18e2e316a86ed0e121da103c86e4f21881e3c82869c51926353d2e7a58fdf05d6434aad3c267012d4b2e0489598884b4b2c21255a58b923682ad1c5730af21902ad0c66f05b1567e28a8c52a9e31c8ca78559d81aa0192a88d5111fb1566e1cd8c60ab3317d413d55978b36554aacac1e1016a040aac9c01f05b556462db8402a9ab06e4a6a4c5595e6145462a558f93b21a0c4ee558d86ee0e341c78ae8ab170a8415283a304f555c63379570ab1307f41505587ab0e562450a558789de561aac4c4e913f9561e27689f6aaf3165caa95425871a0e3c5874ae1871a0e3c57047fb8e1e1c0c38686fb2af111a61fc84690ff61fdc4078823284a5362ac2c087010a0742021c043018518e6387870d056e0ae431c517d8e1e1c34ab3953322f9560e088835b05a9560602e8406a2271a341fc911309a955fe5c284e916ed55f604881d0aaf74904a8e5579a3be089a63ec4ef09d231f2abbc2db065955d627795568cdb12ec261866d0d1155ce1f683e7097155c633c84beaadf07f40ff89c529ee2672ab6c11f06591ba634187210dd155ae29293bc9e2f146478b93a2aad3531435a55678bea09d2aa6c5272a995596a0487d2aac71444260556187f2152c9b192b2aabf006c203555d83aa0e341e45203867e480aa57c56f0aea1902193c84523a104c619483270262088a1b7c36d295e0dbaaabc71703ae555a24ec49d086e141aaadc531033955660fd81ff064d555e1cd85190d061ba63748546aaab16bc2eb55538b5e175224cc4f309315546567839517bd551eaa38580aa9f0e6c563554d893a523aa6dc4f129b5552e1098064a84f00cca1355498e9a0292aa3c3ed07d2137233cc1ff07da19e42c0532f868a4cbcaa2c211109d25564a989550b0125364a5894d0b013e4e1778f92aa871b0c0ae84fe97932f245ec84e917992f2627784ed179155067e184111f6954fe0668f3e8dc717242e78b208d7307f40fd94c2893312648e446b58d721b8c35a553d81ca0742a9ac6830e4254d2a9dc1d7146154e634780a30592532442d81a30f625252999c12b266554de09584f326d954d62a286e9904e209442f88450d661ba48e85533811a09daa98c0d11e7f048c79f552f8d820d4a98dd31b27913cfe1fc86971e7d54b61c7924aa84f509c052552b8e42152aa94c01f00320392a93c13506595496390868325894e766d08eed082e38429c7c12309a547f61cb91fca58b146493e839b273947f6341938ea34b47f42a44f978422093278bd1a50a8d38b63908b889b43368478b8f971fc938467088e2c8dc321143704f9785de0c0c7cb4e619c560bb47304f47836e142a79fd2c508d13cde79b8f3f081e3d1aa91c1c10659495e39492570fa55486422885caa3f1c942a5551d8e4a151278bcda11de13bb678b8eeca22706bc2344e71a22639c2a8dc41d082e3eca31cc63903a1546601e83f08fd31c3c3868709065a0d940e844278fd2) (ReplayFast.packedGroup 6 0x1b4428d566ba45e123ab34c5390a6a1794216566780fe10bab32c17b2a36201c28e554182f61472a8dc5350a6e041c248549f885e4c563ef8818886717942195257aa3e4c5426a513581a2527a81fc1dd24ad186e10282c28c2b185430d503d8e4e394a715c0631c553c5689a82269dd73bac18182ed1e2938fe81e903f082e38fa711ce232a365502b31c1432739598628f84f728f538ae2df84069c4738ac711840f1c49597e6d084131dd94da634f84e29f170d849b44eeb9dd60bbc7c5565d8c6e458cb29d653057d596e2b685650bb5596697c82d6acaf103472646758cea19c438956558d361c4c33a84e4aca7036c13c5651a3ae16ccac0806322c519a633586690e25593e12291f8ac9b074c1ce809f03091276362849cac970764b24c3930795591e0ec9282ac8b07641bc83caa46b034491a56438c5e081c43756418b2e1752b1fc7272ba70774ae9464b8c52192a9dbc1d9276e03c2b19c725275158be38f93a9104e20a442f884d0d5e46ae377864c9ca718ac06592fe9b87578472990a3083a420a296c52f03ca58cc296812b09ea4ed4b1781c502c211dc6e1963f23565232af0d5e1083e106472551ab87d2016403a91aaac7f0794297852d09ea155c37c947b0a7658cc095938126f253f41a681489fe33fc47fdcffb047208cc7a7563d828639d2b1dc4032b2258e62dd87128fcb525c2ea452d8fca14bc296816324ed4a1e94385dca9cf16d4125452daa0e14b43f2852f07520672296c52d27571cbc9d5452d8a5e1f9429684f703ca58d2296c52f0fca58dc0af816102ca07040f2819b26f214b427b86f9029251cc1fa84512c720a84038827b069a15d416d94e6ac730f9c2289589261158de0f28196ac6b47140cb56338a5e1f94b18c1c324ed58be3f2852f24ed58b6208908aa51313b4944562ba6460b0c31f9590ac4f172c6d0537983ca14bc3f2819726f213dc8e253798fca14bc0f2852d09ee541c93b86fb033a4e7c0e1816302ca058423b848302920b0c8ae824300ae01e41fa93790751588e9e58029240e015c1615379852e4de2b09c1fb0589576e009801b00f155ce0ec926aaad31724ab494d8aa9701c4aa5555f87d60f9c22f537984ca4de2a39c4c328e612eaaa6c1d9079553162e4862b298a4f12a7cc1d90e4e4a941e547a58c560acc3d294d98e3e576aa4fc62f08ce584c15952898c521c7c2e4864d109621444079288a2c345849a0542fa76e03ba9bec12902894b1e0fd85730ad64df23f2c4f70fc94a263ff9112a50f092c2da85d48fcb589c05780bd0a5e12040f2853b28f6155c37c86f708ee114c22392870fca0fa46e19623283a0164a7c91c89b8715ccaaf47e58df24d643f28dc3251215ac012857d09461a2425c5289815e02f48a3948c9b8715a42bd86892ae52efe197942e8fcb1be49ac86ff0dee1c54b1580c1016e02643f28bbf06ea0e2c1cc837f0332058c61a4bbf818202bc05e8bbf03820664a4f914707da12ea5dfc1d10292061c124954c976b1a3427694d897674a2407947e580ce2ed45d981af0fca03345df8bb1178e2f1427695b68fcb296c5318a6514ba17243f24bb397660ecc94f8a5b14c6299452f8a5d14ce14e4314924f0d7e1a349634bb586ea4d0c5d74bb397662ee45d88bb5177a2eec29b868d07f213b4314924f0d7e370c963562b839205241248e74ac5303349e656278902079427b847708a6177473a80b7017a587cb1156258ade5602b11d3c3290e051ab10c5630ada18827f8d06b1fe23dc2a8ad5150c995316a62864caa7f18a4a9f561f80b201e2b0ed085083a3952b0dc3a5223d57160e9839d013e38623d9c1a303421eca18ac7cb0f8e1ed43dd95c50629586638186f70cb9577638f95dca9fb04d49ad916b227a53f2975c72303ba464427792eaac2f04a41965615a5e6119cb09c7ff0f5546a68d49262ac232bdc6bb529b8e4e4a6c1e345d98b661762a18c2450bb944be3929430a24b44bc20b912482ff05ec0bf8efea4c34984763560f95662d941c48b48abf31c9438d8c5e960b320464785171609578e5c38517157555368389079081e41caa8ad4c50d5d53d62ca95f8a97717f4af150e18e424382959c62f256552b62fa94ac99f3163c67c52c18d8a553224cc69b093146663519514a27b16fca7a50eda69e4b02246c3e50919118e29c84628e7f0f9439f44c98a6a132280cc3b923314026835905f081e41827fdcffb04563e022dcc5b929753e868768fa1045e40227f8c22f1fe13d6e80c823904663d6a80ccfd90456406289dc23304723d72808d011045e3ea27fed00b21de08bc7d146ababa21aac35690b09ed744ecaff913d05023b22758c22f1ff93a5e74b828f05123daa74bceb105063a5ab06c23f0f2a1f2ab05c13703a13fde7be90a3045e3fdaafac0572be958260e0850a9037206c3eb5607a21e405c1178fb09d533b1c1178ea8abab41e47b9822f1fe55476aea8337068630a2a27c725289e5472b02c0d70205580e2dc8220a4871c94921864aa01b4034aec4e2f9c8608cc7174df79c1208cc6fb5601962e2c8c19c8b129c73580474082331c71580611e8231203957fe89d8283227919062db846f0c8157f60f394d5a9aa051aafdcb5f15760e4458f526ba01a49aaaeacc59067630829fecb5f16820ce45c251d983ba075c5595131a0d6)) (q (ReplayFast.packedGroup 6 0xf9c1f684c0a067027c1008e9090af4a1498188569e9304ac26f493d87d20fb4347868d130633bc4e140eba60a22cc1f383eb07da12044e781db20663d2422f809901d624f406088e713ba5adc28c8825234655acb6040eba60a12044e783eb07ce40cc4598f4908be008c00a827d018627749a789c72d860264b5a89bf03b603341f383ed0e365adc28986bf01d620a48a6911b2b1e4d5c33e84c0a2370f9c1f491270822446a7a4c1db0bfa187449e89dd0e365adc41288451e92239c9a789c70a2657127a4c5191e915ade93e93b12d6d5af69a789c6a06722cc9828481139e076c28890330bfa187449e89dd0e36152441288451e92239c29489c72b8b0e649b34f4983b61c6c2a4882523460fac1f6839d2c9a57147a48151138e1aec28750338a6240caac7c291261d40ce98285112d7a239c24089cf08ae27748198257054140ce2bd85692266267c13086892b1e40cab61c4ef13b15b064cf92af138e5afeac79354ad7b239cb5a89bf11664c1424089cf03b624f404f89d90e421524414914d261d57760358dfaa6f313bcaee5305a60a019c1f383e929164e82982c9d311664c143929379139d4c1645989d32d6a26fc0669379139e076c078914d10524c14b195379ad6a26fc31480cd26f203c43ae885129b227629bcc1d326f2239ab5dc529269d5ad631f96b4ad73267c35f92af138d5ade4e3934f11cd5ad61f483eb01c611d2b22c3e907d618d423a51938e524eb48c99644a69f05949a756b3a5764bca3c7c0e30f1d44e689c920cad630bbc9c456af962e0cfc59156ad83be4e02888c1e90e5a0d1c8cf4faf88f238aa797c011001e062c0b84ef39e5e3ebc18191109dcf3b9c17f8f1c9dcf5ab477982e91dcd5ab617383011f3143569a390d505855aae277833f24955aa61d1920ead4f16ec35193f2901b203495956a5868e47d2051c68f01455a8e7b58902ab4f05acad344258e4a17242778424aa7b2ac456092ef155d46960eb85152349543627785cf08494a3627991c89e9314640eb928c9dd717dc1b0827a9ccb3bac73246e18a3254341ca86e10f9117b62f685ef0e253c66ac2953c9ddf3d2477782ed1e315a8637c919eabef18f42c085f322b9346e2b28d1aa9eb126c25d4fb7abee53d47db85831f695a7e1d291cead3b0e6c61a569b8df64992b36c1fd00b20fa401f966c84cb15d413255a9ab52130ab4cca4506722902b4bcb5f06722d02b4ac2a501120a7ab49c0d705855a4606684e9249e4d8cb1944638772118c959568f83ae14542a4552b83b654aab46c3b70d1e20e2b45c1291f1921c64388f8305163b22a93c6a32a4d3ee682d82eb1e2139967328fb8a80b50146a1568183d24df2989c5c9262509961328880ac2711ac71550c18ade159c2ea4f31844a456c02d915c9e270bb417f83031e253c7678e82eb05fa430278ecf3105ca3c725d9c1d90722027c5d95267a4ce03b2addc34b277d55ae0aa83890309386628b8e18a79356ec8ba51c1a3821a229d1d58d07022b9a93ac1e924e94bee29f92faa5ab15bc2b385da8d33125cab546958e861a62348c7bb0a321b040aa92d507124f3c9e4888527461a4434a825caa73078cb40416982d2127c28440f3875e0f62076c0ed034a03ca8d5c71f0f961f3442f884d23561ada989c4ef0e4a54e2988c71d02ae145c98845018a924c4c28055f584023872ae3c72d07a955f61778f84a3ab58848ea55318e5a5342a14c6230561490692091b0a7eb115415252ef870604828bfc273011a55f2862c62b0e4a50a4b1950418e4a4bbcb194f3f8b9608fa79ec7092bea0caa76ac6291e7d3a5e2b9856b0ba9399677590c505d63cf22ebc5710ad2175a3d9c5730ad6175a3d7c56d0aca17523b1c1fd2c251cf69ad913d2331199e98481948bc747dc32e44959d2e41047db82811da90ed623594c686a700cc0bc80a4862f163c6518cf8862b04a41df8713065a0da4a4243138c5e54c2051c4ef0e42173c19d82070146532442d81a3062d05fe0bf8e8702fa3ae2183d2fd27c10c160fa8e64836314fc2a09682835b198424a4159a7ea080a090c33505921a3c36087170d06571c3d7885b10da0c1c18286b10db600e42c181210f7e4b8c1aa8353035a05642f38283076a191408e873d0ec5048634186c10e2e0b2419a95c710da1b6c2fe86dd0a221a3c42d86b10b0617043d7830729d2139c18283150f6621a43aa83090f6a0c4ca4a9341045e169c0d7811f036204841da86230c8a178c277968b2d1a199c418c34b22fd199e0f9803918ae2734624968f0df247249b68489189e199c28b88310ec20472b47c5fd0cb95a36a3d81eb0aae051c395806700ee03c4546568bad1651ec1a681eb02915a2e5c18b5f2d131cb432e47b3866a0b243d955c78f621eecae356878a32075c9ab5685ac66464caec56838b66100ab3bc16d2ced022e01f808aad030e9497a47738ee61b72b3fc2470bb959f60f683d2acf716642ea52cda59a0f2ab3cc5b327e517c61f5859d0be159de0b48028a55f05bc95746c58d8a1b242c056758b621a6c2c0567382f61fc4b38c81d0a3917c62f88580886b14e429a80830bd610d298ad669262a146ab33c5390a6a599ab37c51b1ae1201e29a85370cc2146c403848e8a3714d4299851a8117022c014566d811200a2b35c5350a6e1984b3588608a37) (ReplayFast.packedGroup 6 0x1396075848301d603cc0f6899f13ba239c3b689ce83db15ec01381ed253a0b6c06b801d0ad20f9c2b883ed06521a24272822529860b0c37d911f29a20a54435857f828612fa272c0d710f256ec95586fb052a49920f6c1ed25620d2c03b948b04a907b62bf926501ae0b0c27281ed003a15c4112834706520d641e9457f83da1beca6883d90bae18e42bf813710d5175e37d94d101ae0f0400e8571057a53cc1608d0b065115fe2bd85690d120f9c1f68457098113960f680230aee0ebc13c969b07b1048624180ea81e703ac07996b5137e277427289d30c525aec4e381210bfa120c4e785132d86513a090c0eb024202d4298955e824303ac24280eb0ad215dc31085310241139624280ea824302dcaaf40f3a24e03cc1d280b527e903ce079932f03c2035c00e80230aee15c49d2812124ca09e41d0857f1a160f4a090c1e10e121bec386870329a2483418f818b057503ce06b857b004e008c2bb857105b203cc9d2857f04f2499437d94d1241a518c0c9886a81e7035cb0d95952d3e1beca3182c281d703ac89380f3024214c4272457f874244e2287c5e506091396272850f11fe234c47b857b0ad223ec2eb86890b961a0c858450f8696144447f83db11e60fb40f4919f07a61be447d8375066a54d427384eb239223b2272c30909ca143c95888d28a1f1cb42bb81e32a724504a51965d0afe11546ff44e58e5a00742bb857104520894982801d0ae208a41129163090223cc0dd92f506ea528c19781c90a2223ec272953511fd13961f483ed09ce13ac26f88ec83071c7c0c1412181e603ac09091268307033431485cb236504860c18511004615dc09084e50f82064c1d083a504f2143c22a8f6a8f831f0428783470af615a44cd839906961a244cb890f0d0608047d847c1a53a4eaca9c88a10f820d1c4c948a1868e263a3e0d1b1104a21141a3899b12fe265c360838323a1143e1a3893489cb078c2b4857729465a7c310857b004e008c2bb91cf03260e8413c82db1ed60ca449a41218af6009c1f483ed11c207a4677932f068e528c47688d302424a7416d8328824323dc47f85110ad215dc1f483ed11b618841cc82010c0a45cc7e28fd311e6131c2a68fda81e703ac89380f3253a060cb5a8121019a27cc4d184e525de27ba090c0f3253a060c288812109cb14442bd802705b60ca44cb899b12fe1c5c34186c107121b7443b882b0a4a14ac4c593d9131d0ca60f4834702525a841944121ad6a139494e801d0ae20fac1f68309076e04840a8815702aa26ac4dd89a30a1e1aec37b8703136e21e4905839b0e2e1a3c8e883350d060894439886d057e217c41a82970d6218a42e09211136513961f483ed0a6614dc29c89e713c213d47a4412186124a740e9801d0ae2139441788670f82047c09188b70242228411288ae824322ac1c4812124fa285245bc3e907da26ec4db89a7066a1a3ca7484e709bd1f062bd85690d12219c1db81b50f6e1f0445b89bb136e0cd434794e909ce47ba45bcdf9144a0cd4a7544e5876e0c2494e81d3003a15c43ba811f0246139411288af116e269c97789fc916f0fa41f684f309bd22be00e85690ae2005449680790bb638c2455c123023e46ec1ba88a5134e04844fe48a587d20fb427a84de89cb228427283e907da4a8c43c88ab13ed22861f483ed13fe22ac43c44e587d20fb443c86f909ca1db44d340f38306074cb5a857b0ad215dc2b883e907da03cc4a089590a720334450932f126a0edc951894d24fa208c4528747023e048c43c894511571be427248a587d60fb40ab815512924abc49c48a183065ad40798941019a25640e9857b0ad215dc2b889071142241cb5a8941019a074c93e8829229a4a0a450c94d09022544314871925fd03ce0b98023002a030c0c196b501e6120445088a52066246a452c09f02e6008c00a80c3003a01e44528dfb013e01ac9bb892c914b577448a48a1a56203ce0c1809f02e6008c00a80c303a61444b5a85690aee188445080f31d9218144f980cd01de453441491b125462862079c09f02e60fac1f689eb14420e744528a07255e03cc9bb8a10914b074c0ab8185234620949ec92a3142122860c181730046005406185690aee188404f88a11d223b243028201125922868198920913b1dbca364691931e33bc4fb40f38e5e07bc0794183830614ac4614183917622740c188cf253a1db445741838d22231c39688bb004615dc0c18279247a06ec07941838306209445d889d24fa233a0c1c8bb113a22941cb83ed07d64abc45f81570046005406181d70a22468c422818323d2233c38d86bf0dbe1b742fe828f1ee60bbc7b583591edd1a464658d85115e1c9428888bb113a075cb5a88b70a92209442291a3104618a429c82a707ba4c0c450932f11561a444674d858e4a144445d889d03ae5ad445b8549105618a429c8d8526062284997968d11554c0e2e5912e9b0b0fb41f592af289522eeb5a88b70a7214441f583ed117622ac1db88cb0e421a3c98188c70c524d5c41188350d763614a25c8bf0d7e233a9abc72109de1512981c72d2282483498188cea60b54e48a0965c9177232c1f483ed19de22ec34684eb0e424cbc45083412222231c2e5944b0a894c0e1ba88ab024222ba893c57b0ad20f9c1f68689098137fe90882452cb937e616492e29beb37fc6fc8df4a237)))) (q (q (q (ReplayFast.packedGroup 6 0x11fe30e829e88d3115c0ca44638a9a117a1f6c817257621ba1f5c41d20850fa68a7881687cf14e447342e986864baa113c33925d5068e2e7833b2b5903ae38f94c4804f103c78040238742216200ed0211ee20a0c8364015802a28942bd85690d120074013832f066a266c011895901d6286427b87c081d700542bd85690d12289400e8027068224b49588a21065e0f0c075897b116604844678077122a0952090c1db2081009e3e088af13fe1a3445983e707da13dc50c8721004e15c435b40278b9e172449692b11441007609087c1067e1c8c45789ff0d1a22cc1f383e909ee28640ee924b2b6a379ca64882706020ba42e787b5268224b44cd83491e423c8a00ac57b0ad21a24459801d0f82068c45784f7002a009c11389fd0d2e265c1f58a0b0a26118c090838f23d9089e457868d0d1e261c113882f0fa20f740908463868e008a1eec38f067e1f4a013c01d034622bc3e084f7002a1c6c2bd85690d120f7401388651056089a1eec1a3115e22cc3e084f7002a1c6c4fe83dd0c5e034423443dd834622bc3e084f7002a15ec2b48689044e20a4426914d112e118c38d853307ba27bc23d88cb09fe076c23f847914390fae1f583ed255e5aec4db876d11f511fe8d383b90c5646e48cd93d3106a4f3c0778d430bce171c2e286bd0ef9118e0d188af0f8213dc00a857b0ad21a2441182278e3622cc1f383ed0971009e459868329d21abc197833f066a04840f494a311da008e2bd8027004500561dc88b3142a27dc34887170d0614dc00a822710b653a4357833f06821724090891b2562284200aca15054e22cc00a88b70c5e28444f3847f2c8a150446181c30376073cadb8121122a4ac4902891b248e38c2113c3eb07da20d49e786bf118d068e459801d0f8215ec2b4868907ce0fb445784f7044e118c38b8683034603ac4b38971271215c6432882b0973558c2a241a38d061c5c459838f03465ad44b389712aca4e220d1c8b309721a444fb89e729d2219443388110fa22ed40d193d089730e3c459924a88c722cc4bb8a152a5a03aa113c57b004e0cbc113897701d60cf4198892908c6265a113c32f0af6009c19f833501d604844ae8023865248b49df401d8ad215ec34483e707da00741cd839911e6236a00ec57b0ad21a241f383ed126a15fc4878121122a0f9c2bd85690d120fb40118577121e03ac13b84c1003a15c425c822708ae1154ad98ff1120d12e6487812103d203ac25c92052d42220a25cc9210af615a434484b9126a243c09080230aee03ac13b80150ae201dc95880c30c421f042439275049a3dac7c3820512aa24c44a880c50f4924e60ed9220926b243c090857b0ad21a2448a8939122a15ec01383e9068e24d249cc1210af6009c1f49681126b0b649ce49218af615a434483e707da23ca48ac5690ae2176c95885d4920f3dac483490f8af615a434484b9121e149488d490f8af615a434483e707da558c45991ed142a280c348833f0d0617aca9094e889730f9c1f684f70a5612e247fc07723f523de3179560915f13cc457469187d20fb4346868f0d2113fe46589ef019613fa479c531098123b62e4899291cf18bca0548b387da139c45983e7097215ec2b4868891c318a493548b38a5622ccac348d383820522463ca03255e26ba45fc2a505420e7c13d48bb8e4e193245bc6290c56279cb5a89709167139c45745eb8d7e1c7436e425f80fe00d42ca82810bd60fc412f87d4915f0fa41f68f48914b22947be48ababe23df2452d02d05023b0a0e3c1c70e2522863c484ce90db1fac6ac485982c60daa42ad103081e4422040cfbf081e3f62025c081009520de2ca8d78841b0b64184820c8f8315ec2b483e707da1a2425f470da2da141a36cc531097100be017858f1946080a2ebc71b1e2d151e2ca820289ff5ad44bb44cf8b5a387a231c211264247d413082da83db17f4aff412193ba07b423189cf0242239c28885132d7907b609088e70a6207b42fe8463139e1c6c07589632abe026426788b3019613960ed93730a91133e09080b711cd07b623189cf0242239c2a380eb12c60ee40f684cf269e271c28984e5127a2762272c71b0a660f9c1f68839106a20ac43685450db2139c33e84b8899f048429888e68993076c9214463824214b4473412189ca273c09081d3090622ca090c46313b21c5c2a381ed01d6258c1dc893d09ca273c2eb88550f7a4b8c163885902aa04841f583ed0eea047c3e089c30246260c26489c70a42141c38092a7065a0d2490244c981d6258c1dc89d9127a1c5c2a381ed09ca273c2eb885908c6055409087750f82270c41c87c507d2145c27f84c9099e14ac27b91208baf14e42eb446389ca273c23189c302562292231c46303461c344ec871703da03ac4b183b90a8e24f41f683eb133e4abc4e38535106e203c5da44638e1a151c1f683eb133e4abc4e3851702ae276438b893d01d6258c1dc81ed0a6a20e43e284ff24fe1ffc42c84e5139e04843ba87c108c6270a3e0c11f11491c3627289cf0baf11dc4df454787d60fb436096b889cb07b44ec8717127a03ac4b183b907d60fb429981d70a325b0c2a38823105620e49e796b883db03ac4b1862b0c5e274c23c89be824303ac4b180cb01a222cc23d89be81e702e414e40eb81d603cc0f688e707da0fac27292af138e277409096bf139d) (ReplayFast.packedGroup 6 0x8c1518897071e239244bc39b0547008c1e482a3112e081c48b8902854707fc0fe836b02c60db435d895d0efa2604499898911be075428b82a2912f07ec7aa81ff200207f41b5816306da1aec4ae877d0046225c48b8333069a401248bc1ff03fa0dac0b1877d1226245c468871d03aa24f2151d31105464b4244bc93b1206251c46b83370a2e0bb444b402383fe07f401180f32b76257c481894106da1bdc4944941804603cc4af83c9128256ec481820703fe07ec49b8949059240024a0c56b0af2008c98580f30c42256c4a0495f8ad615e4011930b01e618844ac495d83fe07ec0fe836d06d61c04a91495392a64bbc49b495983fa0a1a4a0c1fd050e24ca011d5bb0045243e341907c88ff256c46f42a38bfa02641514023804611fc2be856b12b61ecc344894112562494341895d121d25062b5857d0d1207fc4a08a232c4e287a4a0c3c903fe07ec77396070d063c4c4ac8994804746ec4a083c90ad615e40fe80230c420a1c48189571146253c38d81db25b246c493e93b10a22235c4a381e302ca06624adc1ff03f65a924acc2071ea924a61e4857d03fe15ac0fd895703d20f5c4a98689068e1a0c49982072006405c1728f628047008c494895900d6240a4acc95f004624a4035895b12b124a6009801b00f215ac2b9889f0bb624a2011d1bb1282257c38d8013003601e40ff802103fa258c4b08023018637d44b2836b036e4bd24b2c8e3013e22b24b1c3c90afa15ac2bc85731146032c0ed80f1229a20a49d484ef12a9008e0ff81fd0046004c00d807912c257d44884961879207f41c382591c79257e009801b00f20f248dd894103fe07f446689570f82076c8a28755234e257c01189b904b24bcc23c89f092bf255c466802103fa004c06188fd013e37d24adc1ff03fa240c1ce838712b525760ff81fd07060e6c4adc911004623424a0ca17128207fc0fe8383073626b401188f0928324640fd8941129611fc507895b14261ecc2e5901492b724641e481ff03f6081cb52898c88ff07f423f4941942e2504507895984fa008400992f7018625124a0c27d0ad615e432186050c4241ea3b1c09912810f261e481fb03fa530c3b149519eb63e824a6c5cb0c9925264a48383073224da4a4c95706fe26e2494c1fb1c6122e626588b88fa70304ac4476387921d8c3e98929090d24be3108f6a925307ec0fe9164920f03349db48fba01e43cc1178fa691e707fc0fe949a91c30df449b457f83b21c9c2bf48dd9276276c1c3899c914f01ac476486986fa55323b1c0e30c7e1d8a3e9c3c9279607f40fd82bd03761bec91343c98792241c46e88690fa624bc47d8961090a120423c88a712da259404f8729019a4a7a1e4c7d3125e23ec4b0890711ba25cc47083c91252229c24188f312d924a6a0987cd109a1c9c0fe8bb3083e3dac2fe864891c3241c46e88690fa624bc47d8961129225b424188a7013e2384494894992a221a447d95cd12c1241e296896d120e21a447d896111e6492a459c16327bd0f263e98013004222cc061895110d223ec4b0848312da1ca44a491a30f92241c1e449498fa6004c01088b30186120c4b688dd0132252443488fb129923864b984772c522592459c7d3125e23ec4b080b7114e116404c89790e3a592c3e7875d11c225b4987896508f21f4c49781ff12e6181445948e192a221a43e9892f11f62584240847712e6259430288e092a323ec4b081dd03aa25b429688dc929b51b44b4877d074d252643487d3125e07f44a28459050d25160fe937e90d31f4c49788fb071625823e9c1fd0fa621a423f493d83fa0a7c14e85fd01323862434c869127925062fe9588927b25e446e88fb075625143be896890d31f4c4348929890225b2434c8690a2224a44bc48699242257c3e9893506ea25e443488a7016a5702434c6c111f625840ec88690f9221144a047d3926223ec4b089790fa623740ea839510d21f3c3e387710f7625144b4877d12be0eac971893d05de243a4a2c8fb12c2075443487c9108a0e5428b86bf128347444ba493d91f625841ca81d502aa060404c95be8fa71f4c483c8fb12c20cfc4ba47d381821f4c3e4884512f224844af86c111f625841be89730e4e56242fe89070db51f4e4bc88fb12c224844af837d0fa614b44b64935818256fa498c57d0ad61a22496c5170bd524a6289896902ca49e2434c8fb12c20e3c0ff81fb10d20cbc19891f512b524860ff81fd0746216248dc0992b1123ee0ff81fb11f65a944ad49158e32181436d48fb92ea23ec4af92ef12f103ce0fe80f291f707fc0fe802311ba15f42b588fb12f20e6c4838689121f07fc78e8fb091f723eca83896c91f725e447d89078d0625d247dc97903fe07f401188dd0efa25a435f83752d0e23ce27789748efb05bc3be48ed8e464eda1f4c3e92759239e5288a4909d6293246dc5b5048e4782467c4d72645232e32986590cd1231eb538882918718dc79e48b78b2a161c7c048b39e1e3e0c1759058915f010403c48978e3a507c1e34867a1b241f23e0c92b00d623320bfc17f24011e960eb81d503a62a2a3bec1ff03fa1b341b946b783aa074c4584691839205222e3c727285917162e28e67082e43fa2e2c411081e39b22bfd2a52bb115ee0ed92e48aef399498d8da08ae33b3c2078ecc8ad31ca4ae944ff86ca0b6a25cc2951f15)) (q (ReplayFast.packedGroup 6 0x1df449d89c527624e2c4118829234e45349798289261d143e1a78023075218743e944cb92ae254c49943e7854623141f388f5079227a43178539141e008c1dc8a1f0e36143c4e883a50742253c4d886c104b24bcc3d587a910561ffc37a93a927b24acc34584cb09ce28141fb938513f1143e5078a1f0e36008c1ba83c9262e4a842898099127a28121f3c8c50546283c4f48a1f00460dd49bb8519013e4c5c4a789d1073e1db44d842a380420f24153801b01ca14b44f795a313d2287c46288f503a60f2429d83b90afa0094010857905460eec0f7872f0a1e26c436081552cc205c436781d10e26047c34583e70e2e286a165c15503a614e41e480cb00460dd41dc81f101de1de43aa8757234e1eec3fb91a325e648d497184672ad6060412d804d0596145c08d865f8e761fbc9f8450f83a6008c1e4877d073e28144a781570a2e027cb26876f25bd0a8e50f88c511ea074c1e4862f0a722254011837507720eac4e8877d0e3a0a8c50292a10f9e1f1c3e486bf0a2e026c04e87710f8a1ffc8d38845106a1b7436f8153110a4a0495992350b56197c28749f3813257024f7c72b246127ae29688c093cf49244d649e192da051a4eec0612195276619f81d90b8d274e04f929e939f078405b8531138f263c0cb4095812a17e413b49c3840a477c2da9610937f0384014437386e6074415a921a9377055c0eb8500936f076c911469b89ba4d6c34d82d893670d8c1d549af98862ffc6108313189126ae9e48e2b2331269e28f84f10aae06e49b645b78b6e58e24d1c39923a11286250866f022d267e19f95c327a1005600a95f6933700549a84265802a0992045c01501151b1600a86c493330054b3a45e3802a178a4cbc0152ced199e00a866693270054b11498f802a4c224c5c0152569185600a86149313005471b47c3802a1f0a4c3c015266919ee00a867a93070054983497f802a4ee24bdc015264d25e600a93ba8c7b005431e4977802a46724bac015267525ce00a91f6910300544404971802a45224b6c015228d25a600a914a805300540144581802a16024b3c5c92789257e368855a92bb25744af81fb1de9257649881ff12ba36841178965aafa3dba4b1cfef05d63bd24b0c2eb20ad257e772822f1e1925760ff81fb12b23d8c175900292b307fc0fd83031ea125564aa84ef09d227ea4aaca1309da27d24a4c3c9054e07fc0fd857303fa0c9409881c10e020dca4a2c7071a5a08cc68c49419d5608bc76741c7838a071a42cc1d710b11b862b386e08baf075c2eb492d872a24b245dc62b1175068e34781a2926b0dd4773492983ba5a12490c1d92079245e06696469223037caa5463980ce3d322bdc6390af5243e27483128a8f00f42a348f78e5256d2470c3472d0123760ec95d8913f1ca4afc449d8a4a127225cc08909711cfe00a82a70792481a0fcc1f90e7d216638d90d28dc315bcab846ab89da444a304c32f0d5515ee2fa917c870313a447b437d8e364b120fbc1f71b990dae1db937086a30ddc1c0430d8b1a1822155c479087d09fe757827f1d2106d6392857a81e706d428c80f2836b23bc28988f081e7145c5004023804611644ac80f28047008c4a280f2804706d4079827d004607fc0fe8393073a237442c88e4836b03cc01181ff03fa276c0da8379072226e442c88fc836b03cc1e4857d03fe15ac0fe81b51372096481a8f6905da1a2481d41b583fa408c0da832f0046276c1e481ff03fa0dac0b188fd03aa0f143e3877d141a14d44ae899906da1aec1dc81fb14461c8c347883505563fca0dac0f30792008c4ed81ff03fa0c3412c89b90efa0dac4ae8163141a05444cc88fd0a6a075419881b50f9e0f12186c1ff03f607f47f59035206e0c2c8fa899885531aec35f86c12add06d61e483b903fe07ec0fe8331216a401481b830d055206d2187c7c7234e1f3c1dc80cb03b221bc18881b485471c74aa692dd113503ce01181ff03fa0a8c0798957061e23841ca836b02c6235a187c57d0ad60d42079c2a301e60c3ca0b81fd053e15ac2b9861d0ba90c3e2be856b061e24d447e838d06a30d44344907c861f56fc060830e86a307fc86c430f865e0e3c1a881fd053e56fc0ff90d92a1e1f2442281d50e3a17f4370830f0db50d461c7857d0ad61a2448788f8861f02640ff81fd0d761b041b689ad0172187423b88ad136258a44d042a38546008c4ed857d0ad6275c344890e8547008c49d8917004624ec4ed892107362392079c023054603cc4ed893b133a0e0cadf8023122602e41a840f386fa03cc1e4830f0546008c2be81ff0ad615e40fd857303fa255c49b88e10e3a3fcc6ab8f732046081c155822b12660f1ca9387c712864f3c434c68d12a90df618782a300460df44ab89371146238438e81d92a9a355c494437d804656fc1a880c129410d4600d81fb00263fcc7b9822d00f23922187c2a307920ee40ff81fb03fa24ac481891106fa1c74079889f1fe6355c811904b0196076443482ab06a21f3c3e381b5279e047c187868b065a2432470c8e1127524f60b2852724ed24a63e787c707920ee40ff81fb03fa3fcc811904b040e0aac154835112664f3c0da868b2ad90df6495837d1221245e49a94a0912f077c0cc42a3854624ac4ae899903fe07f41b5816311fa0f24103802313b607ec1c68ff2854707fc0fe836b02c6) (ReplayFast.packedGroup 6 0x8c1ba81ff03f61adc45883cb0f9e1f1c9fd91a7279e047c159868b06220cb445440f3809a03cc0b983af0045020e1e480cb0c56008c1ba808281e7013c02680f30236541c4f2411b83a6046c50b92a31256190c0fd87b314461e840c1411b8a72074c1e4862b077207fc0fd87190236056c0aa86c12546224c16580992b1217f46c5864b0bbe214434593fb023e0c44196898c83433c4477d82ed1dc9056e95189ac8237190c08c9507123104663d9895c81e701340b983ab0045020eab9876327990136027802306ea01344668083073e276ca7c89f0810701344ab804f009a23341e480cb00460dd404f93cd142e541c4ed404d809e1df40b983c90c56008c02683b10106032c99c95071295020e38c802306ea0f2445e88a30d7e145c302922910fd013602787190efa0d3c1e4862b00460dd41dc827d073e1adc02688b5117a22c429c80d102ae1afc28b92cf0796215c30187cf0f8e1f143ff91a7106a48ac95992f30b5203ca026c77d00460dd40268517138a53e44f1404d8792032c38c877d069e18ac04189cb111e26f44e282a90a72215c215852b009a51f41fb93b507f22702079c66303ed01360ab83c90196008c1ba83b903e21fe440087fd2346205442287ad0eea1bd40a9818524564744159804d0b560c4404e866309a21a52041c3c901961c64315802306ea07c4ab993cd2a9a17fc04d809d0f9e1f1c3b8875d0ffe469c0a9881723720acc02491190f3e1d0c1f0947d1121013e01183750546020c027811b02b604644d688f10efa0e7c0e98a011396285c35f850f01e64b442fe82ac823309f41e480cb00460dd40ed81a9034204641cf89a1137218bc28c927d2926208c41291a70fee468c233815326ee48d404d809d111a0f240f880510e861e7c8e192f28233076c29983c90196008c1ba83b9111e26f44ce862f0efa27144ed81570a2a49f438d82a902324e2a0d0c02306ea4c5c28c8515034106a6011837511c61df41cf88fd11ca03cc98b415b8236013c04182a30792056c4a589ad11e2027c3be81d325be280450b875702ae03cc0c0d1a32c99056e01080830026030c08d804f00460dd40fe81db02b6235c471877d11de23f40f6938a82b7076c1e4815b0302027c96f914d105249f40d0c9b90efa28320c0c9370efa251a0adc1db0a660f24065802306ea0ee40ab851502b624fc445862f12ae49f438d938b0d7e0466a499355104626ec8d285e5106a1a1c08c415b83b6008c1ba83c9013e227496f411b809e020c151802306ea0f241dc889b116a222446088ad03ae14e4068862f0efa22f40ab851502b6228c466927d0e364e2c35f949326aa208c4dd91a50c0e180441a81198d022564215811b023216a4182415b8efa22f428a815700460dd41cf88b1119a1ca481f935505f64692027c0830546013c44d81a11181013e0ad808307ce008c1ba83c9077207c406581f90a66076c187861d2b12026407787550eae45348d387f7234620a40d4815524fa51b43a3818113e2226408d811908ce4acc979804f04b6197a0d4c3c3079223a40d4964308fd0c3e041943d00450ab61e480cb00460dd419883c50f9e1d7448d80ee83f30a8c1f3815b13ca020c4788893142e27cc16541a991ca4ac446841a18eda23320adc08300460d3c1d7408387ce0a8c01183c901060e941d0815b119a255c4dc89f1142e09640ed92f30f561d748ca92b10f81056e011808307420e94151802107920a9c00d80e506ea06840ad89e5129626b412c92f30f4e1ef4a9782c912b626320adc02307420e940f183bb03fe07ec0ad89a103f22694a93897d055a06a434789b4855b1afc4d48165101107e601183a1074a056c4d0871b0792076c1c041a9879218bc38d81db0a660ee441a883910461d54187415b8e36076c1e480cb00460dd436084cb127e096436e89df09d2152c41388231052203c8d387bb229a0ac415683572a5e03bc07886ef035205740ad802b009207e426946dd83fe07eca93898525de27b2265c6c10e3614cc1e483b903fe07ec31786dd0f5620e497982590dbe250ca9384ca8dbf15f42b585790ae621a236ec3c90e36076c415875d061f1ffc9d486dd23290686011837507920ee40ff81fb116a230445188ad0a7218bc38d86c104b24bcc3d587a70f5220ac3ff87bd0dea4acca9792c905920684454854b2a4e22e2041c3e70546008c1ba83c9010622d446088b10a7218bc39495cf24c64c5c3e787c70a221ffc23392b30852233428988bd02ca1df428488ad092e22e49e740838106276c50b89f10792008c1ba92630f9e1d7440b87ff0dba573a041c3c903fe07ec187850f03b61c6c04189bd1302549c1c089c081071c6c0b9802306ea0f24931931725421f3c3e3851301321d743ff91a7102e1b7c0158099079207ec0fe846725664bcc91a808327e21fd43a48753099e02943d086571ed5143e0118375079207fc0fd89cb13ca263438e95272a9a27d427ec7cf0ffe0fe4959430f80460dd41e483b90a1e272c4f2871d0a7218bc950954d0f9e1f1c3e487ff234e211423392f30e7626b41d188f30efa252c35d8a01051220d49b384fd061d1cee9e7868f1425143e1e4802306ea1c6c28795cf24c64c5c95087cf0a2602643ae87ff102e1b7436fc93d13c51b7620a92b28a1f076c0118375079226f4287899d0746))) (q (q (ReplayFast.packedGroup 6 0x16da103c047040d1a5602388ca8d0f011cb2c4681808e3c622f6c0470bd919d602396ac8cd3011c6ca4663808e45fa18ac0470629197e02396548c5f011ca414607808e1f922efc0472b0916ae02386748b53011c33445a5808e58ea2a0c0471e2914fe02392468a7b011ca4b453b808e4be2287c047270111fe023938686d7011c8ed42bb808e0aea188c04723bd0c3e02386ca860b011c38941d1808e0742165cf432bdd08360238675299507b602389dd080d01f602b82472515011e68a850f1b02083403e80471ae612cc6e181ed1aba083602384b71ae507b603e8d77008e35cc25983ef28be106423f41cd8b3a16aa03ec1ed00fa353a0dfc01f04f101f667681cd037e0bbc6d380471ae612cc03e41cd99da0bac16380471ae607346bb830f096634a42098d21083e32720e6c2c7061e166434481cd008e35cc2599466839b092496a40479a2a011c17b8cec837f33b417b8d1483631f7c4019410808f011c6aa4175854a0a8413483aa80fb07340df8148808f01f402382050a2206c4b088175097906c60d884c30b32593a0d8c3f32c9d05dea1f843e80fb050c023820502ee35dc69b807d0362129c20b85a5198632dc2c2866108a632542288441198251ac65941b1808e01f46768511060a13020bbc04700fa144412291f90b3613040bac489062101f610287110e0a1bf44e19611048a494a023c0471a29012e0088019090a01e2023c0471aee06c4106804b1aba10346b0404b841a35740238d771ada050c0d8804b1a761044650404b8b5201f46b684a9008e35dc0d88143007a1654a8c87dd0ed205dc0ba804a82ef05dc2088cff288237020bbcc99288232da0bac22d194d012e2ca95190faa00f40f9832f03da05d4208804b05d632620baccff05d63632025c8030f120f8c20884cf193232dc083817502ee13ec248804b06d501f610685a9008e35dc29e854100fa0b2ca1a853b1b6a376c6e294750822007c65d843f0492596a29dd4350b5212a429d8dc0859737542548dd080fb08340238d7709120b2c0d8814300fa36bc6df8411196501f60238d77028606c41f2820d03e646fc29d8d3b19fe36ac6588d49009200e408385952a321f54399844700fa335229dc143041a35742088ca68597144425d420d8b5212d46b680471aee06c42d484af0a7614fc29e820d0596370427d945909da177a165cd690a7614fc29e84c709f60b2c2efc4ef18e508362208d66808f16a457b822f008e12d425785df0826107ca2b820d08825152106c45108a6519ca218dcb041a33522efcddb08a2114c2208ded19b23754106c5e519f245c4663404799da16a429f85410c0e050c17580470bbe32bc33784171b56100c2b18688808f162457b822f0b4a14fc2a0840f2a3210743ea8cb119521e24202866f008e006410646078a2212ec3039437083234a2303d45f0a7e15046da8dab083e507465746018a262ae22efcd1f05d636222d5c5f3052e1882188c53d0a7e0c3c8d783111a0906b6219800703590c16a1b83048b53360468a850f860633b2269ca3b1466144c51a44d18b92173455f44cb8b0e52a223fd4431b89117606686290c0a46d2215c1dd09d61a344cf404f90524534027442188ba13021f3d4e308410f2e00b80788623378c1818d24861f0c146718d0e8617077493543059a2e365c1758d32859714fc29e84fb18e90ace5c3868317090ab63a58944855318f44cd42a38d2e4e3a12dd63d2011081e048813d2c1507e689e935a83ef041c24941f18d3604bc26f41ed8b3251ba08dc09f26e900860b2815a8027008423c8012823345348a240838d1a13b4a78402180422314464893103fe3a5cad2402183fe07ec0108083132a47d41a481191249020e08d802306ea0f240ff81fb010647d419783490f662574489891f03b20f1431587cd109a5362041c083023700841e4895b132218ac08d898d03b64de208dc95b03f64a8c3d9890d2bb638c2010c11b12620f240ff8021040e07c40f6834b124a1ecc0fb8f851ede0bbc77241f783e207b41a581ff03ee0bb4a4490b083ef416c1818efa83e300840ff81f082370c24041c9310042020c2b9856b0baa0f24065893100460dd415381ff03f6093cad98067065e368408d81d924d20f120f8c30b20b60be47b740838792032c011837503ee081c4c0899103b207c43158083260240349e68289126507de1e480cb00460dd4489891f03b207c43158083260240349e68289120500860ff81fb004107c619e8331121907b60ff81a9a0de3dc4176904882b703049ef411f866a4c4a08dc9d70b922742079c1df11a649da027c1db01dd0136392864c80433fbc7a782ed1ffd004e009804f0a8633c2009c3c9009e18ac011837501e6032c00980211396285cab993cd0bfa181404c95891295008600983c901e6032c027804d0c56008c1ba852d11ca23f4ab993cd0bfa181404c958911ad004e026804f00460f24010801313e223a41d283a1127e49244d0402180460f2450b88f1074a0e844f3894a8027013c079804d0a5a0f24065862b004623f4009839f11c600843fb884729b223e2010c1ff03f6493c475952711be4bbc47c40138c8615ac010857903fa004c061892f11ad03ce02689eb113501361e4804f0c56013407988b5115a233438c811b12b622a497788c8823705541e480d10a72) (ReplayFast.packedGroup 6 0x15b42a048e387920c121e0c3c1057e457402d88d0911f005c44748cd919a380c20e8ed691bf1a6c20248d7807e14fa468c311044923367688ed3082e38020f8d18303e1232e08b80288bdf17bc363c6c70b01223e006888e91934bec34f85808d8b1b1462c48c18d1e0cd49654081918202023d6ceef0f5a3e4c7ee48c58aea09e2460c8c11f66104c7da48c1883210347e148bd8b56130245cd2650df6534245ad1d308bd16de1e085b7235922c64588f391c2e10447a048b1916210742078e149163384c20b8f3287931a8434e858084db0a9c1e483c104da0d7c456c96d03a122a61a5825491470d7c0b848a19cca384420e8da0913b0d7c1d3489b86be0244a2d489986be074244ac08d01c9224e44990ff082643e2449c40d083244121f5ce3f11260fac7204893881e1044721488589ee05222e2c5c5110a43e2448c2050e0e14ec19185ed0b01223e00c8992831f070c0dd81988313063c0c481d0911b52dc1c8839315812216882841d1cd1215e0ef8808902b25b433a410ba2ae042a26cc4d908091e2e09e81370bbd081e04682068ee704f409b81d08ecb11ec2024761827e04e40e84755931e07423a4c6d10dae41f239bc1570d7e1dca372c88512c916b62d68ea50b063a8a2d6c5890b1e3b7a267d1cb28010dce76184131d790b4e314925083e70bdc17d8f8480a3114c028410f92da1d9202ac57505ad014602a810f256220542d681f300a20154228810f00ee004c2e8832f298e166c02086e50782459431b91631336070c0dd81c9011a25d42538117099e0dcc2ba82d304f10dce2c085f706e5133e33991eb0962133a372c10f0caa196c22085ad03e6014402a845100ee004c2e8832f0b36010403886e5077e47d49e3853b0e0216042fd87332b2609ca399c2cf04e200a2372c10f0902110422781f300a20154228807700ce53747b5887104ae1ccc3728a8f18b2300c62381db2d664512372c73703b24d4c0788755229a469c3e6954d24c61b941588c168e6f29dc54a91a915411cce22881f30b5a2054a63833f099e4e4427786c5866a3082267c4b5094e0bdc42b44c794b2295c19c8a64821f166c2ea856f00aa07cc19794c7008201dc227848711164ed491881eb0dee043a219c9970a150f969ac8bc887c354c42ee41f58d8a141a028c45300a10296092811680a3110422882a5054209f40f985ad102a531c02a822900a212bc38282f705f60b847cc4051889e029425a82f705f63f3c7f08fd51f8e3d8c75383e300fe05ec083805103ea509a052c4bd05ee0b841f28fd11d3a3ef47ac8fc91f2205ec01983e100a207d403f83590cde029416d874d020a1cca1f2c10707ca3a7c74d8ea11d1e3a6474984c709f60d64337849105ae202c1848749099d0f96083803307ca3f2c7ab8fbb1f1e05ec1ac866f023a0b5c3b0830911410f96019810707ca01fc2198fc11eba3e5402881f506b219bc39b82d70f160c24267488b89ee121a444c2a106be0a920f9c1f304920152442c3031f7121fe813909483e707cc114805483e707cc40a83031ee107ce2d6844103e521a658c8b1b121e2c42000c17b0b1e00022d6c5b5048e1c420f9c815298e113c83784af08a611448318f711d6e07cc246d39520d907ce03f803903e643ac8788107086705ec0d8954883e701fc01c81f30b1e179467c877f0f0a1f7c3a88433014a05ec871900b21d201442d6848c902b015403b881490af3ddc7a785ad0f81205642b84811029215e02a82290882114422984870c863b947438f0f1e0a20ce14785e5062d205602a82490a56531c2cd804109ee4ed491881eb0dee17542b7810f8d12043a3fec5e52a15043e2b78013021d1fe639692748f6714ec16c477d910616c42ed42818efa1ecc76c828120891ece141828f1d650f36b0683cc8ee32f3c5e38b9d17b6243c5d4473b8d8a14322d7c5e507c6162c3309185230106b624085dc80ab114422784530f66015c02a80530032005ca63859b035a1dc43fc84af0bb64b54b2d85dd0b5e16c4251865b22c6462c961957705aa09ec49a82a1075e1cea3fcc1ad089e166c96a868909791f967be8f0905d6414a0d6c7e50882114422787b300ae166c25a84f7094e04fc0a184870bb6196c2d185b1233e1f04441913f03e641a4837906d20c606b483247e580de1eca3e0cf851ef23e0c7a78f7f1ef607d40d647b38f6622ba2b0c88724e246ba0d6c58b0bca0f8c27d8661106615843f787e10359083610684bc8f7b0bf417f8f108f6712142ee47ad9dde0c0c17590d0821f12f40a4810f094607044b6843b0a191ea674a8fa302f63ba23d3c43b0a111e7e3cf8f7305e73dc41798ee48f3f1e7c3d0d05d05fa3bf23cfc2f105be412a3bece991f8a0a247b64779822e25e23bac16b02ce00a2070c59b0eea0104220847b08ea038403c47758c6a55523b8d3690e211dbe09681168ec7077c4bf81d101ea065a3abc1bb25711d2e1df812903a10db6a4e836c8e8f078428747438e42076c035950c8e7f079c06b81d08e7712f48c188668e2709b40b592d722b91c462cd85da8e0b0d6444346fd83d604ac7cd46f58e7e0b1202fc05f00b607420fbc66103ed1b7e04881d08dbb1b041c496868d97033431492fe832b078c0b183a103291ade7c290b10476396a1b9c65b0609011e02383728d37011c4ee45b7808e)) (q (ReplayFast.packedGroup 6 0x2ba266cc7012921326664c8cd899c7338c86e4d2d874a0672694cf271f4a0bac85c4ced854233b41524d258cde2c0416b4d21a4e2221a678cf0319e2425a68fd5a10cde275e088810d13ae0b5a5d5c3031ef907ce0f98baa9a33498485445038a06128a68ac2fd1a29169e7bb8f7b1b1e3dba107c5a7041d345e7b5835910e13456175904a9a1f0bdc1708f6e9a0b3dc477e82eb2091331e04a839f27fd32c613e8cb09947331c65141f383e63b9467fc2f91e2133c61818f7686030c047c241e183c25aa232fc65f1f0133be1178ffe99db09841d549a193423dca4b1cb0105b51b9611789628cbf3c3418190b083431b940d0464f8c9e197a671cce321be10348724ce38826106486d4cc3807a330a64cc5cf1932317266ccc9916c1238e1df88e299ab48ec8e9878e998f00f464e46a18d424a42661c03500723a22660c059297132ee7588f82996f1d0422f4cb38a56130a658c0951ed52d2e5a68b4b07022ca2657cff9215208bc7bf4ca98ace188264acc95210d2c2e6548aaa89a3134458585cf1579182630495d120d61a9c8374ca9963e2c941c48b14994f2af45c58b8307122d4a31ec63d0585328e75d80331e0132867638f81051641e264ec0371d21086610c897a993317342e48b62992b3fd41178f7493a73df4761828b20e9258678689611f01262e242801313161a7435086158c2a4f02040c3ef010124be2a1892e8e6707f439943918722274a4ddc5151375323e094957690b306ec34840158d720052333c0230ccd0a16142885892cb0a544b248e5856a23924b3c71f12cd266e9e5899a84cb15941324afb8e4e4912573c03715f51b862ba86e091031ae44404a0795ce35424a2c677140d1e9e38f894481c30384028471382da1e9a06dc0db0e252446093891091370a5c44d4c89890a004a35cc6b900250c46102831098eb14dc99b4c438e3e4e625f2c28928090c5e1478316979f1a8ca7e4bb383be58d25d5cefd1ee20c0c837499d933a41d25d4cf7521120a3c75d4b519dca3c3c1478e8696933c047ba82eb209917ee24280130bf52cee008853e95ef422c7ba83031e010f2e00783ca95e72bcc1c78af69297252c2ed4b0d85422c0413d4b09ab362bc2580c2a106b20a9257bc39b15d92bce584838d18b523ce4798c5a931755644c54aeb8b561382135c26b05412ba608881d095cf1c1c1158d1095c7007c0b58c88952b2bc419d8ae2946744fc510924b16c62cec5a492ef16c928965a48b3906722d52511c1d52b5e53c43468b3c94432d045c38b8525de2d4250fd1830981287678d8f2b1f560bac85f47adacbe1eb250dcc1917ca305c9778bf094331c5c34186b0942f2e1c1cd8aba8ff7566400b87fa86a30d44b4e4a158aea17dc4d2830492d325a42704973892e14222fdc9730bf5284e55b839516f111fe25d847f28e52846ac6960e941f1ee415049f9881e43ba080c10101f20742464c8c9060921664fc954f17790e261c488588e7f5a2c0f3805f0e7e088a458ce2311620bf42e24a0d8c6e580a505c341067a2eea503c35d05ad281602f822294073b941178ef48e8f0ec43a383a894030ec482e49ff87122eaa4fec74b07920c521bdc37b27f127ee2b48bd893f30e3c1c68ad293ef27dc7368231202927de11e82331c6927d639183c6915b1c0445649f382ce260a4f8c74b29da47d21f2c4e707c927b67198bbb066e2e9a4f3c3bd13cd0c463838310841b521c106430f8ada15d4352830e841b44f49d9840283f30efc10681f92a4d27ae87f8e67046a404a4f4d025083a38ea4f3c7750ec125c60e0809712e1279620f8e4c93c70b2c9cd49df9caa105c848465f8cbe4da42c04953807a3a52097c12f12a52776115901e9283250474a49db9d523a424ebc3bd03a1274655f8aaf06722aca030c0610256102a4e5c47f097d270e4e18050938b25b40a443858bee09d21bcc38506f22b9c1c38af2938748cc07049c1a0ba3dc4146906c89b31a6c26c81d0937b2d1c5b28339171926e627993c2936b107472c49b1a0f2392420e9070935b40c484449a990fe49bc81884112bd526962d886a49327024413c827702ce18dc4c9437986f20e4c574438587220e741c28c3493433bfc181907c933b42941468f7c932b38747bb84111ee90e5e7c08f77081e3dd2142c38b072e0e64579427fa6fe09fc14582851ec921c64388f731d720a3c83d40279e1a009c78149918b0e160c844498d80763b924c4c58f1c4126160f494a293030f24953460d83921834161497d812253824b2c35905ae15d4a3c495b89e61a9445ec5a9117925660b183a892af078ca5145fb8bf616024a9c49b09bd253e3ab92a8929747e49d9494796a21b045c349458e421c5c6474943816602ac4c4493f8b221654a5d8fe6927716642d48688926f3bb473284111c2124ceb109640925f2c3428c85131601247e2d993688d8f0ef4182830f0d8d22b62fd899881f71c0448f40a981ea03ec01f897f015222b244cc8990cc524ae28c8aea83ef48bc0fb48f98bee23e248fc5fb0791246e36694f69233167468d8620922716a48a145798af215ac310490d82c623d247ec5090d9d23e61b0827491eb05040cb48f38d0631620dec1bd039e040a478c69b081123be02f821e91d71c041ae832c91d30c442a048e59b2606ec47240ff81fe03dc0e848e5aa66) (q (ReplayFast.packedGroup 6 0x4c2fe832f0c2e115422286410f4e39a4718836907760e7c1e783d1074a244c1c484770a9611cc450454b91c6083433b8887290a23f21c4d5e107920e246538e6b0b92310c858952b05650da6320834d1b8605042a584770aa213d41b4454b8026121c39884710a950836a93820c8f4f029c71e45ed9482290c9778a52814f069414b861f014e4e820d2c1a50bda165c2ea845515d213dc26145efa202441c2088e6e8bdb06942ee81a525c211640d2829d090e111430b8245268e165c2ea86510e6216cc2d88ae908ea073c046830504f60d9c49b454b93fa0d320d2c1a509ee370a14cd23b0531037eb1580df01c610120d2c4552696069422c829c879358748544299814e38ac2b19504834b26c42fe82991922390c30f83c90bda38c422a8a172bc2389c1a387a7065e06940ed817f0a962b022f6c34714150f262f980130e624e842f7834d13620efc09483c9065a0d441b385ec9c87324430f824f069617be9d087311c8617cc32085ee9923399c7368347192139b61a58e6784c2390e1a889b09923121c5059346845b3e147ff822d1cb52abe0dd8556947301740724a2f9cce38c2516d53d157d282e3ce84871c861114710454baaae4b2c3478aae834b32442a581a503ae28e45138a2d146e4bbc80c8a2f253a28aa2a5c54b1cda282c51b4e6daa4a14641cd938b20ee149454d4a0b9472282c5134c9194a62aa451d8aa7141639b234bc69724ad2bae5758c909cdb075c2a54e6b971a2e1428c8abe9cd3029c89e404f809e1512733c319034139968d682c29cab383c1758e448a5f0794297819a9c1b00c401d8e0c9c9b4d1c2434e43890e3906222878e8bdf17cc0fe85bf27ee17bc47142e785ce34547b74e3fa64645ac9fb4e3d849e0d249fb4e3b879230ea053d23b1c562204b1282bc805733dc01580a727c138e6aa39183097d38dead383aa9c6b3dfc854823b1ca938ce4bc92a886d30efc201820d0b4a521c202856f00ba0da2717c31b063a071e1b481c703a12c26a128b089c4f2e341cd8abe86a34e8cac683509c4344f410f960300b611d26ffd1830975364e4e884c0937f1724b1747a78f4e1c6c3928c9281bb03744df45ed8bda19041824c3bac2e0d32613c62b25350da60e883691aad11ce16a868705ae043423994ae95cb39ac87e841d221524d69c98b8a86ef24d41c783771875214e42995d8952b45ac1a6464f840a1e7438384e30df2193a505c5cb188527de16c8125028d214e429864893af167422a91c093a3460c0c848c98e021c2438588c8911b275c16c461994165aba309c12923b908c66ff82308baf309c6304291952a274211bc985227d08d69e0888284633884129898504621874713423189023884129814b09ce26142428013226208c430c86131c2227b411b8d93111a175c4de42319c42261489882530296139c71784852782220c4f689f7046a38e4a8e8a9504620a4404f85192b9e2a4254aca9506860cdc572488d911a27b26c9c9ed1aba027c4e8411b83b6046a4fbc485029627446ae8d93137a139c1ce809f0bad08c671c823504620a444fb83ad06b247d4a8e91ed152a027c53d833b151d38be22c8e2104a62614713d3c1110644fc71091308baf27446ae93fd0f4a046c0d585d68d5f1c848f987210d5d388e23881ec9c434f9c32a865b127607ca70fc945126d28ce8fa8a32985313cc6144e17a10a395420890909c2b51841434ba3976e2f6419c8ba29c273924838841120e530a623c96828d8b1b14198833f185137fe0ef8485002637fa708c3c91105380e4b691dc8dbf023436f4d8980225332199c3331b11380605e80af12d937fe4bb8144846338e411a828904612e1e5af838f170d11a623481989bfb2ef42b48bda8d9f0d9c3674df9963e15a458b4df7812a117a6fad07d20f61b4483b4ded9d8e10746fd430d861a21821c4ca4d144e294c1c48a429bc729149258a4c9bb756acade8a309bab29642b48a60956300dc9c149718bce4e0a11ec1c912e108c6717823d04623fb212ccaad04b22ac26e8cb172b9e2c7a186d17906192bae28b8c828c03146430049998386019248fc91f0b0226645754dcda6b255fa6e5c0bf0089371631b899a9b8317940174dbf970a0cfc5af49ed93da58026dac5cd17b936be227947a9b57195c2ee46cf8bee1b3a502c311140936167158d849b4f043416c4d9781564aa26cacb41066a2e12136c26d075d364e58f8b23162e089c5894d8f82564d6c9b482249b1b1024b1594b09b1716cc23a4d8996460cd4589414d837605326aed69914a123c62d988f09aab44dc6aa8d5d20f90cce1a08333174d36168cc8403290e16ec1954d798c7e35e26c0ce27082e3efa6bcc0e3058908d611a8df7047a08c47564d778b6a3cc26b9c59b23e108d67678dfd046a3aaa0b8c36502e135b687b8fa706063ca26b4c66f29d916f628b8a9889bb4c8c8b5879d09ba137c2de8f8c8e7b0e643028915236e1922099c73d043e44f4110813326d1359e315924c9ac30b8c7b74d5d85f23dca6abc10d05b5355689b905c9a9f43347a282eb1fad32a62ba8ca89a932f545c24935985e0e0c62d486786360d6c0e8443b887611fa0c8c93510cd062e0c8818b03a1140e2618503097d34ee0ff898e9a6f1994699c18d030e074207dc70901f52ba62b1921286030c04772410d821a) (ReplayFast.packedGroup 6 0x21ae0a2814b09624e7a213ca1110d5038621380e103e521ae2428a23144a26f41489133160d05c61df874b021a05c23e9d13f144517662ec8ffc8d3f5074a5e869f251911ce435847288674c8c12840e1886602dc4aa8073086601bc242807701c211444e781fd0fa625e67b5890392ba240a4aac433016e57f421984b1298223d2477ce57082a424a435c86b12aa10544774473992225e42398fd892f32bf41768e5f082e431a0b8c09102e11b269de91d304f21b2428349559cc23a0a477cfc322520bb4864486b8826107c57e8e5d05da39da239c2ed219d10ce219814303ce121423982290bba25541a38e3108a60eeca60886b11dd25562398229090a10cc2ee84a7028604ec1a68e3103f60c641fa84531c66530408b47798ad23262239c433094e050c09d84f709e612c421381e708e625541a380b92c0a040ca6080d307ea1144ac480550ef125562138433096213cc27b84a708e602e44aa44d199320e342684955884e10cc25884f309ee129c23981430276079c24281032982581406983f508a256244bc8117054a13dc27984e7065e0dd44fa834900ab2c0402a8b0c88e7050c09d81e7090a114c08181bd2982035c06c88df088211442848acb068e0d2c970895510e20f442394955a96a537c4aa44738cbe0684a5a8d1708e52b2e1d88871050a390c7798acb0e922f6a4facc79170a2d7c5c189f5168317248d5431396622dcc5a0831316d5288e5118c79a3b2492c5ad8b6319321d3a55dc5cf0b9a39a2511cb8515762d7c5c185c914452f562b48d4895fb360420f84131c4910ce0f384332526114c08149d196462c7c2778dd092ab44a47a083031f8503862cd80e0926327cc0804433889e10ca449c3bb020121ee03b834c8867109c25e843310f60d1c4e8487b8866008c03b8427097a04dc1a6889310f605ae03b807303ce126c9ad8979130620240b5809105322f3a43dc427097a1cfe0ff81908867109c21983470e2712f4335d183034110ce09b83ab076202e433541ff83fe46bc0f3849f10f6260a213c4b7096a10cc21380b701e517667ef822b2035109e24285a1096a10cc0a5807701c212dc25783ef03ce052409281292b42052c03b84830256072c0e0807300ce19f42428ae90d121cfc8cb85d90e26109c7ad8d950c0224d4a8845d99262176489d8f4a8e2704ac4aa8afd0e2625b2498d57f1a9d17667d190b705d63c92070c5d901c110ce25a84b708663ac421984b703ce01bc03980b71262271a581cacb160527ce0b589f28cd70ef42288889020110ce25a8eaf0b421a2424c84b5096e12bc24184850b422ba42ea86890cd615f4a37832f0cfa0fbc6cb806700de01cc21984272afe2bf47a58c790b9a31f257ecaeb18fe13b463d8afd18e5109e6a78aeb084e54442e78bd4884f109c4974d978b421a242be8d969d6302dc5d94eaf80ee4a4c22992aa98f355fc2e68c7909da32326cbc1e725260fd46cb44278b92109c35a4d979b2e2782755d59f15e129f63478a7c9d272c9428c8b1e98ab072408b80dc92572a245458513152117c64958c54812f17c404b48b7916e3dd42c4908692d3007c24d896883e34d6c0f842e585ca3bea71dc211268d34567078e3b1cb5298647a83a693fb3bfc68a8f729327004c0148e9301851ece4fe87b29197264c4654a5b8196034452d4a5f94be29842898a66962b2c545928b1325de2c8a631c5330a6e14e46314ea98a4a4cfa74ece9d1c21097e75b8f712042418c12f905e9d4f1144750c61d014d3a7e08b81b702913a7644889809d370ad444a4e9988aa11142844e93931e045a22ec71908b930d646494148c7b1ae431e4baf986a2eba73ec3a125e131d638e964883c302d40f048e583862392132c6b904c917d62fa8e7c92b71be44ad4b0f8d7243b2023c3bd008d22b638488ac942b17d450a47378a2e1cda448c1ff1121096e12d93a0876f0edc63a4b07aa3a4ff2581cbdb17a2145c5664aeb95d62c1c58785131605322e5c98569172d0056b108ca9002930d61c5837f073230d2575caeb0a3214546454cf399e63ffa0e3c63f01c6071a744c6a505751fa63f48d569cfb0ae4a994e6d86924df2734cc8d0ad23172464c6f9119129ee0ed953a86770d0c19d8a7a9ccf043416a45618ac212f2721cf2d1f5a0c0c8864e3b86063872713c057115d38863ce878f1c4123a64a2958311d1387ea7681969bdb383c78684171e0533ce77a83031e9d32468928e7c8427084c4bd4b3bab062cec16a4c439c760d32449c3bf06992156449885521f52eae679856f1a15287e2a88730942f1ee423a429b863a0d7418240a7814e050c14d4a0b9efe20dc84249fd877a0b524d9c39f05ad06961d583bd034923f679c82eb2185181e5d58f088537187c22a866c814f029c241829a86d3425cb168e5a8537181c14d836891bf520446f48e39bda3aea303cdc30276029c22c81e71b864e840de94c10d36520427984048537029c14d81bd0b2e17742ea85b30ca2181c1a48ae91c3d19461e8873086d3165c1b480a70f5e175432884592d260a7424181bd25c24aa4574873101a6181c13d836703211e9e14c93f68713423c1c4841b2cad029e05385970baa15bc2ee91430c8311541a4854b943e06821c4ce4b082a41fa1b4c24523e1029e9d0861f014d06960e889b30609029e05381a5052e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x579c58b40f7812a04a41a488fe812b025406bc0fd0035025600d80b9012902ce786841d1c1d02ae2c59186812b006c06b80950046079c0a380ab016625b206bc0950046006c4a180f7069a04ec070801b09e602540f3920b0dee12142ee80990cca03fc22c88b10f3a037c718810101ae115c6c941018322346ca30836f050e2c5207bc0e1003613cc04a81e70132199424281012182487407b8da70321040612793232741028e198833f1855025600d80fd003602e400d8459012a052c27b84e723ce1d5c0f3813101460eec00d80e1090a04042ee89e3128611ec0fe86b909b207fa098c4f30379028e05183b08203025400d8485258e250a04ac09508b2006a051c0b90035025600d80b9012a03dc00d4095803603f400d80ab03ce04c4070801b0202025405181e7028e049c070801b0132199416081e7137212142ee8e31041a120cabf420d8bba22ac06995108263079c4dc8101069a12142ee80e100360264332866908f604c41d741ff93520c4c0e5c869162504c61e8832f01c20d8c2d2825a82030d2c1d840a383fa02cc4f04097a7b6037c71e401b8036025c0e480f923f5025e04b80230036079c08092a900e6028c098874b138a024414e41318036025c9df809700464aa403981010036079c0a4896d00ee028c14e8267026106f609581488203028c9548073012e008c03b806f13ce04e400d81e7020259f414e85f302620efc4c381710c3e2602098d13f1aaa4f941a88f1e8203028c04b82a48147028c04b801b090a24646aa40a3890a4aa403b85dd012e006cb3e887101a6186479390d705fa3e9204bc48303fe03e404b81ff00ee028c00d80e103ce12143a581011c72275c0d0410186ea13cc3b083bb140e083204bc0a30036079c08081cb0e9607fc03b806f012e006c08081cb037a028c0f383bb03a2049403994d10df625ec10f871507c220241cf847b1fe204c20e5c1e70d2106f60f381bd0e161bfc38781cb034906f60f380972b1204040ff80730146006c0708809138a38dc221843a820307fc0518139037a0efc08041bd814607fc09c889303fe03e400d81ff00ee12142ee80a30ec20ef427984e7037a095c1568426837b0a8404bc1ff00e6028c00d80e1090a0df412f81bd058a0724092812b2c4232a42bc95a912da073404b425f83ce04a40a441bd84be07fc039801b03ce03e40de826d117106f6051825f077607fc03b837d0036079c07c880900de087c1f08067090a11ec7f8957f272206f21bec25f077607fc0518139020106f606981bc858b079c0a4425f83fe03e41628077014603840f3848504be11ec404941d0bba39d2162c1ff014604e4080825f877a0e9a106d57f0fa507fe00d894e8147120c05141bd96222c64a6f880c81a7034ca5a4131944228b40eb8b4b0eda2dc45a38b37121e2de2069c6e31b69028e05194c10036034c44d81bd073e17f40e081e708f6115430f814929a21be438a807707c222e427981ff0cfa2ba4a37929102623fc45108a2d06fa075c5b88b3707022de20ffc07707c207140e080e109e6507426081ff0aed06f624285790379034e05194c100ee07140e181c1003603840f383e108f6034cac482a1130e1d040a4845f033f12cc0f940d380ee0ebc4f9835f12f1028ea608077090a1774a60807700360384051889b088a0eac1a789f3129244fc12f40a3a98201dc1ba80a313e60eaa051c1fd12ba56247b589d08037038424280a3014e0a9406983bb003604dc08080a3090a038405380d30542562400d92e1068e0eec0378143065e079c0e180911306272c5748d1b28c622fc86a825a81a7121407080a3014e006c09b958907560ef449840a381a608348dd80d3041a482c37d83470036067c57494632d26121448c88710df20eec03b81370286079c08080a301ae28745e4928d095a05fa106c19f0036121406992e100ee08340fe857d12ba450cb51420d81a60eec00d8137020206f64f983ae833f006c0698143068e03840b5c66b097d034e241801b00ee12142ee801b026e067c1df81010762008c0cf801b028604dc0de807700e601bc1978485038627cc4cb816b095a246454a88711792034c851416b877e03840f384bb02d611fa0dec3bf0046038425f816b0e7d028e5618aab159a2b440518ac4833f21ec00d4103a6460834201856f29d9036699182c51af25642069cabb13ea1de4af2401b83ce006ca6a4095828e04a437089f68037079c00d9605090a0384053813b008a03641a3819f08f65304ac482a11c66034c04a8055022d03660f3801b090a0384053813b008a040ca609589054238cc15280d9012a045c58083aa812b129424f8cb6803713cc0708485012a15cc00d8e9708124e820bbc11302ed035e0e281c30ee1025609d84f301c2079c24285050bde12a4259847b027613cc6f980e1008a079c2428349020606f4a608e3301a6035c46f84a1022e0b5c9de8919069e1214073845f1a2e025421f85e10f5e233426783ea8ee30434ad045ef827613cc07081e7090a17bc282c5dd037a530446f93a082ef024c28281768bdf11ec27b84f309ce03840f3848506960d244de87af2d06040c06280d301ae09dc5088455050a0ec47b587710bde1a0c5e28bdd174e3b545e64a118762364a4dec34b027613cc07081e7037a530446f8285076217124aac53101e5) (ReplayFast.packedGroup 6 0x834af447b3930a0cbc12d44278cce0f04b4493c103d213cc21393588ae74b5490e43c187761cb432a92b1261a44444c281e9090a206c34389450f6615cc29d835915c600641e0847901c9206e1dd872d0caa24ec0d046678ca60eec396891322221154228854a88e7598c23940b7816e41aa270c66716ca0e3456044df89c2137c2dd8406901b077c4e347fd9f520a0c81c47d38a62063a3dec1df10d50d4e019835302f21ede003811c8f5f0a3c41b477988d652f23b8c01b14a912ae27b8f4909564ed207ac07f19f21ff42f2828f006a145c07a4765808201e23b1c88f00f11d26221878e8e8f11e4028473f85be416a39dc34905ad0c4612683112b6515f60ce857c8e1f0674015470b925e2c12383c1cb164916f628c85bc83c3554c6c585d4839737d40f081ca8dff138454a86f924151b8e7bf8ec5051e42aa10bc2171c211b8601b931c8dab006c00989768bb302342ec46cf877e0b6235cc01b00263802355c07f27c507160e081c5113115ce29d85728d4b13346aa430b8c520c2a195c72109de01ac95e423d92ee523207dc23d01f60caa350c2451ae51a5e00d961e8d23091c339c057104119c602b80788127024c3b0418d831a388c699466b807e53941e5882d0a7d199e1cd838f15650c064d087bd060119961df87b28cbb499c46e460fa33244f49e445f78e461ac22fad60322b619722f7ce1f0339036606c878e8bdb00fc07e853e899f133c1f845e788ee1d021ebc81b07e100d601a93eb07ad17667c585f5060916969f092fd0c1d167e39692108afb09fc0bf802a88674fcc21945799ffa44ec2ec45778b3e167422a84c28ae738bc446456b8ace158ca324505a3064ef49b244fd9aae0b6c00f83a6805715ac568802b09fa2b1c2828acf0b920cfc835456b95a213f45638505159e1c9c00d8a2903b2236446a85c1067e2764aec86ef0c4a189c3e587cd10be213450c86b107ba19222abc247268d1506102934680570cbc568801b145213f45638505159e00ac566857f08ee2b22282c4810a0a2b4227ec4fd15a114160158acc89fb00aca838acc805713bc0158acf0a0a13f48888ac68a0b141456244fd8ad20cfc56843dd8b1619fc3c0402b95a2006c51481db2a3e20bc3e88ad30a0a2b1434183dd158e00ac9978aab0b9658ba015c01b1452076ca8f85051052453441191a7158613f431591b901964314437802b01dd14165698ad1003628a40ed88c089fb451456144db89d654aa26cc4d90e4a38b226ccb830e3e2e120dfcf6b1a2e06fc16a44d185aa0b5c00f88c4899f330c64e44bfa45e339a24fd5cb1175120e150969504ce0eaa21dd05f106e3dc21ffd3db08650ee68a780ec81a3121452884850902034452493c109e64d641dc83ff2d1207a4213ccc113710ffe52692eb14890ee6242832f130a0cfc52240d1890212145298485149a0344b448a4508562942068c4850c6e28fc1dc86fb0c46294c21d83ff144e0344213443b890a10ec52843ff94a21a3438b853710ca20e436086bf1486292c8a08a45067e10aca748a4d09ce0ffa213c48514a2291431b8a3f0c6a291c19f842681a3121431b8a3f077218d452380d10c46294c29b84c5130a44441978a51148217b453e87170246120c3d587b7107250a4a4a86bf04ae0b1c48d8a4a8907121421dc635148e188c40887ff0d55109e27e950e801f005c0078079803601e2205c01b01850ffe29193ae87d7147c24b89a70aae1c047a343e789da1a341fc83e687c30c1418e868687af00d410143bf8022006403c43bd971e2e7c1f48a56874f014c0724381a0ae391411d8f6e86fb070c62a436f81be4e821b2c3ff18690b161628bd686c717346494325a116396c20e90b0862739bc880841d221d0b169258bb884db1c8413642c1936a4222156c62b2ad10a762fb827684db1c945ee425f8dde53ea128c8f90af60c1210fc9fb17750836477841313c907feaa88bb883fb12f422784be83cf588439d41e18daa1d2485941cba1561b4c856414f8a761b3c18240b381663c02081c9ff177904062f3902881ff136c2dd86710d4901de03b825081f30d6473340f7864a1a8495340f58b1e49ec67c40e188322d2206bd5272766102a05cc1230d2d02de64c8abb17a902d60e58b1e81530ec414340a7927e053a04ac6051581018e0fd8063005101de102870726fa479c2a0407386722ec2037cbd70b922f62011c09106ca23146ab401b8036008c05380b512aa121404a80770bba04e427b84e70036029c03781e700e602d433383a506ea078401180f9015225fc69d81fb12ba28ca054c74b03a244fc6a840a7812a03f404a8077090a177405381fd120615e47b540a7812a01bc00d8073139d008e04a807300de006c0708485004602d40539589139d008e04a81370036038405b809901ea02e40118665015102e604c8d36816f025403781e7003601cc33380f9016e025409b8143003603841dd818b0ec615ac33640b78036025409b80f900de079c03987470ccd025604a80b70035025600d94c127bd006e06b801b017203dc24285dd012903561a391f511061be433989f107ad025600d80f7012a079c094814709ee26e407080d50eca4e8206ac1e70252051c273937d065e238406a874b08f603fc03193a081ff1214ace8e3101be100c4fa81030ada57ec26894610ad2)) (q (ReplayFast.packedGroup 6 0x1c3e0b183a10331178e2b285750be61c3c2f1493ba4b25232498c37b054102b60ef801b002602b44f0492f83b250ba477c78f11dd247e79984131e71244e00d801300ea01c4154490f8036004c23880590551240e34084048e6f074c39b40d78b82035a086c10d00511a5602f869491ff1a0c87a48f186b20f82474cf7d214a3b0c85080f52131235e723906b082e4182468c02b03aa074c52c48bd8632251245ac8b5128122de45b822b0472407245ac8b5045608e475648b79fc608cc7b048b59d4608cc747489b9de200ec7da478b91361e2a435c89b10d51dce44d87729133226c49d418d91360632049c89b01251b7e44d86de8bdb226c2f6466b913619aa27ec89b09f9219e44d88e887c3226c1f048579136219a011c89b004503e644d80f8829f226c0a7481b9136399a14dc89b0535071e44d81c69013226c59d47e99136247a0c4c89b03111e6e44d8a048ecb226c6ab4761913623c2086c89b0219062e44d818a8eab226c699447f913611fa387c89b14291bfe44d88bc8dcb226c4ad46cf9136244a34dc89b0ec11a5644d88d08d0f226c42b405f9136017a0f6c89b03d91a0644d869a840f226c103466991361a52331c89b0d0d18f644d86808c5f226c334461b9136198a2efc89b0c5d16ae44d85de8b53226c2d545a7913616a229fc89b0a7d169644d88088a7b226c29e453b913614ea1b5c89b06d50c1644d830483a3226c0e84583a6da125cb04457d80b2208227fc52d005512569ee8df68503462424a840f05010f66a3c88b486f7226c36f827a86f3594c31e410386f2040a1a9c4370f1d040e015837b02050b667c0828d215d0ae670a887084bf4de42e4825e8553226c0ef875484a307ac1284213818a186a107c213133505fe438817f0e1d010672d83031c1d001644d800501ae083c7c088ff045238c47f8813d00360c0c858896105fa19bcaea94ed0082235c1504041913623fc06b8f81000a083c0208c95045238c417e95d512c20c0c85890af205e006c1df866b099a1e6c4ed40419136035c00282291c623fc409e801b008214fc154844f08a615f432f8d6912c10aa6107800508a60a82107c8ff01ae3e0418190b12a8e258206bc2a911fe0ae44ed8033000a083c1148e311fe2050c7fb801b089e32bc0bd84511ed632ec2c18be50b4a4f841a783bf0da21d3406b8803099a1b942d342b988a60aa67188ff102863fdc20c8c94841f3fa41178f6481af3e1467790b0800b00141148e311fe2050c7fb865f19e608bc1074005845238c400d8ff111fe04f406b95d5000a0b9c33782a9057200fc44d83bf09fe14fa15cd54705490aa644d8207125d083e20c84131eea3ddc07fc0410d2d001606b95d511fe0b9c07f85670ac608a47188ff101ae001400d8ffb041e0d1c367420f896e04dc09e8143069a083c25686ff1cca096a107c89b05721fa207fd46f01ae575417388fe800b035c71882291fe204f400d8013000a00fc10785a101fe00643b2420f81ae00141148e311ff6006c1df966d04b5001647f8caf2baa05f415389db00660aa464a88b7294a1f543ee87890ed21d4c08e835305fa0b9c002810519423d3c33782d90612083a154ce3104523fc409e801b002601042d083bf01ff266c15487090df619bc1ec8c3a81af08a47188ff102863fec00d801301fe206c9a3826104ca0efc2668899195e035c02085a11b8a240c62140d7845238c47f881371ff6096c02c80d7121e0d3240dc89b01fe0a5414b8ff1045238c400d8207026e3fec0098d1b117e2c341a68c430b42206c12d40ff91363fc4718820701fe24be68d827681ff346c44d8ff1045238c4103827906b224bc07f86f907a230ea497ce31268e3fec44cc4b7095a1a7c12d40ff913638c41148ff1026e04f42bd801b040e3e2c18285a91132050c7fd86890b4212ec49783b1068e03fc12d492f9136070c33581969133226c2bd82c31131169e0208697095e169a487ce3100c23fc40a1801b0a22240ea3d848691ff280c786488583d62212477d3ff142d237e030834c816b226c05a48dd80e201d43ba48d98b1e162485743e387c601fca2648d5888211d2466c2491385231675082a09177006c24348b980e201d4014489b99d2226c6b78d7d0606344244dcd4d05d634422cac595006e080c3c287db07bd224e00d937a911b135cb41487ba9660472435c65b0caa24ea434c45f08f21d0241cd61f10a9206eb53832c8ff741747b982f71dfd1c7e38f894c8ce3010433845d9896a050c0f940798032004403c40f58b1e03d20e7c1cf0bb107160e181c481b3038c06c40d583d203523fcc01112d10a7614e92988f670494a5543eb89e20faa33dc2b70ff5199e02d8e9a8c9f077400d8a7a884f07ec32742e786ea0b9a1f9c01b14790f060dd92bf01b90eee0f5932a84a313dc4ba40b58dbe09da030c485077607a44c29111261a4ac433383c12d1201843fc813719820fcc020853f2b061204b4493c10e5a48441dd8453103609443f28f6b07c9018688892b10cce0f04b448a0d1c6212040f49111261a4ac433383c1084e01844c2813b016a0fce213866707825a2431a95910f6502d6b4486350c621cb4908848500260fcc25a84a708a619ec40d81bf0169206e1cf8a0e8c6728842758b3d16f24bbc5a640618782199cb4486330c6a07a40a38061041b) (ReplayFast.packedGroup 6 0xe03f8453000633ec0d980031b66546c402873902fa34e41da8db9082e32b40a182ec876b01ec2cc964f05db366417b8d1c83cf115c03f41b3800606cc402873902fa09e40f38d3884f3114c03f41e780fe10542098cad0d2236e20d9c0032a3601fc2298cfa8007103400187d50e6a200ca8d81e6800714d429b81b30922123c001855d07e106ce40287390366079e207817d00f6079c13c8d0883cf104464b41b3900a1ce40be841100f6103c0bb81b3197a327c2cc964f19560bdc64d41b38076103c40287390366050c69782f71b4506ce0be807f0d22069c4308d40834f116403f417780fe32e469f86911bd101fe0d98443036601fc0bb81a71a0e1064206841b1a1233f41da8c96834f069c0bb81e707d6069c0f382ed090211dc0bb947b00fe333437985390a6e2bd461f842d18c9079e0d3848108ee079c0bb947b036601fc66686f30a7214d42f38c4118d60ff4216c17902f6494420c8de487fb01fc66683df0fb2207429a85330a3a2b9c6a541e78366079c222817700fe37ac20c8df083cf05dc0d9807f088a37ac206842d1b9105de0d98ccd00fe14d42998d7103ce0ff40bd851d1032207440187d92a360f7c22281b31b9205dc6f043fd834e06cc03f8cfd08d6148c64b841d1a1213c4b4141e7999a01fc0d9807b03ce0ff468484451a1a0f7c27187d487fb333403f80370a7214d429b853302f6147440c881f103a1cd43b487d9294a1564a3483fc8a47069c0d9846b09e25072271c735082205f464b8279a93233920f3c40f00fd06ce66681b303ce599c3ef87d500fe339c2a98ce083cf06cc03f8ccd0a6a14cc6eb8d0102f6147440e87d919ce348a0d9c52b034f14d4299827903ce2bfc29c8c6900fe333437981a703661b9c23d84791532320404f92ff106e138c291817b19c1138e03f82790a6a14cc0f38aff199a14e4634847b1532027c0d381b30de61b9c23c8c8125fe20dc2718ce08a4714d4299853904f231a4235807f088614d4299853718e6371c20684f31bc9138e29a853303ce09e457f8ccd02f205ec03d867d0dda1b9c2718523190a487c42445238a6a14cc0f3827915fe14e46348ccd00fe00dc37981a703661b9c23d84791532320404f92ff0c8e20dc21a8d2289c701fc666807b0b0e10643f58dd30966375a13cc52509c6121432181e700fe333429c85350a6e14cc23c8af91526027c5e0861d04f2148c1ef8ab10faa157c401848f1a0605ec6ee452389c611e440344e38036121c03f83ef086e117c03d849d228509e66668d0d02f637ba0f3cccd00fe00dc03d81730b0a11ec23c801309c6167422284550a4605940f3827d04f23592291c07b09c611540ce83750bfa161423c847b0cfa1bcc37685350dce14cc6408a99190a55cc36d8c4f10ea34b4426947f17a1138e298858508f6004c23c807f07de01ec3798535034e06cc3738533273e117c236846b086e160c21c8c8115324bfc5bd852309c623242cc89131ce1148e29a85850a6610dc23c8c8100f619f437986f10dce139c2918c828b0b161429a85330a7231a422192c28b0b14d4299853918d20594631852912e5148e2e4951487d70fac37c85228b0714d429b853318c610dc639407f999a356c03d844f088212bc03f85350a66375c68096651b9d01feb3387f10fc233ac03f951b1bb9154e695807f1a45148e37b85828a37166432d853d0bb50bb629181652c6d09e6b33916727dd01ee176827900f6146c66f8d7f089e110466d931519ad146e22982ec87af59a46d642ed85da09e403d8d7f07ae334c6dd8db7262a111c6d643d78a360bb403d83d71bde34ac01e84350aa50f5e03d8d7f0b0a00ec1eb83031a611616670807b1afe00f41eb8d0c8a370bb413c851b007a33122a9c4471bad0f5e2c883d68a3735fc2c8827900f6337c66d83d787ae146a21ad4492cd10bb613c8457199909e66bf84350b1609e401b966b07e21fac3ec881d0a360bb46e784431bb90bb613c8d7f086a162c3f5855305da110c68042ed806e162c1f887d9103a146c3ea91591a560bfc1768da91b22221c382834f1a86352a2a9cd7f086a09e401b858b07e20c0c3ec881d0a36154c2218d2a8aa7162c3f58d6484f335fc2c282790882348c1818d0084f316146bf84351b5a09e42c28dad086a35fc29c85370aa636dc368851b103a20fc41e8d470b2e179c21b849718cd165e2cb8437100f125c63145978a6a14cc64245538b0a154a13ccdb1100e09e22c2cd7f086a356c22785391ab21fc440e966e8aa7110c6d6417d8a7214dca8b407f80fe14e429a949f02f910d603d8d7a885b0ed420d8cbe82ef135c235840518c605dc2a9868084f3110c6db407b88a2356c03d8d7f0b221fac22c8ccc80f701ec2228d0080f71144222894108b235fc29a853300f625246bf84591282111422885970b0a01ec3f5894c82fb14d4299954080f714e429a853319a6335c22a916f19b61f543ec87df103a10d4217842d0a3a332403d85e102fa09e4668835905de333a2cbc94319a6335c66e85970cae45bc3ea87df086a514466449438a6a14cc4a189499b5a11548b78dd712921f624a1c943129b14d429984552cce59cc6db494982f659c24a1c5910fd7599c3f594a4928335fc6898ea705f2354a049c08f012524fe4f68dd51bf2322c10f806b019623b45cf81a3176d))) (q (q (ReplayFast.packedGroup 6 0x1948e28e850cae174c95880a7090a004c1fa845302d600a42178712815300049498e850cae4ac40538481090a004c9e18ccb024a049c1fa8029020605ac058861101522f220b5c483021b0ec40bf410387ea112425b845b0f86068407c8300814f4ac42e985d10002195c053812b021a092403880751996077c2428013186a0704014843d02d611e42039359115a09c41d681030ff507060978479297905ae058826a821b029c2e985d100023a142428013186a346c0b540a78ba20004053838908f2100a053c2290cae092495880a708761244086827d2a022702053c5d127e6029c43584be821b174c000866c814f3dd42068f7681270eac58083b08063110484f402d838206e423c81ec800321ac000802d0cb6195418081f30342152c260829b110d00be70e8f831f0a00c44af9179085900b600080930cae08a432184b3005a00bc0538457088637cc5d482030f0645dc086908923020c0c88b410d9e76460479a402f805a195c114802f106e115c5a8402f805a12cc0008657045200f40538d350a8e0c0c22b8f88805b195c00084b3094a190c01c8f751f063b947c28f7b08863de42f2941905ca09f43698f7308ae3a44958951308c9002605d80448003000404982290c8600242588453088200b47148e07106639e2016c6570dc608a4321909b0bca00bc7bf40098962195c855800188a6043400484a706063dec000810d0012120424280130ba2174c28884a7088207d423c83ef0126170401684c508064ac4134826515d509a61fa939f101a1ef49ef824513310996870868d05f61a0cad683e718e100b60048107021a19841328481090a004c2e885d30a22129c22081f5005a124c405876904d22bac08e868309e631dc63d4269805a4f5a004c4a708a6195c24280130a2204342e985d1088211e40fa8f071e1e3a1c782866118521b442c585e509f6002478183fb18d9043625a84411f0a12d413285d30cae174411486430cb61954229810d1f120a7c6e08edc84cb024c25a8d14836306c43a693ee8003099422984b50cae08a413486d11e223e2476580011f0909a624280130a22129c27385d30ba2110424081f504d22a8c269819d06ea573c030892a84cb12d432b8264853f3a9474683031dc109a62de8a9d0a2a2a8a132cf0f039f42cc1818f82821b1214009864321660c5c2f084df034103ee29d896281cb13cc06f4093848e09242e884850e8e196c32a826500ea01c4958813901260ed422b84790186244c1fe80e5057e073ca1c91f50dc9024e09f807100ea099443582470492174c32b8485002609a470891f5053e459407d809308da043214fd1f525621ccc14f4269849221ac32d865504ca01d4038813909e60c3c09f8657090a004c4d285750b5214ec1348f6b0dbe232a187d2b10ba6174424280130d8e0a7e1d48d5484d34ac41328747049208a4a6e843a84cb13cc32a865b0e8e091c32b829f04ca09a214fc139027e01c403a8485002615d42d4853b0dfe486436f8029022e070c46e916304f509a695886570cb6174c2e884850026160418785e305420304a814265827e091c12485d30cae174424280131c224f1c8fa869d04ca1c0414f826908f213f214fc48500263844132813f05420a7c2fd83b513e211b623683a689c711e41d344df8a76160225fc2f719fd12864c7863c8923123421d448f83d61d2a21ad2b104f20ec2217c4a10d1110b62c883f0882b02249b74405803e0b3c13d43fda3ca478c186c18f1225000e001877685db000c41a42e785ee3c02172cf83061a3dd201cc039131a3dd201cc03d00723c0215dc9fd05ce0b94772427983be065c9cf81c31226479a0a3d39f03be051c0cb81c31225079e15d879a834f1aac8af418d81c6121a0bbc1a1063207ca02fc05f044903f609482a880ff137c202407b8b32169c2c04059830e0632001c1a71ad6079c02c800300f616642d985d505da01642428013000616cc03d859900fe14e429a8533088e120423c81f518d101660bb8059034e03f420e8de881fb01ec07e8d0904f212a46ef43d788e218ba13ccd2f097e546a07ec41d00b3069c03d827900b203f465c8c9b192e339c3ea88032a3612a465a40fd834e050c6b5405984f2069c03f807b0a6a01646cf84471b3633d422c84a91b4a3674a23951a80b3016464d82f7192d01660d380591a4e0bdc683405984f201fc1da807b088e1164254805900760bdc69184351a61016603f80fd002600fc67080591a0509e603d827907ae12d468e814319f60bdc6cc43d784f201ec25a8cac84f3069c03f84531b65069e0d38ca5083605da0d3c1a700fe33ac0bb803b088e09e420c817684f3376421a84591be1069e001807f007e33ac34b82491a260bdc6a940038006357a0bec1e9278505de13c8d5a80b3000c03f85390a6a14dc2238ce70faa1f7c4018491000e0414217802900b236f2001c17d02ee000c0d3840f1bd1069e206817d82ee000c13c8db9082636ca0bbc00304f201fc0bb8db307ae1fb439c817d1a7210543488cac82ef01fc22381a7000605dc3f187ef081a37acb348dd282ef1704001841102fa10340bb400380f612a413c800300fe01ec6d8840f0822377c65a81a72932378469e817d0fc61fbcb3484471b9d0f5e03f8459088e0f5c6dd43b5810a021c34d42ed895201ea0d9c6730009) (ReplayFast.packedGroup 6 0xdaa2acccd92a6d154e41593b08a772ba414045398e3a4b342f5453785d6383a29ad0c1243914ce0bb8cf285b30b6483c452388a2114c28fc44f080d147600d888a8a371c2c2e48aea8a0705a438644fd8b6653ba1b3c5b306cd13ee06f95331b19137e09494be89b3193c3d28aec89a70a1450044498892590225fc1f30b6a0a02258c3f51b9512962da83668923166c1b3435386a6121a236c03d1c190fae0f589b886f3147c1f5433b8ada15941b3431583be26e20bfc12b09e64b9a0acd39f23b90106228845302fe0a942cd86550cb6119c15080411dd6007c25a80fb034101062cd800123f21d1c153845108a605fc13e8df306ce168c220844f096a129c3e0898919e60104024815900d601b20bfc00125aa596c2cd91f90caa196c2338451089e114c0bf831511f20d841bc431588a6113c228817f0b36195432d84670e0212d418a801f0676068218ac59b08a6113c000845102fe3dac1fa91f925aa220432a865b08ce1c042408c89090a139c030896d127e1df418a88eb14c1119e29e83668893539c2ee443d8e461c746494407854a05fa200c143119a01921fdc7872a1107f68c181fc80ff11c403f43e790ae1d921dcc3190edd0cee182835d0bbd0be617c873e860f357419d830686cf176c00085d48647031449742c9a646092a161c7510ece05ec43d404b8cae06ec16182c9009618dc447897b007e000496a89630542098403089c30c1a0d344a5859906460ad43b98503264a3cbc2614323800218dc44782c3009625ec0dd860d0cae00fc96a896300c20d344a585991386549cad4404b8002012a08bc011022e1ecc3ba83aa85930b0c00086370cae1d8c01f82a48587000431b84850026196cb2d82c3059259742da807b02ed0b260dd82c30cb618dc43581a105360c02161c00111be06ee32d81bb05920b0c0a58001090a4b541df885922c6236c8ba95a88587000431b859923f2216416141bb8376052c0008637090a19920ddc637000212140a58129077e05240dd884f247a0c8c18283670bbd0cde83a841920e10c5e06580f1247e119a183ca51151e0cdc53f41b1860e4fb201ac58f051e00d20d3c4531d6e069c83784af20ca11440d3906f089e12bc2298441062e3bf42468033020e0ee483481b120c50ee677e82eb0b4205eca3790b6862f0c5c7cf41a78cfa114c228848d088211448378efd034e0c0c7d341a7889e41bc2c584531dfa3adc8349063006605ec36881a686e700cc0bd81b0862f3bf4083848d1f463a543d48f9d006606c2187c67100090b963a494ce859300044e1814a853f006c00942178036004c2b1856d042d0a06b3d800124a509c60f1870e84d7000428d4269974a068c00d8a6284cb2514ac1869483eb08840024003a632000a0f6c1db04bd07061028004837f06dc46941b9a02243d20bac2331ec505ae0f4812928ed049e000824e8207208c41487bb229a0d5c0d580f0817307a49df801b02d607cc68d80b902ea5684a379547069e0e7c1d083591b1216848ff81bf066502e60f4806103e648540b58ae923c200141ed801b031a34146ca89610262019c05c87e511ce1ab45c48b350206032c73589b681734efc0f983db00c207a48cf86fb02d62ba48f09215000a06340988d1b0036139c25a83cb27e6121c05c8475198e111c2228281117e2c8c5908a3d024e2c7a05cc3db277e07cc030801b03d2121c1df83cb096612d4273816b15d2478490a8005031a004c0e1846d078217b422f85fd12320e7c65380b912c1063600d8e4c82d707a48cf86f9277e01841ed8883254e05ac0f94175803620220b5c01b15d219bc94894ed031a1d2a081c16b03d2467c37c93bf07b6190cb4f83a102062c7c5928b23162a076c34192a70252221c94681491636139c34680d30d5d040e9df83a12d3e05d45ab81b9168e040c164904927ca07ca0dcc12903d2467c37c92a7277e0e8400d91dd03e60efc2664175a77e0e841ed81b9170a251c0ba41b98c0a4efc1d0816b03d2467c37b86f906ea0f6c0ed9173271614440dc81c116aa2dfc924934483831be40e08b39169e2304a9b863283834bbc9248b27167e059495f8b0e83734a9c443948f16fe2d3c36081758d0605d20b5c3db277e006c5288a4d14a61a0c0b58a430eda1b04513969f147a05d62e4873c82d70e7c1d08a3d23fa289a081cb8d066a2d1a05cc1e9233e1bec32183db003624d405c816b09ce13cc2e48b8514a2190c26c93a910524534413880f03b62ddc08183f9081e105c5b780f1018a11d42218437088242142898b7e82d7006c2ee8e75041a22bc02988d5090d02e600d85c914a20f6c5c281db168a190c0f484d907ee05ac0de957f01722dda0b5c3f70036172452884e72752209c40784f30205049e0ed85c904be3e0417c962e82072ddc9568b4481531044781404daaf60132053c3b92a5500b605e80af005901961b98ec6805b16ec20087f9005100062e980010cae08a4958802d00ca420c7be883704fa57c49c8899d0fca50cc0c9866c80cb00b422980011d86195c85286550cb6174c2e884850026190c1148f091efa0c5c17585e109be414a016c001090a004c01681df12ee332a016c0010ba64ac405385d1090a004c03284530cb619542278479005a100c3f4865702ea0432032c0a70e8e029c22780012526052c12280a90372)) (q (ReplayFast.packedGroup 6 0x30bc1bf934881db14b462c85cf00362a2c0358281013203b43ac82010b22139c42f8c5911e60d0435a4201803614b4545828101320c9c03580ed0eb21e5462c85cf176e0cbc100824088ff004c250432781820a06296893d189e0a0427e832f2ab60dd400d8a8b03be316c35f847f18420d2462c88f316be4384788806b0b9e0c9c1d18c2f099e14449ae849905d6147224ccc2f231a416c3df82db10be12649e28c488a3b14b462c834916be173c00d8a8b00d60cbc12087910f2e1eec431918d14320b1c345817718750c9e5af8c5b06ea2edc1d4820102c609040cb87930a220c9a23fc52d18b611fc4598c2e88ff14b49778c58850314c42968c5b0a5a077c0cb8163185e4b0c6278c5909fa556c197837500362a2c0b992ef1a362ba41d48c2106922d7c28e8c490d1a11fc27384b502860a04a74885b00d6173c3dd8e091ce64a5c5738ea11d0111fe0ef819702c64d7426681c32586006c0098bb308fe389c2d08c428a3b14b427e81df032e058c6178c5925de30841a48d1b25860584279938d09322a54257914325d913f629884fd03be14b40cb935d04f2058c2b984cd16be31642e783411a5113f60ef852d0a6209e45af8c590682173c47990f525aa17bc0d444cf98b61b0c62c88f321c247442e7887310ee217c3e286b1278a550c3458c4909124a32236d5b9187a318222ec16502fd10f6287881a885b4d7c441439d80c2121a1c5c1dd03b62a3a198c5d706620cfc616432b8026037424342ff8c6e1bd2162c06107610ae61c6838b00550ab616282ad057200bc00d85dd126650c419d814302820d2c09d83a90762143c2968487268e11c405a89a8858b0ae401785dd08a6113c16242ad857200bc2ee82ad05fe114c162c34b075224341d842ad857200bc00d94310bba0dd419784e70a9a121c9a3834b058a0ab410f42ff805e14d42ee8143028239b42a5402f90d600040208143065e139c17f802f08ba392a017c1430c86195c00082ff065600bc236832f09ce0e7422e8e5a873b0c0c785842d0fae45dc4af8f0e805f00bc7bf432b865e139c2a6843d1a290bfe15c833b05fe0cac4be839d056a18ba1cec2b905fe0cac19d965d07270d640d0432b8002195415f82050a6635da17fc2ff0cae0ae47b5814300820cac4d484fd0b660162195c6571ed61214a1d847923ae26a217fc2b9067625f4a99862e85730cec0a1832f0726000432b832b073a0ae427382ff090a15348dd847d03961c1c5ce8be114ce2ef452d88a6873b0cac1c980010cae0cec0a1832f09ce12cc2039461050e0e7422ec1ad08790e7670e8e4905fa383a195c3930cb6195444c83930002195c020848502860cbc273839d08f2594422e8457065649bc4ca828d1c250cae0e58707178e2f6c5f08a67019a076c195445d90e20bfe21e8e1d1cb60bfc724443d890a01846ea806b1bf10e7624083938a6a0c02156c32f191637f434182ac870f1c9c21e41c5836e0712011c1c30045009601287f8842f0d2410b437989e20de2185ca2f13c50c1e1f784ce846738f412a41b9916e23ea07bc12901ed06d600d866a804706dc0114175837206d411c817484573bf4115823904663b8a115cef104563bda0d4cf1120b60b840d441fb828607cc0a181fb0aa2196405c873083f70c2c23b82250ae6050c00d81fb0b3a12d433e84e71232004c13e91cd0c2e38440028181087653fc58389bf060d0c2e28e82258cd2450a0fdc59d00ae050c8a181fb0ade08942ba866f130106d64ee8fe48357299419a8a56830306045c29507035606045c2852d0b3106ae2de818186162c8c0da85431cd62e3455f838717121214528811b823649f40d5818110490e1e5c681b5157e0c2c1ce8b22861706d45c68abf06161db45aa430b836a150c7358b8d157e0c2c1cf8923124e06d42a18e6b04fa0e1c59a801b14a2160c0308b88870f2e340da85431cd62afc94e830b8b462d8a0dac30b1712121452885a9036a2d8c0ee85a716462e3463a83930f9e573c3ae84e7029611e42e8430b836a2d8c0ee85a71646150c5c683930c0a0e1c98b95cf06164e2c2888b6f16fe10dc28484972afd06d60da8b890b52255a0dacb8d03c6169c5918605036a2cd400d8a5103b611749ef83878b4e2c8c0b1838688bb076c2d38b230c0a249404c80bd015e380422e8b6f01c620540e8838796aa05941c3938b16fd06d62d38b230c0a49245aa85970c5606d426480990a2239f22d3d34d16c62e342d393170a22144c06092c316fd169e2d38b628ba3019c8ca8b6e8b53121452881db065e2e340308b630b5203049e893df0f9e059441593b116fd16a624285a914a116f64f78b848b5316a40ef85311646139c0308b632b9e464c1ba934316a916a62d4806116c516a6492897703be0524197823d00ce1ca4483847916dd169e1c78b8c8b470e5498b4599971a2afc2cc801b17122d8c1ca8a5129f211dc5b74599957e2d8c5c692951709165e00d8a50873b0e7493645418a820f32021c089008516460a5803f0026161a178c2f705e23bfa2c3c0af021d160e3ad91b08147028c2c145858b0a0cfc5f4458597c60cd4601458398460cd462e45819eea387420e8f8085f306a417c8d611f09159600082548ac7018497043df9d223de47ba886d07bd157e21c84748abb0ec4291400d802e0034416801b29ca) (q (ReplayFast.packedGroup 6 0x7a408d832f0d061b745a983d3073e02b404d411b80062e0c5c580af2aae0602084c0031706060427780af17162d840018b830a32480c0c040af8212026c55e818100062e0c5c5871b0036293c05781e302360cbc19a8b4302d64df42738067014e4ea404c8825032a24f44228c3716fa144c4d1411b815e042404d8b8b07322af40c0801b149e000c5c181db02362df428986e909ce14c40b5827116864bbc5a9411b83022e2c3418abd0036293c0018b8303b60594293817f1bce2dd2057cb8b03021a0c55e8003170602bc5b04109957a06045c5800317064d345b08683015f0cfc215942116ea15645be40ad8a32046a02cc38d2d55000e001950716c1000e00d8a4f00062e2c1e1852d157a145c05680af2b6e0602001c0590a56006c527847716da03342968abd2a0e2d8491c871500060e4404d40598036541c5b08a4f1666032c29584f7035a060485090a90d5a107c476400384fa541c5b08b8b072a1c741d9801b149e074c48e81a916fa055c35f81a30e6e38640c2876b10264a04ae4847716da033402c81090005068e295809908ee2db40d18b7509e211dc29581eb24724ed437c86fb1c560a640de802513361d0475383f508bd068e26281a2835314ac1bc847716ea2db40d1c0df07f213dc0c084ed224106460098139027e01d4038861b0eea225434d4073974201cc5e241238cce1a6a08ac57505a209ea085c86b060103f63c5936e81e303dc9ea40e98c660602073c58f1c350356085944481771674310409b8036298c0738bcb017614b427b802b17be074c5ee871701aa2ee40ff954d0f9e1d7407481af024603c45d2806700d6026c1a48b2081d3006c53180bb17be2f7438b852d01aa07fc5dc954d0f96203c0738bcb08ee2ed45e140d5aa0e02ee05d8bd70036298c5ee80e917ae039c5e58bdd09d609b405d801b14c6076c9d4882710521e543da885f229a03f45d288e100ce03c406280cb01aa2e6410282111642034c1a0823e81fb0cd477e96b1268102ee5eb80bb1772498c3e7882b0036298c0738bcb09b62f7205dc0fd01762ee207ecbdf07360e0c07e802a81d30d2c1a380e91641039e08a852d01ce2f5a08ac11501ce2f5c25586fd07d603fc1a5855c822b006c53180e717ae14b427a802b03a60de45ef8bd30a2e04545dc81ff0a7219f4659411581ce536c5eb40e797be039c28885190a2600ac22e8bd281cf2f7c0738115177207fc98b4115825613cc4188bdd09e607a408a8347037904561348b2081d3068c5d240e781d20cbc0738bb9068e2f745d292ef01fb2eb4076c53104e103a60ef813081cf40fc05dc38f17bd02be00d851109ce51ec29692b703021cac27680ad0a224adc395852d03d651ec00d80af0a2e289c5598abd156e06f423b832f0afe2ad2057c1eb0036294c5b2893517162de423b81bd177e2dc2056c0ad015e02ec5ae8b7d14960e5423b94f916d102ee1bc8b5b14922dd450994f908ee2d9a057cab706f22ae2056cb8106f22de204dd1bd029a123a034c5670aea15bc7c6842680171494005404f8c3237e2005cb1d00562c941f980ad16361afc58f871b02ae075c28884e90a9214044138823105e10a440788130fa2572496e848b162e02bc027809d01362c7c2a48829229a13a42148827101e02bc0788069009e039c00584610739002e480890500161fd458c83e3086211e42f484c9164102be0d780cb019a2c4458c878f07ee13543468180815b2c7c2888443015a075c38d8549105245341f980f100ce20bc3e892dd162e07a44dc40ad815a2c6406683f2815b075c38d847b08f228f459080cb16221e3c1fb818101a613bc21292412c5e03a4369925c80b319842c585af230218b441d82ed10061a4c249402d817602bc29680ed16be02b400d8013050200fc038898f18b223cc07e90a709da3124095868703e200b402c87d281fb02ec29688f3064e2edc057801b00260a04056803f01da2d7c038898f0d36050c1da8029022a077c29685310fa64d842109439059e1b143fe8d6c817702bc163852d01da2d7c0568071050200fc62c81df0036004c33e866f28de438426f85a10b5600a42989361022a0b3c25d8c210d8a139c279868f0d66458462440af8a5a0c9c0768b5f015a01c4140803f18b2077c00d8013015e050c09b87e50b56264c276802909363122057c52d11e606a4193852d01da2d7c0568071050200fc62c81df0036004c0988c4909da02bc833885901fa1b12057c03f003604e41da84a9132502b629680ed16be3164140801b1516077c0098e6d18421a3c0578257011208045db80bb052a02b470184e7065e316c97794e9185e216c0b18261234e1ec40cc8bff096646e40c88c57058e049c10295d6840314b418a8c4918b60a040578c5903be03b45af8e6d18421a3c04c801b00260cd410094e909ce08f2100cc5b0732316419a825710b621743d887a3274e0a4c1028605024e315a057c0af252613cc296820118b603b45af80af0eae077c73681c3065e316494984e718421a3ca74885b0f620c9c5db839910ba2114432881111e60a0400d801318924d0415193a7058e1224102836d0f661aec48a8c57017a0f0417f89ae840314b40768b5f03be39b46108c59185e4bbc62d40af8a5a077c0768b5f1cda3084140801b0026030405780bd1c022edc40a8755087a) (ReplayFast.packedGroup 6 0x29aa27ac01b14e513c600d8a9689d7006c53644e380362a1226fc01b1541136e00d8a9e89ab006c54644cf80362932265c01b14dd132600d8a768977006c52e44ab80362a02252c01b1551128e00d8a308943006c51a449b80362a9224cc01b154d124e00d8a74891f006c543448b80362a2a243c01b151d121600d8a3a88ff006c551447b80362a42231c01b15350c9e00d8a8885230c9c5c0860116f505e68438f81215e165476341199e6e247c20684191e81034600d8067098e04645d140078fba001ca06403b807604748b487d90996218485740c380360ed406140a781a20604030825b004e2c1c14880a70e42514c0bc817b23da2d62204c56d0812157a22ec52310a90cb605d88df27820cb2224c1131ce910f6b3c9323049910d6a6e84d2885b0cf419f8180884f04a407991dc881f0e7404943cb8b421a221dfd22525b50ef61ce93c0875b1bbc11243858cde006c1a395a1077e27da16dc4451c410a7685790b10da242a2136c8371f4909ae938829d070a4cf211bc23700ae090c4fe830115d2342a11bd079083a392211ac463090d062e00d8838802700040898e75073a11e4958800101e612140098139049a0a9415086670236059c1d541239eee104c7c0411388f238ac09140f3822603cc0388485002601d44c7804b2562077c1ce847903165374094842708fe4f7a0c5c26d01e5044e0798001034e11e41268e2b04b503de000900881e7062c0ef848500960efc079811301ee0b52089c163046a00fc29f40f7825212141df80f30a621334443842d1c4e1302079c5310096062c1ce8485046e018489f80c123ea4a9c8ba80f701e64b0cb188e270df21c0434e8113242209ac2604237930a186211ac1952d5218620c5c531090a0efc1e581df034e11e411a82370bda06d40b1818a846f11e40d381df073a065c961845f02c610fc2ba82db1a0908d60ef839d01825aa4961845f087e15d416d8d1b05f10646a0c906283171a943cf411983b60fa41de952b067220a408c8b928097012c0c582370879012e029804b0499062e029804b073a08d209fc27d00a6012c1ce813f049a06d4143413f84fa121401f8053009610f44f7801300ce18442c384e701320e749e0800500c2093444180a680a7012c13e84850026015c029803f104204fc0c586110d72161c4898479056a06420c5c03f04fa0e7424295df050e26b4a728419081e22ac43f869b08e238aa09fc45300a7014c1ce848510e2389c13e844f0869014e025827d073a014c9e094a7175210649c8813f2176239468b92a6827f0e7413e813910e204fc03081d112fa0d7c2fc83ad0316117a029c39d1ed5012e22480530676121400083cb04fa11e4025444980a60e744384053890a00041df83cb087a09f4009803f0d2206d441080c312da571c0298675085a44fa21ec27d089210f4000845c887b09f4224803f090a10f4a72847b091e1a6c1da848b09c5123e13e8449007e12140098587082a0e7400e448b84fa0e74213801d11ca093223dc27d089211760da843c88930e74246443d873a270213bc521267d048e000824c809701841d4839d090a3dac2468d1706be09dc89f804b024647d2218c1bb00f910ae2d0946e87d32eec5328bd907d22e6a213c00126524842212c0012421108680483eb804e0bdc1cb42178176085c74e42538002094a0b3c1670d35044e25181130d350ece23c941c873b196432986cf04cf02ec0f940e78b26039a02ac0550542099c6b1421d83be1a1c3b040698f3a363c0349359043a18521ccc45724e10e4628884e70182051a012c4f300490e0e43482a086ff006c30543738176112218dc31b1a3d0db61428163175d0d9eae58648864f13e4af186010a2a2b0217fc40512c50bb62e485cd03010b462cd84a4859f33b41d842c98aae531a15fd25526c646c215ec4bb08be125c2fc920885271de42b69208843f087c12f8bb72bb22d0410f428b87560d4442a42818756148a136c0c10a6209e2134c9f921c50906002957e847b1cac95b42258bee5024a01421babe63b92108c1d903aa28da0ffc0cd0c52468494241e5820e0dca0f1c887187506a698f848682ff13a49d44145869622e40a240bb9d4e05fc05d834b0351061609b891280130aa4489800882ff05fc30e80bb069605fc11283b1060105fe05d8ea712321144320416d8d9205b474c4121876207940c240bb9d4e02ec296817f23aa13dca83857707620a1422c945120f209fc06940bb9d4e04840bf801b0026121c2228e2103c648ec3c7821b0be64c8c05d8577186902ee0fd817f0036121c09084451c42078c91d85f301760c642288dab1141078e09084511b5644f40f1412182ae05fc6d5801b1d4e00140018487268e1164228832f0bfa139c0fd82111bf2238c2c0828b1bc607fc2b48121165508460bf8ea708a2115448c83470a95068e5138a4d0a32294a0bfc0610c3a36ac0bf8143027a11440d182850762080619b907883ff2d7c6138b3083c74e840fd8e74835f166c1b3417f835e018432b83b1050a05fa0d7c61d03be01840d141a983be068e22c81858a62065c4ac955a82ff11444d8415788a211542bb866c823704fc36f88b8821359e416440afa9864d1c15f82bd090e1bec55740a781a206040538b068007000c5c1818109de04245c58003170602bc0c0801b149e))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c0224171871e11fa0a8c15f005e0cbc2968151005a0e1c1e387cb0f9a217c42681710b9e062c26d82d308fd062e016806b03b207041e64171870e0f1c3e6884d191a137c176892115f601ac0ec8c170a8231ba0a8c34d02be00bc197889f02e20e2c0c5815106c6324c63084a51242171c03593b7183e188c10983cc82a30e2c0ef8151193231742438e5300d61b2c6018c47268e038c102874b047e05943cc855318a505461c581df232215a443e87cf0f8e139c28885130eba1eec49d81972586019c0a88163190e118c5048817266230e417685c710a619741aa83570c4e180c166825c8317057c017832f03be062c2b484e7127600fc2be853f030e11720c5cc99090e41e403580c1036a395a0b8c34d0252057c017832f0a5a00542e792eb20f206240b880c10326061c3aa80bd036a0a74195893b000a12a41dc418998be07b423d417189de4bac44f8171275256c441341718a5a1214a9a415f805e0cbc296815f0302000c0b88189030214b401682b3099e27640ec83ac831313bc12f81db0b2d05c65c3825f25d6076c2ab415f85da000a08ac0df19a900be298802e808b1ae40c4402f8a5a00bc085934b02e100be2968015042e03041508217018258c49cf811512260d240a381df032e057c01781270cf6062c68d84b506f60114107418b8316085c08a8349005e0304b18939f1226049c33d81df032e057c16a81e304664e720f1c15f0962083a08ac1df042e03040cb815f03c6050c08a863711be12c410c411583be085c060819702c258c429688df04b20f9c08a81f884b3237c0ef82170182065c0b0939f031600bc12c827b065a346c0bb42598a5a085c06081f9802a0a820f1c21701824b0c01780610a5a005449d8079001e07e437c82a103c6096402b8d8f0ce20af2070c0e112c1096603c94730ce2078a0fcc061069a00bc2968015031648445e7893b00f2077cb1892c328e619c40f18709063a1a741e581f883c730ec0f184cd0979085e0178061075106a635c948c8317000401780610752030446f81df273e4b0c000852d002a4b542f7894b0b360e0a017c52d03be058c0cc819707461ae40b88001036a00bca46417180c205c41ba836d112d05c60b880610752077c0b18197017a114c23c80150d7216ac19793c104b61a044818025005105c60ce818f23c605c40a1803f1226148c0c54171833a41e4724841d22a905b67d78126829f160c32783d709b102a670780a91e01039600a84f702ad02de13690de814724e4b19401581460e74b108d75016e0054051839d2c4211c4ac0401582ae028c22880b70176005412688cf08aa13041ce8918802b02dc051839d017622ec072818d2476037c31f801505b61a8c8ba857703f6233c22a816d029e05c450f41a385220f220b8c61303d205c2072c15701460e7405b913d000a116422284550006114445d80bb0bfa139c0fd815905da0f244718291034609ac939902f1616027c12c409181221a6a05bc0bb08a21082051c15704ce167405d80a31a36551c2c5839d15d21a2425984b50a765a7c13e88bb093a06a405b80e48353001412682911415039605d8d8705b502de0ab80e509e1028e1ce8731117602dc05d80a3035248ec31f8e3b0cc60a5c36782dc81470e7422884550c3e185c45d80bb014618ec10b858b2a8e19e42604217817602dc1ce861f0146554c38187310621028e1ce87310c3e185c05b86cf042e0e7422880b70452055c27385fd066210ec36280a30b0a0e2c6b3443b84fa02ec21d433188a202dc114827d017611bc3418331087511be0ab84e7073a02ec83786c5112626fc05140b782ae07ec1ce85dd017622ec30b861f0e62114405b913f274216542c5846f0b7e224205bc39d0bba055c27380bb016d13c61ce8e41117512ae1ce859e893f0a44690850289330e742fa44858a224b0c2d3447d817633b219ac2d505ae00649f441e1826e04f4103837b074e0d7c3b94051888201444e180010b3623340f085d910b10b4e1a085cb0e3e1bbc50c41d785a6541c0eb82d388f612ac19a84a506ea0b4ca6b847e85a70dd423d84a50a5a12140ea83ab07620b4c23e84990b92127c98f8514894318a4a6c42d389e211ec29684a506ea12144f784990b920b4a0ebc47f09560cd425280610932097c08f81d70a720e842424335866a12921ebc1d9094108d60c383d68037006c11a429f8036297a034c29f00d1085e14f821687d3006c1f442118036084208dc29f0235174600d8a38828b0a7c0a245bd853e22e20d4c01b0351002614f80088347006c0d1438b80360e2a07ec01b01f90cae00d832a8357006c0d540438036010a26cc01b09b116ce00d9528822f0a7c08b42e580360b921a9c01b06a5105600d841480f70a7c03d45af80362342154c29f0551094614f825087830a7c1e045a9853e20321b2c29f06c90e9e00d83a68b4f006c495437d853e0df206ec29f01b9168e00d88948b33006c6c445978036378a2cac29f1c21164e00d8dda898f006c2634591803650ea2c5c29f1301043e14f810e8b0f0a7c4f0458380361e92045c29f011514fe00d853e8aeb006ca72456780364dba2afc01b14d100a614f80288ab3006c51f4557803629122a8c01b14cd153600d8a588a93006c532453980362a0a293c01b14e1147600d8a2a8a2b006c53c44fd8036) (ReplayFast.packedGroup 6 0x115c27083511612164c57981790b9e15a403585f11cfd01ee0178012804b0094029c4531b8500965748013065e12d427984790806096a009c453046211e471593a108a6195411885b50676196c03d81f28003014c01285bd002600041da8087010a1dcc2298448804b00942298012804b014c00083bd004a0ecc047c397004f009c17b825a80a7004c229800108f24e8471581268027004c029808f0002066423c93a11b860a6406f84d71c56458c0e180f700a6004c0008479274238ac04791632b022ba419280df098a370c26b839d027e0b0447186430166328c0af841d10c207dc7284013802601ce01780f28027004c029810d0235004e0478053000212ac0ce804b002610d2029c08f03361c5400084ab09020ef41ce83ef01a206740898479049a045c03380f300a6083c6768ba307ca131ca298072822f03442b2410d8002023c255839d005e33b2068c001011e12ac1ce802f19da0432047c13f073a03440478e5902da105c84a408f822e04fc04780d10452190c0928167082e42344198f7682cf393c4198e1c824b03440b6411781a204fc6fd841702da3af2047c44101a2059c0d380012742023c1ce813f0582370c47184430792264409286430c5e02cc651817b02e227a408b93fe834f000423593a082cf0e7409f80d10582000447182290c86057c20e87af1c39057e114908110661602092c0d104a600040928faf0419049606882531f5e049406884810002066409f93a111ae12d422784a704f2277c2838aeb0d52396c20b9096824b034412980012c2611049d0411782de110c0af40f78e82110c28540d1822e034407b811ba56204fc017814307620a1419b40f78002034408983eb01ed034608b80d1021b4ac4017855c81a3043408b92b100ce120400083bd0226012c1f281a707d20344304842b254d043608b92b1073a113c0a182790219045e000839d038e06c4150807103ce045c2278143023609e423c85a302ce0a0208bc1e7073a071c00081b1022e03cc24182a50b7a024c09284af03e5045e0f38071073a071c15282a1000206c40178137027a1b7c04982810b7a0d7c08b8773095e16cc23887ac83cf0e740e382a1054a00040d88013005e04dc09e86df075616f41af877308f216ca0e3c1e7073a0a8415286310c6a00041de81c7254e0d6420284cd03e5079e1ce82a1054a18d437d800103320c440e3c13700e204f43dc85a306be07420acc02f038e1ae40ac402d805a2b5a0e3c02f23b905e62238398827f05e4000813f20d60bdc786413f827e114c1ce80010c8608a40bc81c703ce20cc85741e7827e0004220909c838f05e4000839d0b5a3b7c09f82290c86529c2208edb2302210c1fd8e8a82f300047c0413f827e071c0f38229106e05e40e381e70002226c00086432832111c7e641c780023e040e38001051a41e41ce82170426577a10bc001095600bc1d8421382f202240e3800128c209cc1ac8d1b1b41079e0009086838f05e40008229073a190c13e84471f6e071c88e91151f6a460442187872a123ce20e3c27d000208a41ce81c7073a00047db8179088e115c13e864303ce4fb48c0855b2256411c36b829520f1079e000822904fa210c3c3854710821f6c44d8860838f20dc7f1417980020e74a53800104520e740bc413f80020e74857408f811e1742003c03d027e001c10783ef073a3edc77e83070fba071c3d481e7106d071e77e8e47001e083c09f8037007a071c3bc941d0ada16eca9b843e838f1d4c3b485710f6e4ba2003c20f07de0e747db80371c563bf4134857102f60c1c00386e0806f00dc4a94191873a190c0c88fa728323e720c8c39d0c8620dc0dc9419038d04fe723803f0d2e00f410783ef201100f60d680151c8e083c1098f71007a1774321813f088e064483642139ee2391c2ee806101e6134c00a8e4725aa01e477e82eb12c64122107c1a720bd07e61148051061d079e45a817b0af1071e8038f9d045e439a09ad175026a1a8c0f3835d0cee26ac0e3860e83cf45d409a86a3060a079c2dc835b279107b611e85dd2259078e06280a2839b1bbc2e3418da95a0634ab34125824a3a7a061c03f018504e63968534823704e408d405d839201720e0c6b9082906d61ce945083630e74b44419da652066e1ce842483330e74b0c418b873a07320c4c0bb12c506160008710812f025c1ff4171851206c203fc0330585017602e807e82c34b4c24a415f873a21a20a8c1c30781013629d8151069214c4026854a82a300bc2ee4045808a00bc2ee8009008a09248e29293043a0e24227804c808b054402280090a62114c0a34151808a0024017852d1cea22ec6e1847103090116004815f12760014339804502a100262988009009a114c0ce837502a2077c0cb819d0692560c25a81a0809b06bc01795970a5a22ec22984412c6211d2004c531027600bc296801503be0024a18833b11760ab49a3819b018224c2004c04d0a6204ec017852d002a077c45d8171033a065cb18845f02c60584235843907520024488958a82e314b4017814311760cbc060825b08e208d4317836d136101360af800502860cbc12d831526450116017832f03be011444f8375241e0674236851125d613bc0c485451862209c2e4804d10be1bbca74404586ea00bc197852d03be00b41bb8163241e0e1c0cc809902e2)) (q (ReplayFast.packedGroup 6 0x3ad20c2cf7b050640aa0bdc2ff0541057ea3d847709c5049609285cf02bd05de2e08205049905d67bf817508a60f24785853b006905d67bf804b08c200540098ec519f21dfc3ef8d592136110c23584411c2d05c61768002800300040c6401b8002006a0b6c00106e5059e0008210815f000405740038002000a0afc00106c5026e000809a82b3000428d413f80020b92099c00106a5049e0009286824b000449a406f800201ba08dc0012181045e0008c9881a70004069411380021942086c0012cfd042e000873081f7000460040f780023112079c001180d03c60008c0e81bf000426a40d580022bba068c00118b902de0008c568157000462840a98002306a053c001093502960008492810f00045f940858002305203ec00115b901ee0008be680e7000462540698002317a031c001183901860008c10807b3b0c01e84191d7500f601b84af1d8100de01b853b1d8d00de25b8ec5096a00dc74882f71d6e122422880130882100475f869f08c210ac06a8eb4806f052c2298451080e0fd42208037009600f425791c50b82168421580a500c201a41a480731c7e1e9c043826f00c501ce2e0820c80d3170426e820c80c3093c00287e5152a55fa01ec5c103d20d2c1a3817d070a388412087e4806f0fd42298daf02422ecc0f584830b0d00d6181802e806306840008031006600bc1808af703e6345405d841b0822004c67886070bba0ab4860833b045209f401a8ee5006e115c22382951416040436880aa806f02ec0c48b010542007c00c82d704f638ec8eb403580022bdc01880331a2a07cc017841b006e181a019c00129a607ca018c02f15ee197c0f9841d083234540a18606805f00c401781f32162422c19284190286429a018c02f211607cc7c2804f0452092472d80310836429a018d08b00660ab2017c03103e63e1405d802f00023e1402886a108a6113c220822d007a3b2a018c03103e60c0485890a7034200d472d841319e203fc1a4813d026e460cac1805d03a100d601890b1083e429a018c1f30176004c7c28f1108a6113c76590ad02f6050c35b80350061014e580805280b705dc0d08301069a0f44132405386320cd2027c0010bb9012e00088ba808316348bd8860807b427c07a90ac806f17741568229006709f441b40139e1e004c857853b039d004e0198013058100be0178f0e80273e0c01990891e1e004c852802f083242ba017c53b005d00ce7878f83005e3e0c175842b20b100be18190b280273e0c78782f7028641b2003c3a70ee50006009802f00c2013c01b8007000200cc945805b00fa44f41688013005e018446f8321063e013c32a865b071205040d240338026001c00088df06320cbc23c8e2b04b619c4106804b08e5004e0308033007a00040208007227a004c24c8177009714ec25a93a08083013c02580368027013c0258013073a0ec46768041009714c40424041809e000400386f900260e7404992a704422ba417c403d800e013c0098001073a01cc03c805700c20ec41d5803701e20bd44b1403780260e74167403380c2013c019814b00e60ec2019c007002600041ce803300e601e402b807b044603c42b78962806700dc4f18032806f001c00082d1037644f41c440338296000400380370066419c89f84270ce210c403d913d1ce900de0a580670096037a019c00113de55fc09981bb077a01a423c8d850065001e0538007015100ce2738dcc800f029c0008067000e00f4019800100c201e40538013073a0102003c001006e06044f7806100ce029c0278375000e44fc6df88c700a61c8423c96ab0aae514c5ac4007806e00cc13e80a7041e0fbc0039067083202da003c0a7006609f40cf8067041e0fbc0098001073a11e4003845e806f0014019800100c201e40538013073a00dc020d13f0252220c8fa88c30df203ea01bc00100ce029c01e4033814e013c4f7801300020e74321804101a2019c0078073009600cc06f81b912a22f248cc8333041e00dc0c893830bc20ebc34c82aa81bf00044f7818107e62c7c27780de806700044f7804f014e0104068804b00e600ac03384e7006606041f98b1f01bf1c84a298479163100ce009839d0c8622d40dc822b006605ec2bc84b302ea0be417d8303041e06444b8940f1ecd034605380a98462052c25a80a703e501060538041009e01cc16240a78152029c0278061009a0ec2054c061014e000446f804d0252013c1d588eb009e0eac29d833b0002237c009839d08f2196c32a853d060a0a6c0c286a319da0a84b4181e1126d029e0178061009e004c207800111be04a4196404f814e042c4f7801300020e7443882a5000a060458f84ef00c2013a053c10b00260e7443882a508f238ac28f800100c2186412d408786ca4c8a020c14b008208c2042c07302b101ee009839d19d9014e273957f03024d6c27796968027004c029814303e614ec0008013001e01ec2b3806700a6050c273845308f212042be8673007e0e74002898b014d014e2298001002615f4029886b1ce901ee039801388f2004c03d84570a76114c260888d01520da4181899480f7004c29d805388a6009622b84c28027004c030832f0002009402984e708a60d3403d84570902111c23c8085010e0eac0bc83c9145e0a42043c0011dfe392483c85c506262b9420e8e2b05de27ac24f90bc810b) (ReplayFast.packedGroup 6 0x15b497640bd800a025e5b28097017a2d6c001818108ee4a245ac40bd8006025c2ab818108ee2d6404f83f728fa1fdc42384a0813f14ac9da409796be000c0c0811709de155c048c6832c5d02360468090807b00f40ca40778152018c04392ef00f500f6005807708a600f402780012376115c0bc827101862c0c71a81a2801701dc01e83a1012e030c04f800107b600ac0058e9302e9027e03b83a10186027c29d809713c5027e0f9809788a600c401e80010742166429d80d3068e56844b04077807a01dc04ac0b9029501de076807701fa4a4a03bc34700ee06848c18457097901de01e834703d214ec68f800101a6258201ec34b03e600f4574834b074207a4a83853b026210cc2cc8457088e114c0bc804b28e61e3c0618076807b03b41a58d5506960f5437b834b007a036c2b3853b04a900f61e981b7007a0dc2045c33f1251022631587ab10a221bc0bb864c808717fc02187250ef61d14044937709ca031c6a24089a36220a48a688230fee076ca03942b28fa105c8ca405f873e56ea021c5c30c4e44ba01fc0010056034c68c403b8b9e05c2014c1c906350096630802518b200a4578852500761db4619403b98c2009462c802915e2146424380d124e649c46238429057d00a6294816501a2009462c8725090e4b040148c4724e610dc8e3928f02d21c043818489092e054423a8c4d264605fc2748827101e0a8c6478c24805314a40b2802518b2121c06880290a12125cb488c4c80530344314816518c2121c21492550fee211ca3f815b177500960688477188e18a4243852d15e2074c6308719019a4bfc0c080251866055436083790776313437b83b704ee30941a48250804b034423b8c47090e05bc36685210a1a10a492a87f7108e18a41a78c61007651fc5dd852f004a2bc448d80290612141201dc429090e034423b8c470c52318492a87f7108e51fc5dd941b15e2074c400875f0e3207fc8ca806706f217040b786cd1cc60dba014c48703a6034438c8c03019611dc623925503fe0c5c89a961510021fdc67b875f108e1e34077864b22a6350a012c48701a2095c1308c0323721eac3ff9255003b11dc62340178b9623fa006c09b000309f402f800d003a13cc27b80150096004c7b58b510076000468b818d002e18bc170848c802f003427b8015003a012c0718cb10026000468b818d08c22d4417782eb1f1212d41ef4001803a003427b80151ed6012c279827d0002045401f8275002e0234204401d801a009413e84f3003a012c044802900be0e4c01fc11504e500ee0e2835f022900a600e800d00960094044845300be09f425984a90d9200a42cc88a3001a09f402f8453004a0074025853b0966022425486c9005200ec31780e3007b346ca30403b882a09544f181a28053061c0ef86b9017a07441be80e306b20582012c27d01ca003404b853b2bbe114c4d68013043612a40c28107007605cc061841d2bd9007627b800d807a114c13e803d01ca004c012803f00be00340218095005202244d6858d007222ac10d83f10faa1f7c00e808b05ee3d947bc8419081a3d7caef887f08c2475a04ac01f021e1662021c05f007a009413e803f026e04f42d5840b08a6010c25c852d012a017c13e857b022623c45a4409580be09f4012813d026e010c01e84b9007e00342d58029020a102c296819302e615d43b980e500260fbc2c6803907e21f543ee87890ed20474261853b1a36044ca30809529ea0a9c2db80051dea082c7814043807a010c04bc4530061010e13e803d01ca017c012803f026e04f42d5840b0026086c0068029020a05cc2ba853b007626b42d0842e804b00f4229802501ca57b4455841b1359009601e81a904fa010c012803d035209f4021806480bf03944388287011209f402f81c10ace00fc22381df0a5a115c234818f061a058c025869711dd017e02f80e510e2114c18080658a76370a02fc0e510e209f4143845300be4efc15681430602346c57484f309f622c202fc0e510e2115c27b80e510e209f414384530096111c279805f03960194027833b055a5184084878e80cb0394143887104fa0b6409280650b22105404b93a080cb01141fe405f81ca21c427b8447009609f41438453011214ec25482d90d92019402f91e507fa077c35c818f0afa143c477405f84fa105402f40658286002402fc159079100f6072805f007a004c7b58f89013e019424682e3031a345c13e87050db20eba032c0650ac6027c5d49391002610649cb409f807a3e249c8801300ca07a404f939703e61a9c1a58181016b016c002409f80ca01448c781e9007a3dac02f8563029a03e417c4065807a3dac02f827d2872068202fc15710e100f613e803d10e209fc2ce81b4807b055c032853b16a2004c9cb805f051e00f204ac2b50169017e7b5827d1a3625f45748b5100263a4404f805f24ee12dc25681911751017e29d827d07620d2c0f4834700be001404a8002813f2ba429d827d02e6027c1d8834b03d20d1c02f81d7000a18140014037806e3b02032c18b02ae12345a8812300ca004c13e813882472d44246801304fa048c09cc3a91a2e0b840c6412383d204e48cf4065837e21640f485a5002612349cb80650d5a060411c8123000906462328f7a82474c8c0914065849a4c8c032828f0245062e4e99391031622920c6cf6f051e))) (q (q (ReplayFast.packedGroup 6 0x2fba041cbf5007a2fc400792a3008502062968ad480b3003460f403d80b200f40068c0500c613bc045405989de003402c800f0086017c5fb803d06964efc1ba88790dee07a4031963310461eec08f8beb02520ca41638887231a304c75485250a1604440a24059801a00045ce403d801a1452010c4ef11ed0036006802100021dc2010c00d099200f427e8683067e508429380212aea147201ec00f00864d3428e805f0eda157a006c059001a02049a6803c8103003402c800f0086300c01e838f24b60e44ae7403d80022e6a006c00d00b2076c0078043007a011427780772c6620bc3e8808101061614a014083801e010c04084ef11822f8a040c1df0252244c9be403d81f601140ef81db001e010c277822700f604a49be80671226031491093ac801b01649a6800d09de00f4b198829109a17243244077818a21643ab84e700ce028a01ec00f008601dc9a6803d0c0a2e449778b8e80ef04a4470816b00ce244c27381e280b3016456f807d09de1724048405980b201dc94a80fa80ef016494a808118050166007804300ee497c3b680590103076c28c839b077e1bac9bc4077801e010c054868309de1b74056808700be026a02ccb9b00be2fd2007c229001d00760008b96801f010c00e800f009e18e2007c043001e0d1c04081e9009e02d200ec01d001e020c1d2839f00b2010c04b809f0682391c1a380770b96036a04fcadf17ea1db460f4097801e02e40078043068e02049ea80bd25aa0012041c00f00864efc1a38301010314ec57481f480b30164007839f0102541c0074081801e010c0428c171436172c1a08347009e41aa02cc00f237602140218c170b9646ec9a68adb18320e6c34190790a7641f200ec0010086016400e800100d61dc202cc77103b6074c27f8b96803b00045cd87710136010c0c18b95003a11dc5cb401d8002026c5cd80430682097a007c0170086007402c800f09ea173428a852d0a3a013c26481d5072a00141a18083227a027c265400f80b20074000804300d617340408097002a2e5c060804f000a395c948800f0ada562a04bc52d0103016402180170e4e0764365806b003a025c56d8c1925ba1f2c3ca8059003a005c021804f0102305a04bc01708ee302c56c92dd0f961e5423b8059002e010c0d68c0901030014102809680b3007400b8043014a0214031852d00fa4b743e7875d122e11dc079401d802e010c00e82e90151007600b8043067a005c00e804303ba1ca403585cd079a0814061401d802e010c00e851d00b2132200ec017003a0cf4b1f404380862cc4040852d155902060218b31016e005c39781ef0102144491b408180862cc40278171010102de2ac81d30006010c5988b370e324b7423b92a51659010e59b8043016e005a021c55903b6000c484890b017e2ab40c08b370d0614643b6952507364d545948603077e2cbc35e932d00860afc59640bf80024d3458840b7a52a2ab400e838f2b9d02be31487f280a302bc05d8051009e02fc05b844f08a651ec2038147076102fe02880af000202ec05b8441089e114c02781af092208a42d883e511d1014629d859b00a2049c19d811b017e02dc05d80c703420b5c44384bd08b614c415282cf02f5031e05d81af034202dc0f88b0108b6112c2b040bf8ac602ba05ec1a113660c0205bc0b1016e114c29d859b0176013c15082a5023602f423383610e76068205ec3d10176044c2a78555034217bc04940b7855a02c629d81f2815f166c02881268157039c101409d867609ea04bc3431e7d01ce0e68224800f14b403983ab07620d6c1ac80b1017e11dc0f584f70b0e001c29f8243015d01ce27b957880d30004012804f01a601148354025885a005a00ec4e703be1b540228148802f045c027801d012e000400b802521c20d0403980b71392273403580bd040a3cfc3cb879510c6212c034864880e7009400b8097022e076c1a0874f2b5a1d0c12f868b07ee4ccc03940698682193416986ef0c4a189c1ee86b0804b000408b8017003a316404b81db01a21c94365806b1ca6300c623863f01c601a402281df004a314c5dd804f01825aa40858c6108da30cc99893b10a2641e4081815d0a024d1c12b84291c4204d406c4069988e009462980d10e4a076c4ea8af11d565a3c4db9151225e490441388250192027437586250fce468c4dd842907c611d40a983f7073601042114017890e007424580df022e013c04b8341015601a42438341091613bc06f804520ce11ec2d38017096643ba055c0010a9a008404b834101be00742458069829e097a00ec0ab0a2213dc296801d00d2025c03580cd090e0de4247928902bd02ae0278117010314ac854401d810200742968af0803b0204034848718c21c6404b81d30d960072040c4f701aa02ac1f7800f01021bf406380bb06f214ac04f829308bd02061f7852d00f2003c08b804f012e14aca398477283a0464040834105fa0a2c671907902de05e41d8847d000d036e0278e5681ab013c08b8e56819b11ec1938517094502ae04b81f90155031e2be809e8187013c00240ab822e013c843406989ee01a40558117009e034423b80f701be025c035837900e613b41fc8e7b283a448a034c117009e0344034852d01aa145c27b81eb09f2037c04b806b0a5607b473f847709da003c039809f037a03fca5e857d0176) (ReplayFast.packedGroup 6 0xc70e403d80063dc201bc0031d2100a60018f4e8047000c7bb402180063de200dd15d0019002e0018f7a800f3dcc001c0e50006001c02140038002006c00180d3007d000e00180290a76001c010803f070208ec29b4003806e002c00d80030002001c014853b106e0bb447e400b88a60a84010800b04c600a425b84b5176633b41e783f50b0d002e0108df30542095c028837500360cbc003800d11b2068425b8441096a2ecc3f2800b002e0ca41cf8daf02fa03a2005c00104061e143a8877f0fbe006c001862b00424c0401e87c7234e0ac415792f30046033c036800a806b026c2e48bbb0a9253e4ae78bc508ee01ba00dc021006a006c12a4035806a00fe00381a10a76258201ac34b006a00de00382ba806b00dc2298035045200840008df328ba1dfc3c287830fbe45dc01f82eb017600042c480131d0e1104090837f1e0900fe003844f007d00d622980350052008405d82a1008a098425b8bb307550116014804505d6008401a8029095e170412785c1004238fc6f64045896e000411480211be651743c28007007f000475a8efb00fe415201ac035006f00840038b49083a395201ac4b500530684003c007085600a400380510042345432f823b02e100a6014800700a200844544029800e114c0038029060212d40ab80368053001c0108029096a551c25b8bb3012500a60f980bb00520004003805100420d346f9830b01561dfc3c48309000e01440108d150cbe33dc29940298052114c00340298052001c028802104aa02ec01a8037896e101a01ac3010053001c2158453000e01440108255049e0c6405d8229000237cc055877f22b200a4003805100420954127831901762c0445e805505420adc1f082b501f207ac08940298752009c1a78013006a3be46a18e86804f0d6426840238196033c050400b9c1635147024007800e00c429d800a8037008425f824a801700844d882fd0165001e010803100ca00c401184b300360264003802700160d1c9f2400b873e002a013c11315d251bc197853b09ce19bca768375028204ec31784f3018a009c2b58017000a000c9e68596804f53b4010824f1cda22f47448866803700c40118027096614ec00d866f29da0f3c0cb9547068e349401f401b804e0f3c014866f29da07441e88d1b096614ecaa38021049e0d14a3888670a0a007c071843f0035009e259866f29da551c47a8092804700c429d802101660bdc89840218042009c0118451096e114c2034027804e008c29d8021006d009e0a18026806f080401b82fd1e1900de010820105fa3c0420c8f08804f008417887a080470c04010c02708a6009c011842b096e11440108013006e3a1c78580f508823c1201bc4b7095e0004175803720a241540f28441209d008e01384530046009a016c45116020d2c02283aa804711440108013006a3a1c220844f004603d47854027804e00b40a181a10fca14ec0704027805a04f40a180e50002008400980390b1e080c3bf9159006219bc29d94ed0ee60dac0138821069220dc9f28dff12ca0d3c226902523864202013c14301ca004c2c78001004200e41018785006220dc7808ebb00fe4214256805d004d00b60008021106e00b2021cd0505be0bdc77d402d85ce083a011cf050606427a010c2290042008c02f801700f20cf477e82fd20ba07cc6c18d04804308a401081fb02ad0086011822900be005c000802d0542008402d833d20d5008e030802d0046018c02f813d026e08a402380450085011e05d8052808702ec15281a1075622241b08ae9008d008e02b822900c6081c02f936b00860ad43b9889d00460aea031c32f0452017c00b800103f200b403388c5013601a415c94230f961e540308205047e17041d8823720e10186002853b0065017e114805f01ae016602c80b880bf08a403c804f000a015c05c8bab12c1016e11480d2808704f4021806880b304f4021c34728c62ba402d403d878a508c0b3402d845206cc010c229009d0076b19882b0111003e0f48e6c801b003c021800d254600846018021001a150c0168c05003a2ff428b80fb0b9213dc0f5800f008648c429586f9007a13b45fd812b0dfa4a34665834923063d2a01ed12d00a214ec261401d804203ec00684fd001e010c1dd83790dee2fec27684771d522fe4128953f06922f8a006c01d001a01f200ec01d001e010c0108bff00be0162010c06100f60084570803d067e018c28a84770afe302a031c07b00422b8401e80610e4e0cfc1e387cd109a11dc03184a109d5018e0318060807b01842648c1f007a11dc604403d8e4e55343e6884d0f9e1ffc3ae81d928fa465420b80ae8043008401e8c16804301ec19f83c3029e018439380010b9202041c6955d0f9e20ac01084f512de25ac4ec836700e6189431386850cfe018c3c04081a5d62b6a03dc52d00f601f601e8c1880f714b4030800d182e13d4031c1d901010186031800f0086018403d803d010a04a41a4888480c302940ec803d0152021419c868f0a5a01f4a8787c9108a1a0c4cf892d09da01841bc80f081031724341833f00e50166000803d0102541c5cb403d807a0162040c00f0086020443c86f925464d3460c8085182e2b6c50d868306520b1c44392e3251a1efc606885f12cd02065fa803d17e202042af808717ee020c5f6839517ea00f45f8847729f2)) (q (ReplayFast.packedGroup 5 0x405c88e1006600f2004c009008e000c000834b03d221640df85a500490036001834b008e21e437c800f110600f408686ad00a900260038003000221e437d8715069656ec00a84e70162002400e807700b6006c01382f90966346c25a804b008200a402b80ed0d3600e41e440098002001c00685c900a9001e00080448007000c0008031007a00240268017009e018c003400980060004002c03700a9000e001852d0045000e00a8013000600140048019002a004c00180050012011c01f841f00a9008e031802d000d0026000807500e204dc023804b004a1184004890f055204bc06e4009800201640158065089e110c037400580060014004801980a2011c01f841b00a5002612a80058006000401e8009000a008a004c0010006011c01e8067008a0054009824d00aa081435686450046004400c83ed00bd000e0008003065e139c022805d001200ea001c0010162139c02a8079000600d2013c003004d018e00183b080c3000c14f405d8006087a02cc00301f9013e00182b88093000c15640458006026a021c0030355010600183d88077000c2d7403980062c0a015c003005500de00180d28067000c199403180061862016c003050900a6001897c804b000c5e4402380065372010c00307e5007e00185508033000c5dd401180061522006c00317b1002e00184ba800b01440238053081a106c011803f2cf2091c8cc4003800a000c027805502e20bb401d80a700d6002c01f40058006013c02a803d02e2000c012804f000a0164165400b8286000c0278055008e05c420c81f900a5000e005853b00160144006801102da115c1808295088e000a008c0330015000e13e80530072004c080800300810036005853b0452002c00681f3048a05b419d811b00a201140298029005e068401f916f0092062458087d5003e0b5c3c4805d04110036005853b001a002c124833b02360be407282a11602258c16b812d00c60184665400d8016092408d853b1aaa0be407282a11602258c046807b05ae004400c800d00da016c2d48092801700b402a800b007e01cc20f84b5008d002e016804504fa00c425784b70016010c22084530042079401b403180fa015402984190286011a016c03108a60684180802d00fb07cc01e807d0856014c12a8055011e106421e84f3008d01f6687804480f70a9c04e40038006485a03cc00305e50036164800c80e7000c2c0406f80060f7a036c13f001901a6099800c80cb000c7a94063854e1012030d5450019017e7cb800c80bb0a9c586405ba65e003202bc215001901560018f8080a7000c7ba404780063df2022c0031dc9010e0018f7e807f) (q (ReplayFast.packedGroup 2 0x5400f40098006000400280110696002400680430079002600180070002001400f80110d060d2c058802f049a12cc27985c900164c8c85480eb00d20182002c00f0012004c0008003068e005c2b98004802f07f40d040158d0600bc2b980548027000c00780090129003e0008009001e0124002400f8006) (ReplayFast.packedGroup 0 0x9507000500060028001000e004400480210b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30301 : (runProg 6 (evenMask 217) (s30301,get4 s30301 0) p30301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30301 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,Z7321,(R u1 Z4 1)⟩,⟨(R u26 Z875 26),Z4694,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1811,Z5461,Z1811,Z1811⟩,⟨Z2762,Z6721,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z207 1),Z3883,(R (R Z7523 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1082,(R Z4837 u126 126),Z1082,Z1082⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5863,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u26 Z2972 26),Z6881,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u104 Z397 104),Z4189,Z7696,(R u104 Z397 104)⟩,⟨(R u26 Z1307 26),Z5184,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2319,(R Z6139 u74 74),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,Z4426,Z692,Z692⟩,⟨(R u26 Z1506 26),(R Z5306 u126 126),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7399 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z965,(R Z4728 u126 126),Z965,Z965⟩,⟨(R (R u36 Z1839 36) u40 40),Z5604,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R Z2801 u126 126),(R Z6752 u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R Z270 u38 38),Z3984,(R (R Z7557 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4899 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2119 106),Z5968,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3062 127),(R Z6913 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4244,Z7787,(R u15 Z524 15)⟩,⟨Z1376,Z5205,Z1376,Z1376⟩,⟨(R u102 Z2376 102),(R Z6200 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3270 63),(R Z7108 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4482,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1529,Z5344,Z1529,Z1529⟩,⟨(R u113 Z2575 113),Z6482,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7233 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,Z7451,(R u65 Z65 65)⟩,⟨(R Z996 u24 24),Z4771,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5727,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,Z6784,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z293 102),Z4034,Z7587,(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),(R Z5072 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6024,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3128 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4284,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u26 Z1409 26),Z5243,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6287,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7142 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4530,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5393,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3595,(R Z7261 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R (R Z7503 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1051,Z4795,Z1051,Z1051⟩,⟨Z1977,(R (R Z5752 u124 124) u126 126),Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6815,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4140,Z7655,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),(R Z5101 u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2238,(R (R Z6103 u74 74) u82 82),Z2238,Z2238⟩,⟨Z3203,Z7036,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z646 79),Z4326,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5265,Z1482,Z1482⟩,⟨(R u49 Z2524 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7186 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5417 u124 124) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6667,Z2700,Z2700⟩,⟨Z3644,(R Z7289 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,Z7338,(R u1 Z15 1)⟩,⟨Z938,(R Z4703 u124 124),Z938,Z938⟩,⟨(R Z1815 u100 100),(R Z5486 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),Z6728,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3895,(R (R Z7529 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1086,Z4854,Z1086,Z1086⟩,⟨Z2083,(R Z5867 u126 126),Z2083,Z2083⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z6891 u74 74),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z4193,Z7724,(R u1 Z421 1)⟩,⟨Z1341,(R Z5189 u126 126),Z1341,Z1341⟩,⟨Z2343,(R Z6159 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,Z4450,Z706,Z706⟩,⟨Z1510,(R Z5310 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6412,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7216 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7403 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z970,Z4752,Z970,Z970⟩,⟨Z1871,(R Z5648 u124 124),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6760 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z3998,(R (R Z7561 u24 24) u88 88),Z275⟩,⟨Z1141,(R (R Z4903 u124 124) u126 126),Z1141,Z1141⟩,⟨(R u106 Z2165 106),Z5980,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3086,(R (R Z6918 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4248 u124 124),Z7795,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,Z5210,Z1390,Z1390⟩,⟨(R u102 Z2383 102),(R Z6216 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3274 63),(R Z7116 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4494,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5351 u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2608 49),Z6519,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3540,(R Z7237 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R (R Z7489 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1016,Z4778,Z1016,Z1016⟩,⟨(R u102 Z1955 102),Z5739,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6795 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4042 u124 124),Z7602,(R u15 Z305 15)⟩,⟨(R u26 Z1236 26),Z5080,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2193,Z6043,Z2193,Z2193⟩,⟨(R u127 Z3164 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4296,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u76 Z1428 76),Z5247,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2478 u40 40),Z6316,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,(R Z7166 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4537,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,Z5404,Z1629,Z1629⟩,⟨(R u36 Z2664 36),Z6595,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3615,(R Z7266 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3866,(R (R Z7508 u24 24) u88 88),(R u36 Z148 36)⟩,⟨Z1058,Z4801,Z1058,Z1058⟩,⟨(R Z2002 u40 40),Z5828,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z6830,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z4158,Z7674,Z354⟩,⟨(R u26 Z1295 26),(R Z5137 u126 126),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u36 Z2247 36),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3237 63),(R (R Z7041 u74 74) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4350,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z5287,Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7191 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4638,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5441 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),Z6679,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3656,(R (R Z7293 u24 24) u88 88),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,Z7342,(R u65 Z21 65)⟩,⟨Z948,Z4712,Z948,Z948⟩,⟨(R u36 Z1822 36),Z5500,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),(R Z6735 u74 74),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3943,(R (R Z7535 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1096,(R Z4858 u126 126),Z1096,Z1096⟩,⟨(R Z2105 u42 42),(R (R Z5871 u124 124) u126 126),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3031 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,Z7732,(R u65 Z449 65)⟩,⟨Z1361,Z5193,Z1361,Z1361⟩,⟨Z2348,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3262 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z713,Z4458,Z713,Z713⟩,⟨Z1514,Z5315,Z1514,Z1514⟩,⟨(R u49 Z2549 49),Z6435,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3508,(R Z7221 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R (R Z7409 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z978,Z4757,Z978,Z978⟩,⟨(R Z1894 u38 38),Z5660,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z283 102),Z4006,(R (R Z7565 u24 24) u88 88),(R u102 Z283 102)⟩,⟨(R Z1153 u24 24),Z5061,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2173 106),Z5996,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3093,Z6936,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),Z4256,Z7852,(R u79 Z555 79)⟩,⟨(R u26 Z1395 26),Z5218,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6227 u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7127 u74 74),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z737 15),Z4502,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5365,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2622 113),Z6547,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,(R Z7247 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R (R Z7495 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),(R Z4782 u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5744,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2886,(R (R Z6800 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z4122,Z7626,(R u15 Z320 15)⟩,⟨Z1274,(R Z5086 u124 124),Z1274,Z1274⟩,⟨Z2205,Z6059,Z2205,Z2205⟩,⟨Z3194,Z6992,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4304,Z618,Z618⟩,⟨Z1464,Z5254,Z1464,Z1464⟩,⟨(R u104 Z2497 104),(R (R Z6354 u24 24) u88 88),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3378,(R Z7175 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4542,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1645,Z5408,Z1645,Z1645⟩,⟨Z2680,Z6608,Z2680,Z2680⟩,⟨Z3619,(R Z7279 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3875,(R (R Z7512 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1069,Z4808,Z1069,Z1069⟩,⟨(R u104 Z2010 104),(R Z5834 u126 126),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2952 113),Z6843,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4174,Z7683,(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1299 26),(R Z5146 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 Z2269 106),(R Z6120 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3242 63),(R (R Z7050 u74 74) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,Z4356,Z669,Z669⟩,⟨Z1497,(R Z5291 u126 126),Z1497,Z1497⟩,⟨(R u113 Z2532 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z811,(R Z4646 u126 126),Z811,Z811⟩,⟨(R (R Z1737 u38 38) u42 42),Z5450,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2732 113),Z6703,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,(R (R Z7308 u24 24) u88 88),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,Z7389,(R u65 Z25 65)⟩,⟨Z960,(R Z4720 u126 126),Z960,Z960⟩,⟨(R u36 Z1832 36),(R Z5505 u126 126),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2791 102),(R Z6747 u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z247,(R Z3971 u126 126),(R (R Z7541 u24 24) u88 88),Z247⟩,⟨Z1112,Z4894,Z1112,Z1112⟩,⟨(R u106 Z2112 106),(R Z5960 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3042,(R Z6908 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u26 Z465 26),Z4238,Z7760,(R u26 Z465 26)⟩,⟨Z1369,Z5200,Z1369,Z1369⟩,⟨Z2364,(R Z6186 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R Z7102 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4466 u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u26 Z1518 26),Z5324,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2569 113),Z6455,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3514,(R Z7226 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7433,(R u1 Z43 1)⟩,⟨Z985,(R Z4766 u124 124),Z985,Z985⟩,⟨(R u102 Z1900 102),(R Z5700 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),Z6777,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4026,Z7575,(R u102 Z289 102)⟩,⟨Z1171,Z5068,Z1171,Z1171⟩,⟨(R u106 Z2183 106),Z6011,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3097,(R (R Z6948 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z600 76),Z4268,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1401,Z5235,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6255,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7134 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4510 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5370,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6559,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,(R Z7256 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3856,(R (R Z7499 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1025,Z4788,Z1025,Z1025⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5748 u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 Z2899 104),(R (R Z6804 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z335 79),Z4127,Z7642,(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),Z5094,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2224,Z6084,Z2224,Z2224⟩,⟨Z3198,Z7007,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),(R Z4312 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z5260,Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R Z7182 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z766 15),(R Z4548 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R Z5413 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2696 u100 100),Z6619,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3637,(R Z7284 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3879,(R (R Z7519 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1074,(R Z4812 u126 126),Z1074,Z1074⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5857,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2958 113),Z6859,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4182 u124 124),Z7688,(R u104 Z386 104)⟩,⟨(R u26 Z1303 26),Z5168,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2295,(R Z6130 u74 74),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R Z4366 u126 126),Z688,Z688⟩,⟨Z1502,(R Z5302 u126 126),Z1502,Z1502⟩,⟨(R u113 Z2536 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4682,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1770 36),Z5456,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),Z6716,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,(R (R Z7316 u24 24) u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,Z7331,(R u1 Z5 1)⟩,⟨Z887,Z4696,Z887,Z887⟩,⟨(R Z1812 u100 100),(R Z5462 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z6722,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3884,(R (R Z7526 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1083,(R Z4848 u126 126),Z1083,Z1083⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5864 u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u26 Z2978 26),Z6882,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4190,Z7700,(R Z400 u88 88)⟩,⟨(R u26 Z1308 26),(R Z5185 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2328,(R Z6147 u74 74),Z2328,Z2328⟩,⟨(R u127 Z3254 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,Z4428,Z694,Z694⟩,⟨(R u26 Z1507 26),Z5307,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7400 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z966,(R (R Z4730 u124 124) u126 126),Z966,Z966⟩,⟨(R (R u36 Z1841 36) u40 40),Z5605,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨Z2806,(R Z6754 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z271 u38 38),Z3986,(R (R Z7558 u24 24) u88 88),(R Z271 u38 38)⟩,⟨(R Z1127 u82 82),(R Z4900 u126 126),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2135,(R (R Z5974 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6914 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4245 u124 124),Z7788,(R u15 Z531 15)⟩,⟨Z1382,(R Z5206 u124 124),Z1382,Z1382⟩,⟨Z2378,(R Z6203 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3271 63),(R Z7109 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4484,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1534,Z5348,Z1534,Z1534⟩,⟨Z2594,Z6483,Z2594,Z2594⟩,⟨Z3528,(R Z7234 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,Z7458,(R u65 Z68 65)⟩,⟨Z1004,Z4772,Z1004,Z1004⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5728,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2859,Z6790,Z2859,Z2859⟩⟩,⟨⟨Z294,Z4036,Z7594,Z294⟩,⟨(R Z1180 u88 88),Z5073,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6028,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u63 Z3140 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4290,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1412,Z5244,Z1412,Z1412⟩,⟨Z2454,(R (R Z6294 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3325,(R Z7144 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4532,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5394,Z1606,Z1606⟩,⟨Z2652,Z6581,Z2652,Z2652⟩,⟨Z3596,(R Z7262 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R (R Z7504 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1052,Z4796,Z1052,Z1052⟩,⟨Z1989,Z5824,Z1989,Z1989⟩,⟨(R u49 Z2926 49),Z6817,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,Z7656,(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5116,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2240,(R (R Z6104 u74 74) u82 82),Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R (R Z7037 u74 74) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4328,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,(R Z5266 u124 124),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3415,(R Z7187 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z787 79),Z4630,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6672,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3645,(R Z7290 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7339,(R u1 Z18 1)⟩,⟨Z940,(R Z4704 u124 124),Z940,Z940⟩,⟨Z1817,(R Z5487 u126 126),Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z6729,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3911,(R (R Z7530 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1093,Z4855,Z1093,Z1093⟩,⟨Z2096,(R (R Z5868 u124 124) u126 126),Z2096,Z2096⟩,⟨Z3018,(R Z6898 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4195,Z7727,(R u1 Z426 1)⟩,⟨Z1343,(R Z5190 u124 124),Z1343,Z1343⟩,⟨Z2344,(R Z6162 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z707,Z4452,Z707,Z707⟩,⟨(R u26 Z1511 26),(R Z5311 u126 126),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2546 49),Z6414,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z7217 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7405 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z972,Z4753,Z972,Z972⟩,⟨Z1886,(R Z5650 u124 124),Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4000,(R (R Z7562 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1142,Z5057,Z1142,Z1142⟩,⟨(R u106 Z2167 106),Z5983,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3087,Z6920,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4250 u126 126),Z7812,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1392,Z5211,Z1392,Z1392⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6219 u82 82),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3298 127),(R Z7123 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4496,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5352,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2609 49),Z6536,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3542,(R Z7243 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R (R Z7490 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4779,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1957 102),Z5740,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6796 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4044 u124 124),Z7604,(R u15 Z308 15)⟩,⟨(R u26 Z1241 26),Z5083,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2197,(R (R Z6046 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u127 Z3165 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4298,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u76 Z1437 76),Z5250,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2479 u40 40),Z6335,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3352,(R Z7167 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4538,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),Z5405,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,Z6596,Z2665,Z2665⟩,⟨Z3616,(R Z7268 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3868,(R (R Z7509 u24 24) u88 88),(R u36 Z160 36)⟩,⟨Z1059,Z4802,Z1059,Z1059⟩,⟨(R u104 Z2004 104),Z5829,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2943 113),Z6835,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4166,Z7676,(R Z375 u40 40)⟩,⟨(R u26 Z1296 26),Z5143,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2248,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2248,Z2248⟩,⟨(R u63 Z3238 63),(R (R Z7043 u74 74) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4353,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z5288,Z1494,Z1494⟩,⟨(R u113 Z2529 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z7192 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4640,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5442 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6683,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,Z7296,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7343,(R u65 Z22 65)⟩,⟨Z949,(R Z4714 u124 124),Z949,Z949⟩,⟨(R u36 Z1826 36),(R Z5502 u126 126),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2782 102),(R Z6738 u74 74),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3959,(R (R Z7536 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1100 u24 24),Z4879,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2107 u42 42),(R (R Z5872 u124 124) u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3035 63),(R Z6904 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,Z7736,(R u65 Z450 65)⟩,⟨Z1363,Z5195,Z1363,Z1363⟩,⟨Z2351,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R Z7096 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,Z4460,Z717,Z717⟩,⟨Z1515,Z5316,Z1515,Z1515⟩,⟨(R u49 Z2550 49),Z6438,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3509,(R Z7222 u82 82),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R (R Z7410 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z979,Z4763,Z979,Z979⟩,⟨(R Z1896 u38 38),(R Z5661 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6767,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4008,(R (R Z7566 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R Z1154 u24 24),Z5062,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2174 106),Z6000,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3094,Z6937,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),Z4262,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1396 26),Z5219,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7128 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),Z4504,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5367,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6551,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3574,(R Z7248 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R (R Z7496 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R Z4783 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5745 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6801 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4124,Z7627,(R u79 Z328 79)⟩,⟨Z1280,(R Z5087 u126 126),Z1280,Z1280⟩,⟨Z2212,Z6063,Z2212,Z2212⟩,⟨Z3195,Z6998,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),(R Z4306 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,Z5255,Z1469,Z1469⟩,⟨(R u104 Z2498 104),(R (R Z6355 u24 24) u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3380,(R Z7176 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),Z4544,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),Z5409,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2686,Z6611,Z2686,Z2686⟩,⟨Z3620,(R Z7281 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3876,(R (R Z7513 u24 24) u88 88),(R u76 Z178 76)⟩,⟨Z1070,Z4809,Z1070,Z1070⟩,⟨(R u104 Z2013 104),Z5853,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2953 113),Z6845,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4176,Z7685,(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1300 26),(R Z5147 u126 126),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6122 u74 74),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3244 63),(R (R Z7052 u74 74) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,Z4358,Z671,Z671⟩,⟨Z1499,Z5299,Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4648 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5451,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2733 113),(R Z6713 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,(R (R Z7309 u24 24) u88 88),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,Z7392,(R u65 Z26 65)⟩,⟨Z961,(R Z4722 u124 124),Z961,Z961⟩,⟨(R u36 Z1833 36),(R Z5506 u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2792,(R Z6748 u82 82),Z2792,Z2792⟩⟩,⟨⟨Z249,Z3978,(R (R Z7542 u24 24) u88 88),Z249⟩,⟨Z1122,(R Z4896 u124 124),Z1122,Z1122⟩,⟨(R u106 Z2113 106),(R Z5963 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R Z6909 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4240,Z7764,(R u26 Z476 26)⟩,⟨Z1370,Z5202,Z1370,Z1370⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6194 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R Z7104 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,(R Z4468 u126 126),Z721,Z721⟩,⟨(R u26 Z1519 26),(R Z5325 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2570 113),Z6463,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,(R Z7227 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,Z7443,(R u1 Z44 1)⟩,⟨Z986,(R Z4767 u126 126),Z986,Z986⟩,⟨(R u102 Z1906 102),(R Z5704 u126 126),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z290,Z4028,Z7577,Z290⟩,⟨Z1174,Z5069,Z1174,Z1174⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6012,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z3124,(R (R Z6949 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z601 76),Z4270,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6260,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R Z7135 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4512 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5371 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6563,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7257 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R (R Z7500 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1037,Z4791,Z1037,Z1037⟩,⟨(R u102 Z1968 102),(R Z5749 u126 126),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 Z2902 104),(R (R Z6805 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4128,Z7643,(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),Z5098,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,Z6087,Z2229,Z2229⟩,⟨Z3199,Z7013,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z632 15),Z4318,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1479,Z5262,Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R Z7183 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R Z4550 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),(R Z5414 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6656,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3639,(R Z7285 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R (R Z7520 u24 24) u88 88),Z194⟩,⟨Z1075,Z4827,Z1075,Z1075⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5859 u126 126),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2961,Z6875,Z2961,Z2961⟩⟩,⟨⟨Z390,(R Z4184 u124 124),Z7692,Z390⟩,⟨(R u26 Z1304 26),Z5178,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2300,(R Z6131 u74 74),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R Z4368 u126 126),Z689,Z689⟩,⟨Z1503,Z5303,Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4686 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1771 36),Z5458,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2750,(R (R Z6717 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3683,(R (R Z7317 u24 24) u88 88),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3699,Z7332,(R u1 Z9 1)⟩,⟨Z917,Z4698,Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5463 u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2768,Z6723,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R (R Z7527 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1084,Z4851,Z1084,Z1084⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5865 u126 126),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u26 Z2980 26),(R (R Z6884 u74 74) u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z406,Z4191,Z7702,Z406⟩,⟨(R u26 Z1310 26),Z5187,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2339,(R Z6148 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3255 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨Z1508,(R Z5308 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6406,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7401 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z967,(R (R Z4732 u124 124) u126 126),Z967,Z967⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5606 u124 124),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u63 Z2808 63),(R Z6755 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3988,(R (R Z7559 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4901 u124 124),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 Z2163 106),(R (R Z5975 u24 24) u88 88),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3068 u124 124),(R Z6915 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4246 u124 124),Z7790,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,(R Z5207 u126 126),Z1388,Z1388⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6212 u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3272 63),(R Z7114 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4490,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1540,Z5349,Z1540,Z1540⟩,⟨(R u49 Z2597 49),Z6487,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7235 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3823,Z7459,(R (R Z87 u74 74) u82 82)⟩,⟨Z1005,Z4773,Z1005,Z1005⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5729,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2860,(R (R Z6793 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z300,Z4038,Z7596,Z300⟩,⟨Z1181,Z5075,Z1181,Z1181⟩,⟨Z2189,(R Z6035 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4292,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1425,(R Z5245 u124 124),Z1425,Z1425⟩,⟨(R Z2475 u40 40),Z6298,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3326,(R Z7163 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4534,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),(R Z5395 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2653 36),Z6584,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3613,(R Z7263 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3863,(R (R Z7506 u24 24) u88 88),Z139⟩,⟨Z1053,(R Z4797 u124 124),Z1053,Z1053⟩,⟨Z1990,Z5825,Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z6826,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z4146,Z7657,Z349⟩,⟨(R u26 Z1293 26),(R Z5125 u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2241,(R Z6107 u74 74),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4338,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R Z5267 u126 126),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),Z4634,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6675,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3652,(R Z7291 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7340,(R u65 Z19 65)⟩,⟨Z941,(R Z4706 u126 126),Z941,Z941⟩,⟨(R u36 Z1820 36),Z5495,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2777 u38 38),(R (R Z6731 u74 74) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3927,(R (R Z7531 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1094,Z4856,Z1094,Z1094⟩,⟨Z2102,(R Z5869 u124 124),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z6899 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,Z7729,(R u65 Z446 65)⟩,⟨Z1355,(R Z5191 u126 126),Z1355,Z1355⟩,⟨Z2345,(R Z6163 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z711,Z4454,Z711,Z711⟩,⟨(R u26 Z1512 26),(R (R Z5312 u124 124) u126 126),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2547 49),Z6416,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z7218 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R Z7406 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z973,Z4755,Z973,Z973⟩,⟨(R Z1892 u38 38),(R (R Z5652 u124 124) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2823 63),(R Z6763 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z281,Z4002,(R (R Z7563 u24 24) u88 88),Z281⟩,⟨(R Z1150 u24 24),Z5058,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2168 106),Z5991,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3091,Z6929,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z550 79),(R Z4252 u126 126),Z7843,(R u79 Z550 79)⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨(R u106 Z2387 106),(R Z6222 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3299 127),(R Z7124 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4498,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1550 u126 126),Z5360,(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,(R Z7244 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R (R Z7491 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4780,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1959 102),(R Z5741 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6797 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4046 u126 126),Z7623,(R u15 Z309 15)⟩,⟨(R u26 Z1242 26),Z5084,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2203,(R (R Z6047 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3166 127),Z6973,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4300,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5252,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u104 Z2491 104),(R (R Z6350 u24 24) u88 88),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3372,(R Z7171 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4539,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),(R Z5406 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2666 36),Z6598,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3617,(R Z7269 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,(R (R Z7510 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1063,Z4805,Z1063,Z1063⟩,⟨(R u104 Z2007 104),(R Z5831 u126 126),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2946 113),Z6836,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,Z7679,(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1297 26),Z5144,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u36 Z2250 36),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3239 63),(R (R Z7044 u74 74) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4354,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5289,Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7193 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z792 79),(R Z4642 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6684,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3663,Z7304,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7350,(R u65 Z23 65)⟩,⟨Z950,(R Z4716 u124 124),Z950,Z950⟩,⟨(R u36 Z1827 36),Z5503,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2783,(R Z6739 u74 74),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z239 65),Z3963,(R (R Z7537 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1110,(R Z4881 u124 124),Z1110,Z1110⟩,⟨(R Z2108 u42 42),Z5956,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6905 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4224,Z7745,(R u65 Z452 65)⟩,⟨Z1364,Z5196,Z1364,Z1364⟩,⟨Z2352,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2352,Z2352⟩,⟨Z3264,(R Z7097 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R Z718 u74 74),(R Z4462 u124 124),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1516,Z5319,Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6442,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,(R Z7223 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,Z7412,(R u1 Z41 1)⟩,⟨Z980,Z4764,Z980,Z980⟩,⟨Z1897,(R Z5662 u126 126),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6768,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z287,Z4018,Z7567,Z287⟩,⟨Z1167,Z5065,Z1167,Z1167⟩,⟨(R u106 Z2176 106),Z6007,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3095,(R (R Z6946 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z557 79),Z4264,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1398 26),(R Z5220 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6238 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R Z7129 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4506 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5368,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6552,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,(R Z7254 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R (R Z7497 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4784,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5746 u126 126),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6802 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4125,Z7631,(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z5090,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,Z6068,Z2214,Z2214⟩,⟨Z3196,Z6999,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R Z4308 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R Z5256 u124 124),Z1470,Z1470⟩,⟨Z2499,(R (R Z6356 u24 24) u88 88),Z2499,Z2499⟩,⟨Z3392,(R Z7177 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R Z4545 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),(R Z5411 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6612,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3632,(R Z7282 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3877,(R (R Z7517 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1071,Z4810,Z1071,Z1071⟩,⟨Z2029,(R Z5855 u124 124),Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6851,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z4178,Z7686,Z380⟩,⟨(R u26 Z1301 26),Z5166,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u76 Z2275 76),(R Z6123 u74 74),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3247 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z678,(R Z4362 u124 124),Z678,Z678⟩,⟨Z1500,Z5300,Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4678,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5452 u124 124),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2739 113),(R Z6714 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R (R Z7310 u24 24) u88 88),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,Z7395,(R u65 Z27 65)⟩,⟨Z962,(R Z4724 u124 124),Z962,Z962⟩,⟨(R u36 Z1834 36),(R Z5507 u126 126),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2795 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z258,Z3980,(R (R Z7543 u24 24) u88 88),Z258⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4897 u126 126),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2115 106),(R Z5964 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R Z6911 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4241,Z7766,(R (R Z481 u12 12) u42 42)⟩,⟨Z1371,Z5203,Z1371,Z1371⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6195 u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z7106 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z722 u74 74),Z4470,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1520,(R Z5326 u126 126),Z1520,Z1520⟩,⟨(R u113 Z2572 113),Z6471,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,(R Z7230 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7444,(R u1 Z45 1)⟩,⟨Z990,Z4768,Z990,Z990⟩,⟨(R u102 Z1907 102),(R (R Z5707 u124 124) u126 126),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2850 127),Z6782,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4030,Z7578,(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),Z5070,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6019,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u63 Z3125 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4272,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1405 26),Z5241,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6271,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3322,(R Z7136 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z745 79),Z4522,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5372 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7259 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R (R Z7501 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1046,Z4793,Z1046,Z1046⟩,⟨(R u102 Z1969 102),(R Z5750 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2907 u88 88),Z6809,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,Z7647,(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),Z5099,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2236,Z6091,Z2236,Z2236⟩,⟨Z3200,Z7015,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4320,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z5263,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R Z7184 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),(R Z4552 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1659,(R Z5415 u124 124),Z1659,Z1659⟩,⟨(R (R Z2698 u100 100) u124 124),Z6659,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3641,(R Z7286 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3881,(R (R Z7521 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1076,Z4832,Z1076,Z1076⟩,⟨(R u104 Z2064 104),(R Z5860 u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,Z6877,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z392 104),(R Z4186 u126 126),Z7693,(R u104 Z392 104)⟩,⟨(R u26 Z1305 26),Z5179,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2304,(R Z6135 u74 74),Z2304,Z2304⟩,⟨(R u127 Z3251 127),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4422,Z690,Z690⟩,⟨Z1504,Z5304,Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4688 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨Z2753,Z6719,Z2753,Z2753⟩,⟨Z3684,(R (R Z7318 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3701,Z7335,(R u1 Z12 1)⟩,⟨Z922,Z4700,Z922,Z922⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2771,Z6727,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R (R Z7528 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1085,Z4853,Z1085,Z1085⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5866 u124 124),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u26 Z2983 26),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4192,Z7704,(R u1 Z415 1)⟩,⟨(R u26 Z1311 26),(R Z5188 u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2342,(R Z6151 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,Z4448,Z705,Z705⟩,⟨Z1509,(R Z5309 u126 126),Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z6410,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R Z7215 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z7402 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z969,Z4751,Z969,Z969⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5607 u126 126),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u63 Z2811 63),(R Z6759 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3990,(R (R Z7560 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1129,(R Z4902 u126 126),Z1129,Z1129⟩,⟨(R u106 Z2164 106),(R (R Z5976 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3085,(R Z6916 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4247 u124 124),Z7792,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,Z5209,Z1389,Z1389⟩,⟨(R u106 Z2381 106),(R Z6215 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3273 63),(R Z7115 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4492,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1547 u90 90),(R Z5350 u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2598 49),Z6492,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,(R Z7236 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7465,Z88⟩,⟨Z1006,Z4776,Z1006,Z1006⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5730 u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2880 u40 40),(R (R Z6794 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z4040,Z7600,(R u15 Z302 15)⟩,⟨Z1235,Z5077,Z1235,Z1235⟩,⟨Z2191,Z6042,Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4294,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u76 Z1426 76),(R Z5246 u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2477,Z6311,Z2477,Z2477⟩,⟨Z3327,(R Z7164 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R Z5396 u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2659 36),Z6587,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3614,(R Z7264 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R (R Z7507 u24 24) u88 88),Z141⟩,⟨Z1057,(R Z4798 u126 126),Z1057,Z1057⟩,⟨(R Z2001 u40 40),(R Z5827 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,Z6829,Z2935,Z2935⟩⟩,⟨⟨Z353,Z4148,Z7664,Z353⟩,⟨(R u26 Z1294 26),Z5127,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2242,(R Z6110 u74 74),Z2242,Z2242⟩,⟨(R u63 Z3235 63),(R (R Z7040 u74 74) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4348,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z5286,Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7190 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4636,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5440,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6676,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3654,(R Z7292 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,Z7341,(R u65 Z20 65)⟩,⟨Z943,Z4710,Z943,Z943⟩,⟨(R u36 Z1821 36),Z5496,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2778 u38 38),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3931,(R (R Z7534 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1095,(R Z4857 u124 124),Z1095,Z1095⟩,⟨(R Z2104 u42 42),(R Z5870 u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6901 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4204,Z7731,(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5192 u124 124) u126 126),Z1357,Z1357⟩,⟨Z2347,(R Z6168 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,Z4456,Z712,Z712⟩,⟨(R u26 Z1513 26),Z5314,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2548 49),Z6432,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R Z7219 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R (R Z7408 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z974,Z4756,Z974,Z974⟩,⟨(R Z1893 u38 38),Z5659,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6764,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4004,(R (R Z7564 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R Z1151 u24 24),Z5060,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2170 106),Z5992,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3092,(R (R Z6932 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z551 79),Z4254,Z7847,(R u79 Z551 79)⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨(R u102 Z2389 102),(R Z6223 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3300 127),(R Z7126 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4500,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5362 u126 126),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2621 113),Z6540,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3563,(R Z7246 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R (R Z7493 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4781,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5743,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6798 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4048 u126 126),Z7624,(R u15 Z314 15)⟩,⟨Z1273,Z5085,Z1273,Z1273⟩,⟨Z2204,Z6051,Z2204,Z2204⟩,⟨(R Z3175 u126 126),Z6979,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4302,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1447,Z5253,Z1447,Z1447⟩,⟨Z2492,(R (R Z6352 u24 24) u88 88),Z2492,Z2492⟩,⟨Z3375,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),Z4540,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1644,(R Z5407 u126 126),Z1644,Z1644⟩,⟨(R u36 Z2667 36),Z6607,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3618,(R Z7271 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3874,(R (R Z7511 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1065,Z4807,Z1065,Z1065⟩,⟨(R u104 Z2009 104),(R Z5833 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2947 113),Z6838,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,Z7682,(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1298 26),Z5145,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u36 Z2259 36),(R Z6118 u74 74),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3241 63),(R (R Z7048 u74 74) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4355,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z5290 u124 124),Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z794 79),(R Z4644 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6695,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,(R (R Z7307 u24 24) u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,Z7352,(R u65 Z24 65)⟩,⟨Z952,(R Z4718 u126 126),Z952,Z952⟩,⟨(R u36 Z1828 36),(R Z5504 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2789 102),(R Z6745 u74 74),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z244,(R Z3966 u124 124),(R (R Z7538 u24 24) u88 88),Z244⟩,⟨Z1111,(R Z4882 u126 126),Z1111,Z1111⟩,⟨(R u106 Z2110 106),(R Z5959 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),(R Z6907 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4234,Z7747,(R Z455 u74 74)⟩,⟨Z1366,Z5197,Z1366,Z1366⟩,⟨Z2358,(R Z6184 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7098 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4464 u124 124),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u26 Z1517 26),Z5323,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2568 113),Z6448,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3512,(R Z7224 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7423,(R u1 Z42 1)⟩,⟨Z984,Z4765,Z984,Z984⟩,⟨(R u102 Z1899 102),Z5699,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z6776,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4020,Z7574,(R u102 Z288 102)⟩,⟨Z1168,Z5067,Z1168,Z1168⟩,⟨(R u106 Z2179 106),Z6008,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3096,(R (R Z6947 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),Z4266,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1399,(R Z5221 u126 126),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6240 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R Z7132 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4508 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5369,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,(R Z7255 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R (R Z7498 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1023,Z4786,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5747,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z6803 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z334 79),Z4126,Z7640,(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z5091,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2217,Z6071,Z2217,Z2217⟩,⟨Z3197,Z7006,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z5257 u126 126),Z1471,Z1471⟩,⟨Z2503,(R (R Z6359 u24 24) u88 88),Z2503,Z2503⟩,⟨Z3393,(R Z7180 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z762 15),(R Z4546 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1655,Z5412,Z1655,Z1655⟩,⟨(R Z2695 u124 124),Z6615,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3635,(R Z7283 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3878,(R (R Z7518 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z1072,(R Z4811 u124 124),Z1072,Z1072⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5856 u126 126),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2956 113),Z6855,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4180,Z7687,(R u104 Z383 104)⟩,⟨(R u26 Z1302 26),Z5167,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6126 u74 74),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3248 127),(R Z7065 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z684,(R Z4364 u124 124),Z684,Z684⟩,⟨(R u26 Z1501 26),(R Z5301 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2535 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4680,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R Z5453 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6715,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,(R (R Z7315 u24 24) u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3749,Z7396,(R u65 Z28 65)⟩,⟨Z964,(R Z4726 u126 126),Z964,Z964⟩,⟨(R u36 Z1838 36),(R (R Z5508 u124 124) u126 126),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2798 102),(R Z6751 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z261,Z3982,(R (R Z7545 u24 24) u88 88),Z261⟩,⟨(R (R Z1124 u82 82) u88 88),Z4898,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2116 106),Z5967,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z6912 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4242,Z7768,Z512⟩,⟨Z1375,Z5204,Z1375,Z1375⟩,⟨(R u106 Z2375 106),(R Z6196 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3269 63),(R Z7107 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z723 u74 74),Z4472,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1528,Z5341,Z1528,Z1528⟩,⟨(R u113 Z2573 113),Z6475,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,(R Z7232 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,Z7450,(R u65 Z62 65)⟩,⟨(R Z995 u24 24),Z4769,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1923,Z5726,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6783,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4032,Z7583,(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),(R Z5071 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6023,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u63 Z3127 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4282,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u26 Z1407 26),Z5242,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6275,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R Z7140 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5391,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7260 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R (R Z7502 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1048,Z4794,Z1048,Z1048⟩,⟨(R u102 Z1975 102),(R Z5751 u126 126),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2914 49),Z6813,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,Z7649,(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),(R Z5100 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2237,Z6095,Z2237,Z2237⟩,⟨Z3201,Z7034,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),Z4322,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,Z5264,Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7185 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4626,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5416 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6663,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3642,(R Z7287 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3882,(R (R Z7522 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1081,(R Z4836 u124 124),Z1081,Z1081⟩,⟨(R u104 Z2066 104),(R (R Z5862 u124 124) u126 126),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u26 Z2969 26),Z6878,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4188 u126 126),Z7694,(R u104 Z394 104)⟩,⟨(R u26 Z1306 26),Z5183,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2318,(R Z6136 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,Z4424,Z691,Z691⟩,⟨(R u26 Z1505 26),(R Z5305 u124 124),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2539 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4692 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,Z5460,Z1808,Z1808⟩,⟨Z2755,Z6720,Z2755,Z2755⟩,⟨Z3686,(R (R Z7319 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30301 ok30301)

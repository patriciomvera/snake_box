import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33083 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473729) (lf 9003001997752602951730) (lf 90119)) (node (lf 1826971) (lf 819738698689380376) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 860278797688422412) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 6272559594774731063308) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3252619) (lf 8560280153176907939914) (lf 1138699)) (node (lf 129204361715851) (lf 138548935098396) (lf 129204361715851) (lf 129204361715851)) (node (lf 1777753) (lf 1004411579695415334) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 8707836057283482812428) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 100060054863916) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 837769591349788726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1062972120894373958) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 8707854076080038838292) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 119309428007049) (lf 16107724912) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441222253865320480) (lf 138553095848026) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1099008067021611204) (lf 945830694041714696) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178761) (lf 7969759143044550311974) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3293515) (lf 7969939296925250109496) (lf 1597587)) (node (lf 6510092321) (lf 102264782405656) (lf 6510092321) (lf 6510092321)) (node (lf 7718232147) (lf 860280997248581652) (lf 7718232147) (lf 7718232147)) (node (lf 1657386792662171752) (lf 972854491231846412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740957921293) (lf 3506559) (lf 8560280160873489334360) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 12214255660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159866687640) (lf 891817740988891178) (lf 123159866687640) (lf 123159866687640)) (node (lf 113643749955258445145505848) (lf 990873288056274964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312403) (lf 119859854393388) (lf 10537312403) (lf 10537312403)) (node (lf 12416639129) (lf 105565599039546) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695256) (lf 990910678095855704) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056879) (lf 828755793682972708) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 5167947781) (lf 1135030259721961548) (lf 5167947781) (lf 5167947781)) (node (lf 9076870068535266164902) (lf 7969759126551875895304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 9002893904764476096550) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 7969903274725300846660) (lf 13221601413)) (node (lf 1400995) (lf 8043744270026546003992) (lf 1400995) (lf 1400995)) (node (lf 6241804309) (lf 1099000914557960212) (lf 6241804309) (lf 6241804309)) (node (lf 7852679251) (lf 9002776796880513089548) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 1008913528579162128) (lf 3154255887) (lf 3154255887)) (node (lf 16107700368) (lf 622636) (lf 16107700368) (lf 16107700368)) (node (lf 120410684874907) (lf 1099000916571226162) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 7231925398996240449556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 12550824091) (lf 123158187999296) (lf 12550824091) (lf 12550824091)) (node (lf 1925349) (lf 1099005867393450088) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 972878680487821348) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 7084252365015470014480) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 122604673597448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8707691939896383438856) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 9002812842170206535722) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 9003002007648207601732) (lf 11208417415)) (node (lf 2617548809) (lf 1080949679992438812) (lf 2617548809) (lf 2617548809)) (node (lf 47834326425623) (lf 122610042732580) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681444) (lf 9002893890470824935436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784712) (lf 89620667007004) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443138197) (lf 1117010363385823276) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605901) (lf 1004418178778546244) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315707) (lf 9002893894868871446548) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 927848738104918074) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980123805) (lf 16107044940) (lf 16980123805) (lf 16980123805)) (node (lf 7315726437) (lf 6124985639985762959368) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 972892974139195428) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 123154966773776) (lf 270363) (lf 270363)) (node (lf 59928551710789) (lf 972882532000006152) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 7969939270536971042824) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522863) (lf 9003056036550084984874) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7453367412465659838520) (lf 1106053)) (node (lf 1564815) (lf 927825091356885016) (lf 1564815) (lf 1564815)) (node (lf 16175079631) (lf 882810539720867852) (lf 16175079631) (lf 16175079631)) (node (lf 16175194287) (lf 7748299120674179547148) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3539321) (lf 9003056054142271029322) (lf 5033517067)) (node (lf 1053944578863022218) (lf 8265105201110486532124) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526963769431) (lf 972882534013272102) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 9003001976861882023948) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 360483) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9150449851752004452406) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1044946177043005514) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 9003074038853966594068) (lf 16980599005) (lf 16980599005))) (node (node (lf 7969822186296669536392) (lf 117660831105100) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2105537) (lf 136355548954736) (lf 2105537) (lf 2105537)) (node (lf 7449927719) (lf 1062924286098178056) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 7231925408891845099558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 8560262128882793775160) (lf 1409359877)) (node (lf 10805780625) (lf 9150449835259330035736) (lf 10805780625) (lf 10805780625)) (node (lf 133605361377491) (lf 1004403881905946644) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 1098955282677268492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 80999653353768227677749252) (lf 117660831105059) (lf 9003056061838852423768) (lf 80999653353768227677749252)) (node (lf 11745419407) (lf 864793387331960876) (lf 11745419407) (lf 11745419407)) (node (lf 136354476007576) (lf 1044957720505810986) (lf 136354476007576) (lf 136354476007576)) (node (lf 136905775456473) (lf 6272640663966070390804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312389) (lf 131954482479148) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297241) (lf 117660227125306) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450662432) (lf 1062968272133914712) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 990885382684229668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 1080983770423492698) (lf 14698373275) (lf 14698373275)) (node (lf 125357547602052) (lf 8855446079352376918102) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 7231925392399170682888) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 9002920926362240368678) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 9002920942854914785348) (lf 2617319431)) (node (lf 3691372583) (lf 9150566928849641881624) (lf 3691372583) (lf 3691372583)) (node (lf 6241853509) (lf 122606955348004) (lf 6241853509) (lf 6241853509)) (node (lf 7718199347) (lf 7748461250260765179916) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 107212584615960) (lf 13892722831) (lf 13892722831)) (node (lf 63225878437907) (lf 15033172012) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9187586568371679461560) (lf 7748461254658811691028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7896026202252887867526) (lf 13087719478) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856923) (lf 963875879145537600) (lf 16845856923) (lf 16845856923)) (node (lf 1925351) (lf 6124949611188743929864) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1098979471933243428) (lf 2105473) (lf 2105473))) (node (node (lf 14832345243) (lf 864770297587662864) (lf 14832345243) (lf 14832345243)) (node (lf 43435877294091) (lf 1004396184519131144) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040943819) (lf 7969876220142187741192) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 8560118005998136262698) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677795335) (lf 3309933) (lf 8560199086184591867974) (lf 1677795335)) (node (lf 7046750217) (lf 100066027552796) (lf 7046750217) (lf 7046750217)) (node (lf 119311441748119) (lf 129755190755364) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028069) (lf 7969903243938975268876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 837759151358033948) (lf 1187983) (lf 1187983)) (node (lf 2007189) (lf 1117015860944044076) (lf 2007189) (lf 2007189)) (node (lf 8389402717) (lf 1004423676336767044) (lf 8389402717) (lf 8389402717)) (node (lf 9298289549712696230074) (lf 8707773011286746021908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119307280507029) (lf 1080971125435793466) (lf 119307280507029) (lf 119307280507029)) (node (lf 532543) (lf 123159127523406) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 7453151213295266594824) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 1098993765584617508) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 1008885487811264528) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 1044940126038065160) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 8117540244724680163336) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 7305793456577180106802) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8560172056890246201400) (lf 1597573)) (node (lf 2214830097) (lf 1116976278525018136) (lf 2214830097) (lf 2214830097)) (node (lf 16107962574) (lf 972882532268441612) (lf 16107962574) (lf 16107962574)) (node (lf 16040911023) (lf 8707529812508821061644) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3391869) (lf 8707836095766389784658) (lf 13624254603)) (node (lf 59926403964941) (lf 819750793317302316) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510288921) (lf 1044940128051331110) (lf 6510288921) (lf 6510288921)) (node (lf 16577650871) (lf 747678904554389524) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 5100634147) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 131953610063926) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 972892981051457618) (lf 778331) (lf 778331)) (node (lf 17249050861) (lf 891803990382395428) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959660571) (lf 138551552344140) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 981902372551442508) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 7231871349203642138632) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 8117396146029278461990) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 8707854095871248138296) (lf 2483134469)) (node (lf 15100813457) (lf 123155503644696) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970752647314) (lf 1004418175557320724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175177961) (lf 7969741114352389636108) (lf 16175177961) (lf 16175177961))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 9003074078436385194076) (lf 86321394720901)) (node (lf 12953444497) (lf 1080966172666970156) (lf 12953444497) (lf 12953444497)) (node (lf 104576584825608357357961242) (lf 882810542271004722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283609) (lf 7748380189865518874644) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691192343) (lf 878304193596047406) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 136351925076026) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304993) (lf 1044957723861254236) (lf 15101304993) (lf 15101304993)) (node (lf 2105567) (lf 882803388063301668) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 1117015865977405536) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 9298240000213807661152) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957033582820) (lf 9002812823478508863496) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490077) (lf 8707836071577133973542) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 8707809066472044118084) (lf 4764917767)) (node (lf 100617059360903) (lf 9150666008041444212760) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973254165) (lf 107764957872164) (lf 5973254165) (lf 5973254165)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 13087473688) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 117653516156972) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 1004423675531460664) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 8707691946493453205524) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 963877534855512118) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581243) (lf 1135012667535753280) (lf 1581243) (lf 1581243)) (node (lf 1990891) (lf 7453115184498247565320) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 990899676335603748) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813389) (lf 1116971880478507024) (lf 10805813389) (lf 10805813389)) (node (lf 129207314800843) (lf 882810539452432392) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 9002893888271801679880) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 8560235099588448108586) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 8117513259410799607882) (lf 84122371432583)) (node (lf 7046897673) (lf 9298023790048298139676) (lf 7046897673) (lf 7046897673)) (node (lf 118211661586583) (lf 860280998456541222) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 9002920912068589207564) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805715085) (lf 927848736091652124) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 11677564974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1062972120760156228) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 8560235087493820203028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88520954912905) (lf 622627) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581247) (lf 119861129461846) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517)) (node (lf 9482761497348356702400) (lf 1098997064119549988) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319067) (lf 9150593946049359642640) (lf 1319067) (lf 1319067)) (node (lf 59929625468941) (lf 1098953083654234120) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 8560280116893024223240) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391803) (lf 8117450195821876772914) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 7969903268128231079992) (lf 1597575)) (node (lf 4362346521) (lf 100065759117336) (lf 4362346521) (lf 4362346521)) (node (lf 131956429406352) (lf 1062972117002059788) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 828739301008506892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3539325) (lf 9003002015344788996178) (lf 13624369291)) (node (lf 1433647) (lf 1008901980485435436) (lf 1433647) (lf 1433647)) (node (lf 123709622509721) (lf 1099000915765919782) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528305946681) (lf 891794094777729044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1946361877) (lf 113260637044780) (lf 1946361877) (lf 1946361877)) (node (lf 8120705081) (lf 1008906378532192310) (lf 8120705081) (lf 8120705081)) (node (lf 1827035) (lf 1044950575089516626) (lf 1827035) (lf 1827035)) (node (lf 16980549853) (lf 990883183660941348) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361555) (lf 1080977173353726030) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 1080983764853276748) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8707610875103090622472) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 7453367402570055188518) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9003074058645175894072) (lf 9463472261)) (node (lf 319523) (lf 963853888912982040) (lf 319523) (lf 319523)) (node (lf 7852466259) (lf 1044940126843371540) (lf 7852466259) (lf 7852466259)) (node (lf 17248952553) (lf 7231889365801174908940) (lf 17248952553) (lf 17248952553))) (node (node (lf 85771571798154) (lf 13087408144) (lf 85771571798154) (lf 85771571798154)) (node (lf 12886327440) (lf 1008911876090232876) (lf 12886327440) (lf 12886327440)) (node (lf 121510733439131) (lf 1004423675128807474) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641107641) (lf 6789167512429386874900) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10268893319) (lf 927848737299611694) (lf 10268893319) (lf 10268893319)) (node (lf 67623924949035) (lf 12885524544) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1099000919389798492) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 1098976173398310948) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875818004) (lf 83572547584016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575865442498) (lf 1004379691844468744) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 7748461248061741924360) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 8707908129171172032550) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 8707836088069808390212) (lf 11208302727)) (node (lf 1035923583015338118) (lf 10469343260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852498965) (lf 111063492804644) (lf 7852498965) (lf 7852498965)) (node (lf 16309182643) (lf 7969876222341210996748) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 963877532842246168) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416606357) (lf 138546787221548) (lf 12416606357) (lf 12416606357)) (node (lf 53332555816989) (lf 1004411581708681284) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 7969876226739257507860) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 1080963977066709046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 2072763) (lf 13825065036) (lf 2072763) (lf 2072763)) (node (lf 1990819) (lf 8559919828922833928200) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 972888576092618788) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 8265006115321614434320) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053955576127045770) (lf 909832137216704520) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 7969903241739952013320) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408175) (lf 8560280135584721895466) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 8117540281008563880010) (lf 79174032212100)) (node (lf 58827831894059) (lf 119857237147676) (lf 58827831894059) (lf 58827831894059)) (node (lf 8191327264458147414166) (lf 1004403883113906214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 8707809035685718540300) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 1080971123422527516) (lf 1319057) (lf 1319057)) (node (lf 100617327796375) (lf 136351119769646) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 1004421477447696454) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025499227553884) (lf 8560262109091584475156) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 119309428007061) (lf 14631329882) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 138552827412566) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 765686706262540296) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 1062977062656868388) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 8043483061248158040088) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 860268902083624972) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 9002920932959310135346) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3506497) (lf 9003056040948131495986) (lf 155659)) (node (lf 1237135) (lf 864774695634173976) (lf 1237135) (lf 1237135)) (node (lf 13893165199) (lf 1004393985764278284) (lf 13893165199) (lf 13893165199)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3408249) (lf 8707854105766852788298) (lf 2885787659)) (node (lf 837765199679471754) (lf 981870486714155036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510288983) (lf 909832139229970470) (lf 6510288983) (lf 6510288983)) (node (lf 16712130791) (lf 9002983962463372509196) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 102265520603180) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 1099000917913403462) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599029) (lf 9003001981259928535060) (lf 16980599029) (lf 16980599029))) (node (node (lf 6789122479188201341064) (lf 16644595832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581241) (lf 131956428636256) (lf 1581241) (lf 1581241)) (node (lf 1892455) (lf 972852292208590856) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8560054953404329705510) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 8117513249515194957880) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 105563317338136) (lf 10805813401) (lf 10805813401)) (node (lf 6107586579) (lf 1004396185324437524) (lf 6107586579) (lf 6107586579)) (node (lf 1657395039200723052) (lf 990868890009763852) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143965709) (lf 3539327) (lf 8707854113463434182744) (lf 42333143965709)) (node (lf 11745452199) (lf 963870381587218476) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454570648) (lf 972882534281707562) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775554793) (lf 1044916484390027284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657349) (lf 123156241842220) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622839) (lf 864793388137316410) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 1004423677678944344) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007735) (lf 882798990016725028) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 1117010366271782998) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 1135039055815114828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 8560054936911655288840) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 8560181054193896308774) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 8117477227315245695044) (lf 13221666949)) (node (lf 1466531) (lf 8855401009271242670104) (lf 1466531) (lf 1466531)) (node (lf 7852417093) (lf 105014500835364) (lf 7852417093) (lf 7852417093)) (node (lf 7852679219) (lf 9002812825677532119052) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1080971122617221136) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 13825065004) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 882810542673657912) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 9002812830075578630164) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159239) (lf 878304194132918326) (lf 12282159239) (lf 12282159239)) (node (lf 16845856947) (lf 131954281152576) (lf 16845856947) (lf 16845856947)) (node (lf 1990885) (lf 1099008066416705644) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 990893079265738788) (lf 1958111) (lf 1958111))) (node (node (lf 10537361557) (lf 85771570872336) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 860278797419986952) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 9002839845076273135624) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 7231952432688632627242) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 8707908145663846449220) (lf 13355901063)) (node (lf 7046750245) (lf 1116978477548273692) (lf 7046750245) (lf 7046750245)) (node (lf 103367511432038939215151126) (lf 120959097602084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028083) (lf 7453376395475658784780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971768328) (lf 107212853051420) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515669) (lf 1008926169741606956) (lf 1515669) (lf 1515669)) (node (lf 51133398229021) (lf 972885284470063172) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250203) (lf 7748542319452104507412) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107194376) (lf 963877535123947578) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2072733) (lf 16643981388) (lf 2072733) (lf 2072733)) (node (lf 7852597349) (lf 6272559592575707807752) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 990907372917112868) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 131951059927056) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 1004421473286946824) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 8117513223126915891208) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162419) (lf 9003074050948594499626) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7748515317645549535288) (lf 1138821)) (node (lf 1826959) (lf 963853888912719896) (lf 1826959) (lf 1826959)) (node (lf 15101190289) (lf 1004410478438940684) (lf 15101190289) (lf 15101190289)) (node (lf 16040943823) (lf 7969660049559096819724) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3187075) (lf 9003074068540780544074) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 8265123215508996046876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348761) (lf 1004421475300212774) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 1335340) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 12214435894) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944732) (lf 1044957722653294666) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719085) (lf 765703198936973348) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7969822190145161576584) (lf 119859854393420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 138554572243056) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 1098953083654012936) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 9002812839971183280166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 8707836081472738623544) (lf 2483101701)) (node (lf 12953329817) (lf 10201169944) (lf 12953329817) (lf 12953329817)) (node (lf 1089990970954113218) (lf 882810540257738772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 6272640659568023879692) (lf 16175194345) (lf 16175194345))) (node (node (lf 81000834017446539126980612) (lf 878287698908119056) (lf 9003074076237361938520) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 12482723884) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 1062972119015325738) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 6789149498030877360148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 702645114753925252) (lf 136350381572140) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953526425) (lf 119859250413626) (lf 12953526425) (lf 12953526425)) (node (lf 15101305049) (lf 1098997069152944216) (lf 15101305049) (lf 15101305049)) (node (lf 2105595) (lf 1044928579017981988) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 1135026965952036954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 9298167937122211463254) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 7453286321284087955464) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 8560235097389424853030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 7969939303522319876164) (lf 4764803079)) (node (lf 3154436103) (lf 9298140881439586730008) (lf 3154436103) (lf 3154436103)) (node (lf 7852499033) (lf 105015306240036) (lf 7852499033) (lf 7852499033)) (node (lf 16577896691) (lf 7969822179145682452492) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 16107044908) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675162) (lf 972882535221231672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302006923448) (lf 7969822183543728963604) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1253401) (lf 107214598144054) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 1008911876090331200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 6272523563778688778248) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 909834881834975268) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 9664036880) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 860285394489851912) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943787) (lf 8117450172732132589576) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 8707691958588081111082) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677795333) (lf 3342701) (lf 8707773038774536716358) (lf 1677795333)) (node (lf 3825508361) (lf 102265050841116) (lf 3825508361) (lf 3825508361)) (node (lf 135804250415303) (lf 129757338239012) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 8117477196528920117260) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520417976457) (lf 878304192388087836) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768077972) (lf 1135030259721961516) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510321693) (lf 1044942878508122180) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 9002920916466635718676) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 1135014320964337722) (lf 101715094462601) (lf 101715094462601)) (node (lf 516155) (lf 131955220676686) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 7748299118475156291592) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 990910671452045348) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 1134986279256686608) (lf 188431) (lf 188431)) (node (lf 59929625468997) (lf 1044957718224109576) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 8560262102494514708488) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 7453367409167124955186) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8707746009480191049784) (lf 1138823)) (node (lf 4362346525) (lf 1134990677302935576) (lf 4362346525) (lf 4362346525)) (node (lf 15034073232) (lf 1004423672578670604) (lf 15034073232) (lf 15034073232)) (node (lf 16040714415) (lf 9002677717688710758412) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3416479) (lf 9002984000946279481426) (lf 11476787339)) (node (lf 59926403915789) (lf 837765192095219756) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901657) (lf 1062954526560845862) (lf 8120901657) (lf 8120901657)) (node (lf 9150697582724241866934) (lf 765693303332306964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 10939367468) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 136351656640566) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 1004421478253002834) (lf 778327) (lf 778327)) (node (lf 17249050845) (lf 909818389160312868) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107144219) (lf 963883583041880142) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1008923970718318668) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 7969741112153366380552) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 8560118003799113007142) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 9003002001051137835064) (lf 4630618117)) (node (lf 15101075617) (lf 131951596797976) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056095482002) (lf 972882532805312532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177961) (lf 8560036924712169029644) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 819744752043212816) (lf 9003074085033454960744) (lf 702640716170477700)) (node (lf 16174817455) (lf 12885426220) (lf 16174817455) (lf 16174817455)) (node (lf 104576584825608357357895706) (lf 1004410480989077554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 7969741118750436147220) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 11678277678) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780440) (lf 138550948364346) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17248821465) (lf 1062970471157170268) (lf 17248821465) (lf 17248821465)) (node (lf 2105535) (lf 909824986230177828) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 9298276029010826690656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080093924) (lf 7231952413996934955016) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522845) (lf 9002983976757023670310) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 9002956971651933814852) (lf 4765048839)) (node (lf 127005875364007) (lf 9298275989428408090648) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852466197) (lf 122608700391460) (lf 7852466197) (lf 7852466197)) (node (lf 16577880243) (lf 9002839847275296391180) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 89620398833688) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 119852807847980) (lf 16308953267) (lf 16308953267)) (node (lf 6510321755) (lf 1044940129259290680) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 9002839851673342902292) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 981884785264377910) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953542813) (lf 8855446067257749012544) (lf 12953542813) (lf 12953542813)) (node (lf 1925315) (lf 7748263089678137262088) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 1044942872669356068) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 819734302119346192) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410416439435) (lf 1004410478170505224) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 7969885227341442498568) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 8707809052178392956970) (lf 3391789) (lf 3391789)))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 8560235117180634153034) (lf 84122371432581)) (node (lf 1333096278577676296) (lf 10469605404) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 135804116164759) (lf 1004396186532397094) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 7969939272735994298380) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 963877533110681628) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 113261375242286) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1098986074036666436) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 8707809040083765051412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119307817394325) (lf 1597516) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 123159664394326) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 1044956066809085988) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 7084252369413516525592) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601153036) (lf 1098983321566609416) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554573168874) (lf 8707854069482969071624) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473723) (lf 8560172053591711318066) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 8117477220718175928376) (lf 1204363)) (node (lf 6509830169) (lf 7896026202248525037592) (lf 6509830169) (lf 6509830169)) (node (lf 16107962512) (lf 105013292859412) (lf 16107962512) (lf 16107962512)) (node (lf 70926084186217) (lf 882782497342259212) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 3359103) (lf 8707908153360427843666) (lf 13624500363)) (node (lf 25841409253391) (lf 1135002771930857516) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903762043033) (lf 1004403883382341674) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643749955258445950943320) (lf 909808493555646484) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182728842672787832836) (lf 113262784528428) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 1116992771199696950) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1044957723190165586) (lf 1827031) (lf 1827031)) (node (lf 16980484317) (lf 1044926379994693668) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361547) (lf 1135020368882270286) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 1135026961187029068) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 7748515307749944885286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7453376426261984362564) (lf 10000343173)) (node (lf 352291) (lf 1008889885857775640) (lf 352291) (lf 352291)) (node (lf 5973368853) (lf 1044957719029415956) (lf 5973368853) (lf 5973368853)) (node (lf 1974505) (lf 7969759128750899150860) (lf 1974505) (lf 1974505))) (node (node (lf 85771370446980) (lf 107212048007184) (lf 85771370446980) (lf 85771370446980)) (node (lf 16107700398) (lf 1080969471201902636) (lf 16107700398) (lf 16107700398)) (node (lf 138003542139083) (lf 1044940128856637490) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185305) (lf 8560054943508725055508) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282175639) (lf 981891932828155950) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 113262583201856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 1062977068226936936) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 882806686598234148) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875817996) (lf 684626313297985552) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583311200390) (lf 860268901815189512) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 7969822176946659196936) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 9003056034351061729318) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 9002983993249698086980) (lf 13355786375)) (node (lf 1035927981061849222) (lf 85767007600668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852302357) (lf 115461539381284) (lf 7852302357) (lf 7852302357)) (node (lf 9224480056519836713138) (lf 8117450174931155845132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 1008895936929988632) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187379) (lf 1008919572671741996) (lf 16443187379) (lf 16443187379)) (node (lf 6241869901) (lf 909834889686761540) (lf 6241869901) (lf 6241869901)) (node (lf 16980599003) (lf 8117450179329202356244) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054144109948558278664) (lf 1116992774085738550) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980074653) (lf 14362001484) (lf 16980074653) (lf 16980074653)) (node (lf 1597603) (lf 8707493781512778776584) (lf 1597603) (lf 1597603)) (node (lf 8657969217) (lf 1044946171204288548) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832345237) (lf 9664299024) (lf 14832345237) (lf 14832345237)) (node (lf 1053962173196812426) (lf 1004413776705437704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 8560199052099731406856) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440943) (lf 8707854088174666743850) (lf 3440943) (lf 3440943)))) (node (node (node (lf 83572078723204) (lf 3539313) (lf 8560262138778398425162) (lf 83572078723204)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571222) (lf 882810541465698342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 9002956940865608237068) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 138550143057966) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 1004423676470984774) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675347548) (lf 8707836061681529323540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715631349897) (lf 15033983072) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047669792) (lf 123159932829786) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443613413) (lf 828737101985251336) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 1099005860212703268) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 8264843990133075312664) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 1004384090159480844) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 9003074032256896827400) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 8560235103986494619698) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286739) (lf 3522881) (lf 9003074055346641010738) (lf 286739)) (node (lf 1564823) (lf 10200907800) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 860288693293219852) (lf 16040714383) (lf 16040714383)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3424633) (lf 9003002010946742485066) (lf 5033271307)) (node (lf 1053944579064422562) (lf 1008892084881031196) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120901719) (lf 945860936248999974) (lf 8120901719) (lf 8120901719)) (node (lf 16712130775) (lf 8560280119092047478796) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 107214866432044) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 864791189114060854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135155868) (lf 972888583004946506) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067180253) (lf 8707908119275567382548) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248559289) (lf 136354475212896) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 990866690986508296) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 8707628905994274553894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3457357) (lf 9002956965054864048184) (lf 1089541)) (node (lf 10805813393) (lf 864774696439644184) (lf 10805813393) (lf 10805813393)) (node (lf 63227757748243) (lf 860285395295158292) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657395039200723048) (lf 1044912086343516172) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42334217707533) (lf 107214597963811) (lf 9003002018643323879512) (lf 42334217707533)) (node (lf 11745452175) (lf 1008906378532012076) (lf 11745452175) (lf 11745452175)) (node (lf 136354006220952) (lf 990896932791222314) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905775554777) (lf 1062930883167944724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537345173) (lf 123158389325868) (lf 10537345173) (lf 10537345173)) (node (lf 106115288719513) (lf 12482871354) (lf 106115288719513) (lf 106115288719513)) (node (lf 106390194929471084095537184) (lf 1044953873624399960) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007727) (lf 945849385739436068) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 12550627467) (lf 12550627467)) (node (lf 15302435010) (lf 1135043453861691468) (lf 15302435010) (lf 15302435010)) (node (lf 8121098345) (lf 8707628889501600137224) (lf 8121098345) (lf 8121098345)) (node (lf 3473689) (lf 7748542329347709157414) (lf 3473689) (lf 3473689)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 8560199085085080240196) (lf 882786900221427845)) (node (lf 10773348923200854310916) (lf 9298122867041077215256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570600981) (lf 122606686879780) (lf 5570600981) (lf 5570600981)) (node (lf 7986896979) (lf 7231952416195958210572) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 1135014318145765392) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 14362001452) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407790235) (lf 1004410481391730744) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 7231952420594004721684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 14429642887) (lf 14429642887)) (node (lf 12550758555) (lf 136352327729216) (lf 12550758555) (lf 12550758555)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 1044936275599491108) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 9150287701274697891856) (lf 121506572230805) (lf 121506572230805)) (node (lf 50033081294923) (lf 1004393985495842824) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 7453367386077380771848) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 7969822195638356869162) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 9003056050843736145988) (lf 13356032135)) (node (lf 3825524745) (lf 1134992876326191132) (lf 3825524745) (lf 3825524745)) (node (lf 119311441748167) (lf 122610311200804) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114419) (lf 8560181039900245147660) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956877) (lf 878297595318222876) (lf 9731956877) (lf 9731956877)) (node (lf 2007225) (lf 1135026961187029036) (lf 2007225) (lf 2007225)) (node (lf 68725718605853) (lf 1004421477313478724) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 8117477200926966628372) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 981891933633462330) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551351525532) (lf 16912449612) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 1044950569250865188) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 136349106503696) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 990896930509520904) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 8707809033486695284744) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277107) (lf 7231952437086679138354) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7969876246530466807864) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1008889885857513496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174932113) (lf 1004411577950584844) (lf 16174932113) (lf 16174932113)) (node (lf 16040943791) (lf 8117234002149041668108) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3219847) (lf 8117540285406610391122) (lf 10403029131)) (node (lf 24741897609229) (lf 9298140883638609985564) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 990896932522786854) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 9003056020057410568204) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 548908) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295900) (lf 1062972121162809418) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719069) (lf 828753594659684388) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7969822190145161560200) (lf 123158389325900) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 6272640657369000624136) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 7231952430489609371686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 9002983986652628320312) (lf 4630585349)) (node (lf 15100813465) (lf 113259898847256) (lf 15100813465) (lf 15100813465)) (node (lf 981902380672499858) (lf 1004410478975811604) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194345) (lf 6789149493632830849036) (lf 16175194345) (lf 16175194345))) (node (node (lf 81000834017453136196747268) (lf 89619861700624) (lf 8707908158857985982556) (lf 81000834017453136196747268)) (node (lf 96218744414351) (lf 102259682132012) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 1098983323848310826) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775325369) (lf 7231871355800711905300) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 138549404860460) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474265) (lf 1099000919121363032) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 1098971775351734308) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1080987068958376032) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 9298167939321234718810) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 7748434226463977652232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 9002956955159259398182) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 8117513256112264724548) (lf 2617368583)) (node (lf 6912598055) (lf 8855446045267516456984) (lf 6912598055) (lf 6912598055)) (node (lf 6241853461) (lf 105015708942372) (lf 6241853461) (lf 6241853461)) (node (lf 16846332147) (lf 8117396131735627300876) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 837759151089598488) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 16643981356) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029609626) (lf 1004421476508172344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854496202495295672) (lf 8117396136133673811988) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 48929945346069) (lf 927841589735833654) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001260044443) (lf 1080969471202000960) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 945863679390810148) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813397) (lf 79169937834000) (lf 10805813397) (lf 10805813397)) (node (lf 99740291179273090748661770) (lf 860288693024784392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 8560172030501967134728) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 9002839863767970807850) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 9003002008747719229510) (lf 1677860873)) (node (lf 7046897701) (lf 105563585773596) (lf 7046897701) (lf 7046897701)) (node (lf 119311441649815) (lf 134153237332004) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 8560199054298754662412) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 13087506460) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1117024657037197356) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 1044957722250641476) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084845) (lf 7969939277134040809492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307280507017) (lf 13087801408) (lf 119307280507017) (lf 119307280507017)) (node (lf 516151) (lf 136353267253326) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 7969660047360073564168) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 1044953867785797668) (lf 17248952513) (lf 17248952513))) (node (node (lf 516119) (lf 8265105194513416765456) (lf 516119) (lf 516119)) (node (lf 51132458639373) (lf 1062954524547579912) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 8707836055084459556872) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 7748515314347014651954) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 9002893914660080746552) (lf 1204359)) (node (lf 6509830173) (lf 95667712540696) (lf 6509830173) (lf 6509830173)) (node (lf 16107815056) (lf 1044940126306500620) (lf 16107815056) (lf 16107815056)) (node (lf 8855513644349823500462) (lf 747674506507878412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3441021) (lf 8560280157574954451026) (lf 13624270987)) (node (lf 1351139264859291660) (lf 864786790262095916) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 66526963769369) (lf 1062972118746890278) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 828743699055018004) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 5100822572) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 990907379560972370) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 945847186716147748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959644179) (lf 981897981551394894) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 1117010363385823308) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8117315064743311228936) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 8707691956389057855526) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8707908139066776682552) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 136349643374616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6241853523) (lf 1004421474092253204) (lf 6241853523) (lf 6241853523)) (node (lf 1974509) (lf 8707610877302113878028) (lf 1974509) (lf 1974509))) (node (node (lf 702640716170477700) (lf 837759150552727568) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174669969) (lf 105558217064492) (lf 16174669969) (lf 16174669969)) (node (lf 121510733439179) (lf 972882534818578482) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 8560036929110215540756) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838921751) (lf 13087653934) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1008908577555447866) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 1062972122370768988) (lf 15101272225) (lf 15101272225)) (node (lf 2056439) (lf 945853783786012708) (lf 2056439) (lf 2056439))) (node (node (lf 10477894764999764770828) (lf 5756068777307456864272) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736550504384708614) (lf 118760074371160) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355549880550) (lf 7305739390291907379208) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359007) (lf 8560280133385698639910) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 8117540277710028996676) (lf 9597689991)) (node (lf 819750800901554310) (lf 819740897712635932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852499013) (lf 108864469516324) (lf 7852499013) (lf 7852499013)) (node (lf 16846315731) (lf 7453367388276404027404) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 107212584878104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 123151745384492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 1044957721445335096) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255135803) (lf 7453367392674450538516) (lf 8255135803) (lf 8255135803))) (node (node (lf 48930482233353) (lf 981891933365026870) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980123835) (lf 9298167925027583557696) (lf 16980123835) (lf 16980123835)) (node (lf 1925283) (lf 7969624018563054534664) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1062957271447273508) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832378013) (lf 102264245534736) (lf 14832378013) (lf 14832378013)) (node (lf 1053962173398212802) (lf 891817738707189768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 9002902895471056437256) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 8560262121186212380714) (lf 3457325) (lf 3457325)))) (node (node (node (lf 684626317392527492) (lf 3457393) (lf 8707809069770579001418) (lf 684626317392527492)) (node (lf 1400875) (lf 113260167282716) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 860285396503117862) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147507) (lf 8117513225325939146764) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187981) (lf 981891931620196380) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1099000917779185732) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025499227619436) (lf 9002956945263654748180) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 101715094446217) (lf 13826023502) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564855) (lf 131955757547606) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 9002677715489687502856) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 1062970465587003428) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 85772107743256) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 1098953083654496264) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 9003001974662858768392) (lf 138554371817700) (lf 138554371817700)) (node (lf 3506491) (lf 9002893911361545863218) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 8560199078488010473528) (lf 1335435)) (node (lf 4362346513) (lf 8264961083723387158552) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 122605478903828) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 909804095509135372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9003056058540317540434) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 837769590141796396) (lf 61026049810471) (lf 61026049810471)) (node (lf 136904298930329) (lf 882810541734133802) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445950943288) (lf 945837291111481364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657363) (lf 117658683621420) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639513) (lf 8265105215404137693238) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 1062972121699680338) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 1062940778772611108) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 1080987063388209228) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 6789167505832317108232) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 7969876236634862157862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 417827) (lf 1116976278525280280) (lf 417827) (lf 417827)) (node (lf 6241804357) (lf 1062972117538930708) (lf 6241804357) (lf 6241804357)) (node (lf 2105585) (lf 8117333081340843999244) (lf 2105585) (lf 2105585))) (node (node (lf 85771571798148) (lf 927848735286345744) (lf 85771571798148) (lf 85771571798148)) (node (lf 16107552912) (lf 1116998268757737516) (lf 16107552912) (lf 16107552912)) (node (lf 121510733373595) (lf 1062972119552196658) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 8707628896098669903892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 117660629778496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 1062977070374420584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 909828284765110308) (lf 2023663) (lf 2023663))) (node (node (lf 10478164980977407000588) (lf 7895891089861657165840) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177349128326) (lf 1004384089891045384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 8117396129536604045320) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 9003074048749571244070) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 8560280149878373056580) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 981870486713892892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 122609640030244) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 1008913529116033048) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466517) (lf 1135020364117164076) (lf 1466517) (lf 1466517)) (node (lf 8389369947) (lf 1004413780731969604) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 8560172037099036901396) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 1135007172595253302) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581213) (lf 14630469708) (lf 1581213) (lf 1581213)) (node (lf 8929278100447367282850) (lf 9002641686692668473352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 1062960569982205988) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345229) (lf 117657408552976) (lf 14832345229) (lf 14832345229)) (node (lf 8634058124478159274122) (lf 945860934235734024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 8707773004689676255240) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457327) (lf 9003001993354556440618) (lf 3457327) (lf 3457327)))) (node (node (node (lf 83572548509830) (lf 3277173) (lf 8707836091368343273546) (lf 83572548509830)) (node (lf 90068884532266470469812234) (lf 131951865233436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798002144061472918) (lf 1004410480183771174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8117540246923703418892) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 95662008287276) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 963865983540887598) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 1044957722384859206) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900700) (lf 9002983966861419020308) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 119307817394313) (lf 16107044899) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441222253865320504) (lf 131956025983066) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906676933) (lf 882780298319003656) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 1099008059235991588) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 105012755988492) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 666609713080860684) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 9002983983354093436978) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7305793459875714990136) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 83567984345112) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 1004403881369075724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3449251) (lf 8707908148962381332554) (lf 2885902347)) (node (lf 1053937981793255562) (lf 1134992876326453276) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5973401625) (lf 1004418176765280294) (lf 5973401625) (lf 5973401625)) (node (lf 16712130743) (lf 8707854071681992327180) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 105564055535660) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 1004423676739420234) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599021) (lf 9003056024455457079316) (lf 16980599021) (lf 16980599021))) (node (node (lf 7969822190145161576596) (lf 113262784528460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581217) (lf 138553498501216) (lf 1581217) (lf 1581217)) (node (lf 7047274535) (lf 1044909887320260616) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 9002776811174164250662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3359055) (lf 8117540271112959230008) (lf 872488965)) (node (lf 15100813469) (lf 8265006119719660945432) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222074355730) (lf 860288693830090772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200706664) (lf 1062926485121433612) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42334217805837) (lf 1597475) (lf 8707908156658962727000) (lf 42334217805837)) (node (lf 16040452267) (lf 1116992771199516716) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570648) (lf 1004423674591936554) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775554745) (lf 1098959680723779604) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268876933) (lf 131952334995500) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 113262180548666) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 1044957723592818776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 972870983906312228) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 13222035588) (lf 8265123247394833252438) (lf 13222035588) (lf 13222035588)) (node (lf 13282196226605860044900) (lf 6789203534629336137736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490073) (lf 8560199068592405823526) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8707773037675025088580) (lf 1105927)) (node (lf 1368103) (lf 8265123213309972791320) (lf 1368103) (lf 1368103)) (node (lf 7852417045) (lf 105014769303588) (lf 7852417045) (lf 7852417045)) (node (lf 8255332435) (lf 7453313345080875483148) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 89620398571544) (lf 11745239183) (lf 11745239183)) (node (lf 63225610002451) (lf 14630469676) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956933029675210) (lf 1004411580903374904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812229816) (lf 7453313349478921994260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905047) (lf 878307492667850806) (lf 14429905047) (lf 14429905047)) (node (lf 16845856939) (lf 138551351017536) (lf 16845856939) (lf 16845856939)) (node (lf 1876131) (lf 630578717038575624) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 1062950674377408548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361549) (lf 819734300642869264) (lf 10537361549) (lf 10537361549)) (node (lf 58829174317131) (lf 860280996443275272) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726059) (lf 7748515291257270468616) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 8117396148228301717546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3244397) (lf 9003074065242245660740) (lf 1122313)) (node (lf 7046897703) (lf 95667980976156) (lf 7046897703) (lf 7046897703)) (node (lf 135804250415315) (lf 127556167467044) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549875) (lf 7748542315054057996300) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956873) (lf 819744752848519196) (lf 9731956873) (lf 9731956873)) (node (lf 16443187349) (lf 1080987063388209196) (lf 16443187349) (lf 16443187349)) (node (lf 6510321741) (lf 990899682979577924) (lf 6510321741) (lf 6510321741)) (node (lf 16846119099) (lf 8560199058696801173524) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462613) (lf 1008913531397734458) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 117661569302606) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 7231790284410349322248) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 1062964968028782628) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 138548129792016) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 1004423672310235144) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824868412175078228012) (lf 9002956938666584981512) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3309875) (lf 9002839868166017318962) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8117450199120411656248) (lf 1335429)) (node (lf 2214830105) (lf 1080947480969183256) (lf 2214830105) (lf 2214830105)) (node (lf 16175079569) (lf 1004413776973873164) (lf 16175079569) (lf 16175079569)) (node (lf 16040911055) (lf 8559955859918876213260) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3375485) (lf 8560262143176444936274) (lf 11476770955)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120967257) (lf 1004423674323501094) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 9003074034455920082956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1597484) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 123157516910646) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1099000918181838922) (lf 794719) (lf 794719)) (node (lf 17249050869) (lf 882796790993436708) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269787) (lf 131954482479180) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 963883575726948428) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 6789149491433807593480) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 7969822193439333613606) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 8560280143281303289912) (lf 1409392645)) (node (lf 12953329809) (lf 117657945423896) (lf 12953329809) (lf 12953329809)) (node (lf 1089988771729391762) (lf 1004413777510744084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974511) (lf 7305658327697637818380) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720907) (lf 107212047745040) (lf 9003056064037875679324) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 1008908577555300396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 882803388063408178) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 7453232284685629177876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910035) (lf 138551552344108) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 131953878499386) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 1044956072647655516) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 828760191729549348) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 1117015863829921888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 8117369107938839773192) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473693) (lf 8560262118987189125158) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 8560235113882099269700) (lf 4764852231)) (node (lf 3691307015) (lf 9298167903037351002136) (lf 3691307015) (lf 3691307015)) (node (lf 7852466245) (lf 122607894986788) (lf 7852466245) (lf 7852466245)) (node (lf 16443662547) (lf 8560117989505461846028) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 878307490654584856) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 16912449580) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956382669815962) (lf 990896933730746424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 1116998268757835840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 7231754255613330292744) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 972885277557686308) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1008885487811002384) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233316286277107722) (lf 1004403881100640264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 8707745983091911983112) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 8707746001783609655338) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 7969939306820854759498) (lf 9739988966106397196292)) (node (lf 7046733833) (lf 8265006121918684200988) (lf 7046733833) (lf 7046733833)) (node (lf 135804250415255) (lf 134155384815652) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 8707773006888699510796) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 107212853313564) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 1062957277017636932) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558125) (lf 8117513229723985657876) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 119309428007063) (lf 107215269232704) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 138552290541646) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 8117233999950018412552) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 1062968266563715108) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 9150548910053085855760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 1062972116733624328) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 9002983960264349253640) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 7969876243231931924530) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 7969885253729721565240) (lf 1335431)) (node (lf 2214797329) (lf 7084369463003828371480) (lf 2214797329) (lf 2214797329)) (node (lf 131956429406352) (lf 1044957718492545036) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974385) (lf 765688905285795852) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3506557) (lf 8707854110164899299410) (lf 11476885643)) (node (lf 1351139264859242508) (lf 11677319212) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 136904298930391) (lf 1098983323579875366) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077785) (lf 882786895388770324) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 13086851116) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 963870381587398710) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 1004423677276291154) (lf 1843423) (lf 1843423)) (node (lf 16980549869) (lf 972868784883023908) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107389979) (lf 1008919579315667022) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 1008926169741606988) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 9002839861568947552294) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 9003056044246666379320) (lf 4630814725)) (node (lf 303139) (lf 138548666662936) (lf 303139) (lf 303139)) (node (lf 5973368901) (lf 1004423673115541524) (lf 5973368901) (lf 5973368901)) (node (lf 17248952553) (lf 6789167508031340363788) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174817425) (lf 927847081589604396) (lf 16174817425) (lf 16174817425)) (node (lf 138003542139091) (lf 990896933328093234) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 9002758786880050085908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893331) (lf 107214061273134) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 8265105217603160948794) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 1098999268176199772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 990889780730806308) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 7084234350616960499728) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 860264503768612872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 7453313342881852227592) (lf 136355549880548) (lf 136355549880548)) (node (lf 3408159) (lf 9003001991155533185062) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 8560262135479863541828) (lf 10134560903)) (node (lf 1035927981531652258) (lf 864776894657429532) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241689621) (lf 122608834625572) (lf 6241689621) (lf 6241689621)) (node (lf 16846315699) (lf 7748515293456293724172) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 963859940656201752) (lf 1187857) (lf 1187857)) (node (lf 1515699) (lf 136347495530540) (lf 1515699) (lf 1515699)) (node (lf 68725987057755) (lf 1099000916973879352) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 7748515297854340235284) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846089) (lf 1008913531129298998) (lf 48932092846089) (lf 48932092846089)) (node (lf 1532061) (lf 9298239982621621616704) (lf 1532061) (lf 1532061)) (node (lf 1990851) (lf 8117197971152999383048) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1098986069003108388) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537312397) (lf 105562780467216) (lf 10537312397) (lf 10537312397)) (node (lf 981897982089117834) (lf 1004411577682149384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68726792478765) (lf 7748542312855034740744) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359023) (lf 8707836073776157229098) (lf 3359023) (lf 3359023)))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 9002956974950468698186) (lf 684626317392527492)) (node (lf 32438747504683) (lf 117658213859356) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571270) (lf 860288695038050342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8560235083095773691916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 1008913529384468508) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 131953073193006) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 1004418178912763974) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227619420) (lf 8117540251321749930004) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 119307280490633) (lf 14362894422) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564847) (lf 136353804124246) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 747672307484622856) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 1098999263142838308) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 7895909108658213191704) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 1099000913752653832) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138554573168868) (lf 8707908112678497615880) (lf 138554573168868) (lf 138554573168868)) (node (lf 3522875) (lf 8560199075189475590194) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3260747) (lf 8707773031077955321912) (lf 1597579)) (node (lf 6509830161) (lf 9150404799263056248856) (lf 6509830161) (lf 6509830161)) (node (lf 6107619411) (lf 860278798225293332) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323242088) (lf 945832893064970252) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3408255) (lf 9003074072938827055186) (lf 1155085)) (node (lf 11142328850567594852366) (lf 864791188308672556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354476007638) (lf 1004410480452206634) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950812216) (lf 972858889278357524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876947) (lf 119857706909740) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 9298167919530025418806) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1099000918718709842) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1098969576328445988) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 14698127515) (lf 14698127515)) (node (lf 6778626117) (lf 1117015860944044108) (lf 6778626117) (lf 6778626117)) (node (lf 15503777959) (lf 7231889363602151653384) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 8560172046994641551398) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 7748542345840383574084) (lf 10000375941)) (node (lf 1368227) (lf 7896134288639582126104) (lf 1368227) (lf 1368227)) (node (lf 7852499027) (lf 1098983322371915796) (lf 7852499027) (lf 7852499027)) (node (lf 1990771) (lf 8560054939110678544396) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 981891930814890000) (lf 1171471) (lf 1171471)) (node (lf 131954281660560) (lf 1135012667535654956) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855819) (lf 1098983324385181746) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956054201) (lf 9002776801278559600660) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 119859653066816) (lf 12550824107) (lf 12550824107)) (node (lf 1892581) (lf 1099005865245966440) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 945857082320945188) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875768844) (lf 8264825971336519286800) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035945575395639430) (lf 105012487553032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 8560117987306438590472) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 7231925411090868355114) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 8707854102468317904964) (lf 13355835527)) (node (lf 3825524773) (lf 1008892084880769052) (lf 3825524773) (lf 3825524773)) (node (lf 48934106587207) (lf 118760074313764) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 8707745985290935238668) (lf 8389599349) (lf 8389599349))) (node (node (lf 1224996691971784716) (lf 1116982327987077144) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2007219) (lf 1008923970718318636) (lf 2007219) (lf 2007219)) (node (lf 6241869853) (lf 945863686705791044) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 8707745989688981749780) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2072769) (lf 15033172044) (lf 2072769) (lf 2072769)) (node (lf 1876069) (lf 666607514057605128) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1098989367538040868) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 119856431841296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688581) (lf 1004418174752014344) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792429613) (lf 9002920909869565952008) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506479) (lf 8707908131370195288106) (lf 3506479) (lf 3506479)))) (node (node (node (lf 83572548509828) (lf 3342709) (lf 9002983996548232970314) (lf 83572548509828)) (node (lf 102816082649227) (lf 136349911810076) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 891817740720455718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8560262104693537964044) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 100066497314860) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 9150512897748741242926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 1062958376529264710) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 8560280123490093989908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119309428072601) (lf 16107044931) (lf 119309428072601) (lf 119309428072601)) (node (lf 11806492703664705568800) (lf 136354072559706) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 909801896485879816) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 6789167522324991524902) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 9297861658262689251352) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 122604942032908) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 6124985642184786214924) (lf 7449927727) (lf 7449927727)) (node (lf 3440961) (lf 8560280139982768406578) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p33083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c37450c98b3e43228b2c5750b2a02f28b1c48f0a4945863a686d10bb2138437c86231122224c438515f8bfa176c311515d8ea20dfa8adc50f0eb2149a8acc56d0b7a08ec041912104f643ac3df5157817a1d7c3a346bd8d561af43a35155855e025406983d8a2a7022413d47e391161f8a8a8d1510bb617745d0515195aa1764575514fa29e09ac1328f0ea29f3e341308f3a831b06342b8856d20cd06367aa85691ead06260c481f30319453608a8432a16b0da485a514b805a0e8a12cc23f00ca0aac12c514981220f5a8a3c19f03360f5a2fbc51b0bee008c0cc820ca28b1fec8a1c89d0fad450642487ab91261eaa89fc22b227b04f40c550198cf6406289dc7590a1e17ec1fc8625227343c441340bd8db21b5c2ae40b98172002c05e5137847e0962896c09107b1432611f90c8a25715dc35b85aea25307a406f51238bfa0924150511b81220f6a88bc75f0e8e1b5c2e6855ca22b15d42e285f0a227143c11090b50a4e43de401884f90a2213a816c36d061642d280cc36d049217f415081eb05e1405e01f81050045223609d822b064a062a40dc3730dca204e30187468f8314641b986e70e8d0ea602183a88f07163402983b48eff1f044468782874f03bc03c42458abe0e9c81485791e82403411b80370efe09141d390291e8215d481585770af2403440d8e4b0a8e15142a08ccb199a0a3c88a90f7225a3f147c78287068a09841528dbb007203ac89480ed041a433c03a477f874e40a42bc900d0aea40ac40983a720521f1c3bf880f0af240341c68f41006e157c1d1481387c2406480b83a7205215e48068577102640b2886c0f5016d43de2a38541051e445487b8fc48d9b1b743a346c98d9a1cb4364502790ce1f0a409c5450a821154221912307b50e9e1d38dbb04de3d023bac6f107e2179a1d3c3a70eea444c8064775902640b43ba8455204d1dd6409902d074e006c3ba910d20311dd61d3800b0eea392c07781dd01791dd61ce88130b460f8c3ba8580a21b15142a184432235439631a87cd8e3617ca3bac55f102640b41d3857d201a4434407877f0f8e3d048958013226e406488b88090eea1f347a082370102004c2a3853f051a16fc131827b21ca3e3a89bc23701363f141468244a21b0e341d180331c96023488651338a8a14fc1de50e5853209621d3c54521ca403401e83a6a25b151c2a0828f2259448611b80312241449e01c9126a1cb204c81690e5007644da872d0e5102640b42a385452266008a88bd1171f8944de22d8ecaa26b08dc122513388b63b2c221810b204144c62de82910bc944be1118186a25b0a247e2512b8afa3d0401b900ca253015c02a800901d60d14106512781de02da406c3a30bce2034433c88110cd449630b82bc81d7074407580b2a1cb3d0402c9124902715ec81590e510263d042bf900d006e08dc2af91270489446688c87cca24f43947a0857b2056151c2a0828f1f8a0a1c151912584c63e3a88bc5470a7e098c88b50e59e8215fc8068037071a15ec815855f202e0e8c7a0857b205644540408013046e151c29f88090eea1f341318f8f04b20a8c14c90e51f89405e1f083ef2032024472548138f8e1dfc40787bf0eea204c7a0857f201a00dc1c685772052157c2a28541224a3b2c1d183e107d60fbc80c90271c96076401f80b501de36ec1ec83f507f6405c2c2804b076544963e3877f101e3d042bf900d006e0e342af912520320f841d151258afe40342a2854107b6111422b9123a04e12d4810481b9e820a4c018902d046e157c12283ef071a15142a187bf0eea206c22d845508863b2c8139021021610c425584b5203202142dd83cea2430a4c122511f8d22051c181511d81ee01e288dd021096a10c288cc88b1011445e7c782a304b1445614782931f8a023c7255113803e002c1d351118026002c03c510f803e002c1d5510d871a116c765801b0016332c66683a308aa00cc01690271c9636ec0ec808b0256442e0b8816504190eb62ab8543075944262b88244a20f1a440a3847a8f3b1f14436879ca20b206c4458788a2071a8c357874680ff023c059407d80fe002403e51018b5a43fe35486bb0e8d43ee1cc90faa1fb1654179806104b543ee2e8809b07b143e604790f785460a1a082c107020a0832874c39521d143d628e8613080d43ce09d83210305205e4228816a1e3227443750ef9116206a876c7751025209643b8824a1d7222c3e650e98afa0eb2873c395074d43962de827a906704f4106477b8ef620ca431c58507651de63bc88628fcb1dec3f248158ef22052871c5e71036222c43250e18af2436a86fc3950afe0eb286ec63b0b6120863bf8820a1b70e541d550d99bfa0b8c70c50d781c64356426879790ee1e5a869c2250162077a2fbc141028a008a2f9c5f70a8217ca868c143027e008a867c139026e008a866c6db033e132a865c0c101c14326032825aa18f1fbc44e888e87030da41c042ad847e0ab414150c5a18a403c1f1901aa18b0f9c1f69008972b28f45cf848b1729430e111813b031543060cd819f07b542fe85f901f07de402285fc3e907c6404a85ec455087a409285dc7330e6242e602e8061041942de21b84491ddd00a601490b7004e00ac6fe50b78052357c0188d44805300a401780351a8d428e85b8e8107da428a85bc3ef07d639f285ac22106fd) (ReplayFast.packedGroup 6 0x46c2816c75522c5287e3a6915e8eeb15a43ba48a386d2444a450c5112399204e1f491748db31b64409489f847e46da44ec36f2305226e50b8a1e912708fc8b2489186d24572445c29322b1221e1c6914a910316fc8a94863871e218a43bc035221121463ae902c81d700e4075484580720e9a420c24121f10a7e1b7829e84fb08ec13e427b847609ea403c21d2195149e287852687630e3c1d843b5871e0ed2178c36d05e10a861b782a0879b0e441e642cd847a0b321bfc36906fd0df61b4837c86f70da41bd43a3871a0e8a1d9c38f07650ede1c783b6884f0e4c21344b38a2212ca1fbc51507ed1ed640387b4900b201c40247f7900e1fda3f6c8070fd91f8640387e08f37201c3cd41ef90a207ba3d8c8510f6120b6428882c8ff32144420479990a21e623d3c8510f4d1f263fc87c88f1f1fe43c747878ff21e1a3f4c7f90fd1001e42280068f1b21143c6487590ee21d2415c87710551f7643b87dc8fab21dc3ea4839910e20e243ec893112120f6449883c8fe3224c3f847d391261f4a42dc89d10b51df644e877c9077227441d4835913a20d2413c89d104d1fbe44e87ee90db21b443e481d910220723c5c8810f15215644588548ee7222c3b94831911620c2394c8a30e51217e44f872890bb2284394485b91361ca229ec85b0a79216642c853c90af215c29e485590aa14f23dec85f0a791eee42e853c83df1eec0f747b98f7207ba3dac7bd03dd1df63da81ee800f1df400347778eee001a3b9c773000d0cee1b5833a867b0dac19e44b18a2212c2231c51308c50fe628a83f8879f0e441e745258a1e1492290c50f0a41148e2878522a16f114485b51e78482479a7cec2211f390eae1ca83aaa32f08fc8cb51778a3645da8cfc39b233d456e10f915aa3e31d7485a51718b7e45c28a3c399228d45261cc9148a29b19648a6511b8732446a890c56d224144b61cc912c8f070e3c3c143a9872a0ea2866c04121b513fe27f90cca3df010c87342af86ee0aba203c51d080d0a0e1208282850f0904143428584820a12263c519098d0e961ca83a487bb0e641ee43d787320f5a1eac39907a90c061ba8300860b0dd4182430786ea0c1a215c39b08550d3e1b9834e84b708fc12d4257847e095a12ec23f04b90a261208288855b024c1564433873610ca216c39b0859095611f8254877f0e5c1df447f8a3611fa23ec51b08f911ee28d847a85ff0dd417f430386ea0c0a16ac24305a90a2e120828a877b0e5c1de43b9872e0ee21ddc39707750f661cc83d887b70e641ed4431873610c223bc51b08ed11e628d84788a6f145c29b44cf8a32133a265c5190995132628c84c8899b146426650c1873243021e0c3970781468e1949188a32b0e6c8ca5181848246022adc55b2345441e28d9106a23f0dd488f51ed8082438287ec23f21f9437e02190dea3d705748f4c84b0f47221c3d14fb39e76116c7a442598b3e09623dbc7b703dd3ab67568eb71f6611447d047cb910e1f2a3f5c8870fd546b602e820c9d633ac48d651e7854a024c14351e58b3a165436243c180ca167c1e051e3819e032c01151e18a9a006489b518986ea1a1c09d83029f3b143c3ae85249f371d7424884eb023246fc8a091dc9ddb3bb421c8453089e3b5a776ceed088e110c76c4eed9dda116c8254eb39d660c5c8c44eb394460c44581442f873610ba756cead1f3a116c7594ead88a6113c7564eb1a3c23ac422d8f9aa3c3111c2218eaca3bf13ac8d351dd8426476e0c881b8a3b3111c82651d788b6111c82751d58eaa144c8e6841f107620f444e8893108e20dc8b181e308c5474e2ba85b2a3a31d5424784eb237e473e10a885303721ece40387b2a34f08848d351cd832e1b5420f84b0a39708a40c1518da31a3d3474b84411ea114a62878528875700f41d551c98a36145c24f51c78b2a16ca8e2c6050c0615728e1c37502760bfa8e0c84b110b221c44251bf8a1e08542758524942f0c741898319142d46f62ca85aea37701648dcc03b00e946de1518284a36b0aac31682ba9ce30f841f78e70a3671f8c40451b19dc2416c21d9052a35f3c0c830844521312c2639687350e3910be32c842e943f2c2450f51ad9d6e3eb42228fa0a357310468f844519e910be08a842ea35328d403689e4a34f143c3ae852521ee0e028d2c03f00fd468e2a6801904b546860f881fb03051f462de80830a7a09ec42f87f90fa12c2618b8311161128a60fc82070305287e50f830b1451467e0858430a33b004400c8074a337464c8cb51998a36145c251519780b2096a8cac5190a3610aa8c9c59d0b321d1a165c23d059546461118182a31f0e6c085842ea31b463474e843d1d41463622b84451ec5204e3b08812a3170e6c217518994320c2c51151878452062a8c2c3970b260ef2878c23f0b2a095a3ebd0f10fad460e06082a0a303174404d8288a2ff1844306855ca2fb276c53980a1158145ee246848b170939ae735917b1cb60f84743517b9cd645ec1ef8e5ea2f70f94735ce6f1cd60fac72a51798e6a1cac3654b9997322e8c26b8b9ca2ef04f423d517587ce0f8c82f517383e207ec0c251718476022413e480f908a203a8b7c1f103f6062a3cfc8450f3d37d631c862d0e8d378e6f18df50886372a8b6c3eb07da356a8b5d16b08b211046f3516b9bc6111c6fa51698a92152c37451678a82)) (q (ReplayFast.packedGroup 6 0x323243fcc1f268a324c16e8c7505d2325c3218c430ae20b8c63b837306ea0dc40eb933b06ca31c4375828f153e0c4c330887f0f92438489a803718f54d161bb8371268718cc15d410986e60dd408482d50cb232141708c97088631ec99ac04321c148969988c4322424cd491253318b7a4cc46385341a65e02aa99ac3ef18f615e499a533f86ee0dc498c533d81da0ae299dc37306ee4cb299cc313153d4cde1b9837724fd4cd61f783a918f54cce04180aca6630dcc1bb85b90b760a2c04d8c82a65f1e2c3e1532d811e0a0a995c45d08ca31fc994c58500960ed2993c465231d4c96649829318014c8e2bf83aaa64303dc15c531f8c760aea98ec57907554c6e1bb837101ee4c6631d82bea62f193c8cf531586ea0ddc97ac05904a9494e24692f48caf087492946538cae194a989c6d30df14c462958412a61f028c10881baa61b15fc866528f818a4a3a985c13d03094c2610d815d0f46212c294530783521b9c26551b78e9e46da982c7670d8d4c0e3b392faa603066c0cc807300e2008a97fd21f06fd4bf60c886d306754bee1138536a5f319fc09a82f0a5ef09dc94052f5826619e4231521990ea1eba80bc08f0482405a8a8cdc102a23b425d8cbb122a22b9a8bdd2190a492ec68a88bb10bc22e72572ca3122f62dca532c48f1469297652e8ae509b2299252ec4d709e22972979d1810482133c04b81a30512154c01152038b4a480a978c14708fd4bbe26b89fea5db4bb45bb8495145d4bb6244848b14694bae33c869e954704c40998aa2a5d339ac409904307de420a973c49517294b96089810f04194b8e83e8e8107c64162546c4ed09de135454652e1807a01ea96fc4070821428e8519054962f04c40998b16a4db1d5410d849524d94b761958182a5b70dcc0ce820ca5b313a424891a6a5331d642ed86d109ae1be23f8c7f10ff945162e38286853f451414f521d844248722dbc85b253116d62da853f0b6d44a610887990f6244a2941d28325af435406f52d5877e101a94dd29b01bd053610f850f01c21e443cb877d109a053429452d3807202ca968c5cf05114b3e10a9282a59b1b4437c47f58fea06e2963c4e904364b1a965c14708f94b2609e847ca41713a490552c7892246de29291b70ded1fb63f68728a47b1d3c91e482f87360e64264479b8e9a08442ed80a10f351ed63da882ea58b492c0dd47f58f621fd2926c1910da649340dd520b8bb6482a961c03f01654b060c984b0a57f02ac3c7881090171c9437c47798ef2202a95ec04121d14aee01d916500454ae601e90e6a56f1e8c3ff837ea56b166c1df52b38276061a958c119036d4abe86a9286a55b20f442452ab870206ec954c7b110054a9e06180dea24717f489187d70c454a960cc819b00454a8e2ee8622a54304c40b0529f8c9e463a94ec20d05f20aba94dc7970f7120a641e8828a53321bc31151e98a5247a40b152978bce1e3c43552958ea249d2949c75124a5209e41383f6a5230f14947c60107ed194e3298746a51b180414f528b9006213c2945289818217f43cd4569842215a494152878182037a942c73d055d4a0e278874f0a4d4a060c886d3067949fe2e382849067146c419527d8ea249ee1c092798df249de43e87fca4eb08740529252a4e7048c08e8022a4e320b442e526f893244f28d8c221236148369068622a4db14a48f48160a4d7010487352518eb64942934c7c91021499e86a8528a4cb450c3c852638406060a930c6d5078a12ca92fc22d0a6d49761bf87a702c1496e8688304a4b303141fc467d89e219f292bc21309e246c290dc6e7099d19f610a80a122b6486c42681e90f2e037a2ffc50d099915a6369819106d613c43a782150a1e211c42487ef0f5621f419e833b037206ec37c86f70ad2020c2de864301fe028c2f2886521d61f8c42a827b059619f42ff885aa4ab04ec18152538702487c06f5251a44e493e43d86228f6f1eac3db524d8df2492e3d98898a493065c36a833c9c7738ec1498fd6a48f06ec8fbd1f701bd49160fa82030309490e09d8304a483165491fc059226d48f68e68526a477165489b52398afa0e9291bd21f070148d60998160a4671d441c05231833e1332917c59f077d48b60c984e50da212ca915c56d24530a4c8909225a04e179a90dc2152435482e3a6922522b5189e3698a1f0bfa09dc43791430fde482c14f46218c4e1c8431052278426488a912c849109a21f443a9220a4471d6c1c052218df21c94311521f8f32200a90ec75d0701486e8ad9219a28206ea8d8c75d2361485e3cb80e0a42b15dc2d9521390ea1892908c1910375483e0dd91410a4d21ee402887aa41b47fc29447a78f4e200a905c1e9067948268b28078a40f064c3689205883e12c2901c5fb0c49480629391ff909e21e28fec0f700f947ee30082a0a3f316548cb51f78f2e1eba8fac6d1096147ce101818aa3ab14948e6c6f9236f21f442451b18702466e401884f0a4d460e099815ca2eb01b405080e2a1af087c05290d70a4d459602a80570419458e00387baa2bf15d42d7515d83d60382894d1290375456686b915a8f37037c311879b10f545560098074a2a7030c070514b9abe111c6c547f78fee214a2b4c6f70ad21be288bc399222d1f4611d87d0901b0e3440651138cf24752884c23f233543e61cc9154a0330c4c80c50cb9dda) (ReplayFast.packedGroup 6 0x1ccc1b9837506ee09bc12a825718a231546348047002615242a58583071a00b41458c470b7a0b1c62c83d907ea218c87688151012215c4438649190a316a163c5bd071a08f41b9837507c202241d1880910aa1dcc16482c7160132161ba837707d60fbc6318bfd096a024421883db002a152412e4c8386e60ddc63dc5d101360a2a436c10906ea0ddc436853f04ad31de00490e698e316f442a4b95972a2e4c9738a38988716fc1e64b9588ba2e54244848d1475307e2a483d890db21b40844c01902a1dda5e1c3f501ae185c20a486d86ea0ddc3e2d0db00120952399c37506ee167c032825c8cc30dd41bb90f08cb71524009825c84f315f41d4410984f2307c08491ef18f50b9e00980b4821304246468279183e115464941098e66324413c8c1f266a31ec6388c43006e15cc89a87c7101e0b9c5e1852b0212198432d83a28cc309e460f873319224cd463d82e718e2310c01b8573226a1f1c4078bc30a561f1433083a28f8b08143a08c8508fe110c24f86b5192d198613c8c1f233e4cac25a8c828cb709e460f933518f631c462180370ae644d45e187c510da1cec3a0863f1802325c32d932b190612d428185050dd6049433086950951300610287410c9e1ad423f849e978709e460f82050e82322423e8437089e321494f8c9685cf09e460f873319224cd463d934b00b62f0c60082e71911300613c8c1f18021ccc6488c7118864cd463d80370ae644d43e2886d0a564c9c232863f0c9e127c2508c970d2a049433086eb0a190b9e6218279183e113c64b82e704d631da9a5cc010e6632442c98279183e4cd463d83bf08ca32242278c970aee4372600c733192209e460f933518f61cec0ff934b269a46141fd8c83099e30029a6c279183e1ccc648933518f64d2c295873b03fe004c9a684cf07f64d4631d8410a69b300464183fb07ad4d2e6428437191130066388279183e310c29591ef0a0a31ec0d681d90ae600dc600913507c602143e3878d01591cce13c8c1f0e6632148f78c7b0886324e1748c9698ff0fec87d4c7581ee01da399cc430ace168c6388279183e1ccc3a08c75075231ec01b91350f8e203c63f8c890746113c64b82e70c9e1b2c8cf8671096a1c5464183e1192531fe6388c430ace09e460f8c75075231ec01b91350f8e203c3df90ed021614ac1d1932b190612d48cf842d0aa2117423283d518fe0fd42c283b0a65709e460f83e107c6324c60081d90e36143263ac279183e310c2b38c710e8a08242a1918f233e12d464191ef18f600dc89a87bf0f8e43b44078c7519124c9c995840717864c441d180ef07c6300263acc43006e159c1d1844f07c2325c2bd8c9284f309e464b845908a6116c2238c8d191231ec6428c750f7e43b49a58c91269a150c87392b9001a2f0c995918aa23712d488d534d84f2325c22d935084f309e4646845726b109e613c82e526a909e69ae934d04f2310c01a8c750f8e1e7c08d81ad0cde4d6a9afc05b077d4d5663b8c43074a31ec38c935504da32429aecc8908a24d6663d93578afe0e9213cc2e518ee0c5c13c533d8a561282912c1ad26b531d66388c43006a08dc89a88770abe15cc64b8c7b075631d2638cc4306e60dc49128c71051e0a346498c010e364c960ee836498eb2f0c621826b05ca31da13cd35718ea325c9928279191a115c9918c7a98eb09e4646845926ad09e613c8c7524d631ea998c38f0b0a215263acc75192e116c9ab4c7584f2295e0ee837306e221fe38c836484f321fc13c923918f521fe13c8c7b26ae21fc646845926b2325a43fc371267a21fc52b9357192609e463d8c0126b2325c55a844708a6321464483e9190614ac25a850290ff324c13c8c7b1802310c43f8c910ace4cf49ab8035226a1f1443681ad036632349ac8c9718ea114c644933126ba1982998d35704f231ec9ac8c972662310c43f8c910ace4cf401a91350f86219c32f85a50bc54d76375935b8a5614329acc57f07564c9213cc27918012aa61f783a284f34d6c6388c4310fe32442b3933d26ae00d489a87c310ce1f1c3c6837306ee0dc454a8aa904f24d64649935d07da0f8c6468c830e3617142fa857b08b6325a9aecc4310fe32442b3933d26ae00d489a87c70f1a1f0c433935b18e20dcc1b88aa906ee2a5413c93591926116c9998c97035a1c5c1b2535986e60dc41f785e726b24cca9adcc4310fe32442b3933d26ae00d489a87c310ce1f1c3c6837306ee0dc499b82850506324c2dc808107de02b42f39359835a1bac1b25357983e0b8c621887f192209b463b533d98864894638828d18020ddc1b8933d264b21fc6488c4304de2f0a43fcc4306ee0dc443f922518e20a3c9a18c92a44b310c99d9337264921fe43f8c430ae631ec2af83a490ff21fc1b89225192e4d649ab935b14af0d8c52b535b988600d489a87c310ce1c5c38c8c93191a4cc427a85e6a6b31bac9abc87f244a325c9aa8c7b0aee0e929aac57708a211146448c850d6a4d4e3278670a6a30e9463d534f8aee1ad4338854b0b6548969a5887e98eb190c9128c74a69b040407f8c85268e31d29a5c45b18f64d262bc83a4a68f0dcc1ba9345822a196416a522586e60dd431f864105aa0454642487f983e4d146498c4305d2325c2b8934710fe3004149922490ff307c01f887ea68f0ba464b837306e21bac378836503b6))) (q (q (ReplayFast.packedGroup 6 0x1e7c3df883121de0a4c5f98bf7020214ac30c8ddf07b60f6425d83fd0956109c22e849f0942052c08d81ad0a1a1d7c3a386ad04da370a056c009001600940028447104202b41378e288c370a8c89b40ad8012002c0128005088210ec22388210a82186c7be8f771ee202b41488f2d050e0a8c296c2691e3d02b66368c6f0a82157c29f80ad1ebe0f6c1ec84bd097609c41348f491e3e096c89b82f505e6034c155852c815b16ec1f480ad0f121e3c877886b079a17941fa861710cb14ac20840ad87d2021442c80ad01ae06b4988852b0a1a0fd43758bb68c3700240058025000a111c13788208c3316ec1f483cd178621622f1c5e30c36186442e48218a7e42cc7bd8e8d104237e242cc08507d202aa410c00904c23eec89b82990546207e4458fe0800b14fc0028f051d4635c470782611d6a44dc14c82a311163aea3ddc4a908461d943a340058a7e00146b98d5f1a8a098c6b0913705320a8c4458d6282ff05fc0b7820c800b15042af853f188e00143dd881d84de3a9a3ddc5410a7e10e421f826f1d363a7c75083db097a12ec60e8c1b04e209a474a8e9104b644dc15482ab05ea0bcc296c747041a14b435f817f09511dee281819f0a19179e281850d033e133a211c4a90d0a1282002cc27072616ec1f4826f1d4e190421c843f1d3e3a842118823103e43bc410881d0f1e1dec42c8e99077e117443283e90b7602141c980050f76161c74889710bce02b4375922492e30a4474982a3050d001600284270956309242cc58512e22162211c3e90b7602141c983cd079e0fd420f8423077a3a642c2804b076a25c46004bc397861792623c26f1bf9309e1378ea4984b14ac610c50306c6141240ac81507650f3604285bb079930562c2804b0765302620583bc97f314ac85843cd87d20f325e8c69125e12eee2a0853f07f60ef400983d8976f02142dd83e921c60f3252bc0310056353a399c4b5233d0cde52b83370e6621fc6714a55803602da43fc04704be098c1308cc319d62fe45e84733981230ac1b9837108a633cc2268c6319cd0cde52b82db066e011c1318261182a4c6c5db433786e60dc419b8c2508ae116c65b8c63197d0cde023833708ae115461f82e504be309a19bcc21188e011c1b9837506e22eec222845108b61ccc69b8d2f1a2a34842bb864f0d6a19c417283630e2e333c69982ef051e2a7454f8a55154e0cdc109875725551cce22d81dd008e0dcc1b8826110fe1ccc5f94bbb808e09843998bba992f07746484c9384264aaa648c0f50171308699d837306e2308422b845b194a32b4631c1dd10fd1cce076873298b706ec9548890911315cc01b91348fd3201444447bd8fd21ef2602c7570d3e2224402837e97fb1d5c1bf4a9384922a4a52bc2db18a2295c62682e305ca306c22d8c6c94af2ff452b837306e2316c60d84571809316e1b9837103ae0d9252bcc6318b60d8c64882e914ad3246023830918da0bac227803f0216324462f4c63888610f4636871918c53246095817704ca2efa644c541190b15443384a579836116c22b8c6d14ae318a5eec21d25250b6e16d8bdd05b64d1c62d844318a130169928c6297bb0b7c63642db85ba311c5ee9347180a4cfc68c8447008e34fc16d8c8384be334a634c013016d31662a585430b6530e6006801b0169301699f8c3897bb011c12f82dd17b92fe61ba837103021b041994bdd808e09845ee8bf901da2eea5eecbdd05ae30125eec04704c22f740768bcd05b62fca5eec04704c24d1c076844717b9312e604873304c2312a62ac25f1985312e0768bd0988f098c0234be985ba30aa3bac5bd0ee92f5681385e4979743b41d947c598120a3464e466184ae14fc3e241098c9e462a023c1090cc2011a5e3c1d901692c060418085193a320c66d486d902e1eea431d1190745215e1b9837506ee196e142865b0505011e4368047058f0b1c2b3856518a10b1e675857318cd011e4368109058e011a399c37706e20ae2163c37706e218d415d423d83b60d92023c04719d6314498a826f17a1011e02387331796190c5f4823d18aa09bc3998cff1912215c43185bd1906328211ecbe9047a31a41378bd4847b2fa42c28643047a0e341b9837506ee2f1c98a8bbf009600b412a8257002615241458c470b7a0b1c3dd8c59102e2c041ec4bc78c860dcc1ba837704de095412b931510ae004c2a485bd05162f1a5e5cbcb189632ea5e5cbcb18970dcc1ba837719220952023c37306ea0ddc0238c851796312c648c01505aa152c12b4c4b86ea0ddc12a4bcb86ea0ddc625825500b209bc5e54c859a7e0b7c65d4047808e33ac5f4cc671a764c545f48bd9182a0fbc4438bed90222f963e4912097b30ddc1b880f505712c061fa83b28593020c055404785922c04023931517a1011e0238bd5a62a2fb2023cc8910c6320c02385bd1909011e644886310ae19240234863a62a2f62023c03706ea0ddc12a8257262a011c009854917ba43b41ed8809096a0e8c1f58be490af32241c68c93047a215c40a80478e660dd41bb825504ae4c5402380130a922f545ec83d907ea218a644c3c319123242649c73306ea0ddc2c1858504ba01645ea4c898e760dcc3a2837506ee32242a485d304ba004c1414c9187c200dc89a87c7191b203c1d14c8986e60ddc1478285190b4c545e34b0185924c545df42c9847a) (ReplayFast.packedGroup 6 0x147431a8bc897f70eb46468bfa979303d420b4a4b843e4562406c23b0ac231c21d6c3ad178620345e48c1c901b305c5e483ad053e20346328a4b1492314a525cc1b087a3172406cb93189216f414885611492314c01983ef101a1bac52547798ef20e8a60bcc6b17930eb414f8d15179230f460b8c231836347260bc51b0a3a161c2c28c16984731cc2b382370a32147461185b907a931ce5c98cab0f7e28fa611c39310aa19243208cbd05c2350a5e4c29f1792147428b826f19762ef25f6cbed07452f265e483ad172634546558031053e159c28c851d07aa150461191210b7a145c28e87c70f861e3443382c9199e1792611c3ef075209bc136826319292f261d68b9318462e4c14f826d193609bc1318bc9184a31ca655c293051a32aa68acbc30759342e0d685049a03117c6634c9597a633146128c7c985f00ec88e4c179a020f0464a43ad985e305c1d64d038cf6216a67fc5c7051132ee07b841298af161c2c28c45988a0f0462b4c3184421d741bf90f71f3930be1d68c31185d31060c084a69863134461883e913f230f2618c5170a3a10442098b5f056e30b68d88b3897d749c41fc43ad97d632ec61b8c2f075a310461b8455185912b653f84d917090eb61f38519075a30c42568b5c99fb003486d4cbb97d632ec5d38c1b19fa10d42258d1e99fb34b421f8d1299f305e48cc4ced82ee47f23dac7b507ed33ae061821f19cf499c0704cd98a3614742c3858518fa0f0466c4c8b8a36147464583c119f1336e07b91ba99ab146c28e8c990782340a65dcbeb1975334e07b8418999f035c30b8416997734e460d8d1723de110c6744ba78e621cfc5d38a4e97d70ba45f54ca98a2e146426f84eb172d30ee2e385ee986b47fc3114bf3854609725f5cc37181a30c421e8435185a30d44b8c57f075625c45274a3f8ace00c489a429f97e628fc676857f053e0ea461d429f97e628fc676857f053e32a4693815107562faa656c5170a321c642814ca9947e33b45f9829f0296145c28d932309462fac35c814f19a928fe5f98c0d1a36145c28c8cad087a30ec51f8d30991b145c28e8c2181ea104a5f9cd41053e052c28b851b184230ec2298bf29843350414f814b0a2e146c60d8d1b08722fce2508d268d330a44999429f853e33b434c8d3117e61a64698829f19da306c22b8c3a95a3150414446998a32145c282829f19da076c568429f875a346c14f8d410d321cc439f8447087230ec5d38d26875b146c28c842d232a00341d6429f995215fc34c829f1a4e0eac86f897194521ae48e4429f8afe1a6414f820703f2120422f8cfd12e20ea40c249718a3614744b84bf3887a346a5d3c1790d8a47223bac2910ee92e4e28c851d013617441ee4a4f8a2e146c2504a4b8a2e146428146998d32145c28c8c209493146428e83d707aa291e005854121b51a6634c8d3109d234c428b851909ba291a34ccd310a2e146434c8a4b09a6293a39cc51b0a322fca34cc6991a621ce438b82e31a82116461d47398e721cc44fec2e50e391a6669887310e7e14645d386c517260d8c6468699149213644fe469999aa1cc439f8ba70d8a350434c91991a4d323628b851913f6137c5234b939a62145c5c98d310a2e14646464ba79a62145c28c8ba719761b363668ccf148e13c45254ccf89b213945274cbb8a2e146c3358667232a128c68d84351a4d2e9e69885170a320d8c5d38c8d948e13a45254ba78a2e2e4e26984dd149d2e46062928c853f145c28d8519053e34c45c88ba709b62e4a5c8cd310a36146427384d317212d2628b8519147f076c38c8506853f0a7c5a4851b147e282a5a4cb4919da2b4460bc5190a2e2e3e0ed850496934ae48f78a2895fb0854636852695a332b461d4869991a21a214fcca5196e32ec18486350a3614745c78517172634f407a82b7056a2b4460b8b4915fa0a443ae90b5018a180414f4cbb9976342c31a8d3d07d203d460b4cbb8a3214741ea83d71976150400590db19d932ee28c851d22922f0c60b83ef1a7932de28e8517082532b622d84451a8232a66068d1a994b145c28e8410993b32841bf4c6da3fe1892520c383058128fe28e851b147e14645208a39193a31b41e28c171a7a342c14890fb19513286909880098db147428d8a3f0a3229045e18c6c993b147428d8a3f0a3229048a48c6d94720f146854c63a4ee1bda623c05900f5309602c803b02ea31d260dc51b0a322fd2606c64f23292fd6085842c97e70e6c8a64bf1981a0f046014bc38a3214745dbc5c507a927e628b85190e36140a4b8c05b077521ae3b1850125f520c63a886d124f52086032922e8f3f143c274865f205a470434f46cd93f24bbc4fd46478eca1b2a322c7610d99178e972918a8a770c8419184a68a730a346d24427867e4602210c001074907be19f8288835f1b6c26340ad8b8e17c2028c2a32289013e2a5825a808718d42f84025850e152489b40058ba20f6a000c041007a010c012800b001210742af85410afe15f42bc80050876111c0808821015a37ec8b5914b17ea2fdc6ae8bf11bde2fcc14991210f7e1f1c3e190ed21de1e7c3c68867084e14ec29c86450842191c29586191bbe0f6c1ec84bb07f60ff41fa8dd5076e0004028804f106206b40d881af0a1a07bc37585e29063046c054814b01ae1eec20d4427a2421f0c43387c70f1a)) (q (ReplayFast.packedGroup 6 0x1c8c697532b8232058a993c5e109f2058c92586fca64b1d54294531b8146296298ac01b002a0352988d1eb0a454c36167911ea5e3051c18352ef89d6148a973c13508c5473e8e78526a2830c9c3624c3da28230f230ec5a50c394b861a892dd85aa0baa3f6c36d0cfe1fb497c52d7883e118a966c4931711187610d861c8283050421852cb842a48428cdc4ef233647c2963c7590a514aae098815ca5271d64290529189f61332178c7eb05e14a36448927725994a2e08281488c3b1d6430e8528a4f704441065271a17e394472283e11c8d49be6fb8ddb07d23562933c1a9034210c2930c147060948d624b86caa227444c570522fa10e3a2c1f19062a44b084c4485213907a1ff28a5d2e50861078e360914a837f1b042da41bd867e0baa0b1c1bd03c206fa0afc16303c6057a903c1e7037147de1a88288a3d32d0c588830d146546ae3ab91aaa383018412d51bb8b6a46b6198807ca357086492e5109811a44228d2cf551c4e0f8c7ae51598bb62d425d7c5db0bba2d92528d15914a212445d7519983520d3a8cac065226d43e603090f8a2eb375497d80b8a2b70dfc3f486a0a2b3124c2478a4ca2ab018c23683be94cb12445324e6f8bba029c1e28e6ea29b3b7464d8f06a2971ae42c051458eaa086c24a852885cf00241735119941a12245055113892a123456f4ae194222ba42458ae0a213071c05950f985e6096a871c52b0e3942d624692349b4b08846d2502d8ffe409e3f592f89f3b002c8aa4f4b89324b2274dc2dd223d3a661a282889c3b086424a8da49bab077405c4da58eba4a2c8f84433a5ca10ca6b1d1c10a51187642688750c39350e6a18f4b07d2386a6a1c3ef07c238726a0c08f016d34fe833908b07c63a3a69ec3fd225934ee02d83bc9a6f004c14345e3981a178a699c21b23d134c610891748fa30a443e84aa980662aa20e9c74b03a534be3a792c69a5b12248894d27a62a442268fc37721f1321e10f8c868c8b0dcc3224d1d84564b7268dc0c5252134660cb92609a2b137c9034d138a1e40b267cc57319f133d61488cf4995313d46544a57806e295a687c213246533f6116926e910308ec4404877846e21da27fc51909fd33e601b83a299ef3c7c748845b1e1d33d604185bd04f5339625a83da99c31a44965479f8b1e16443a3461b8b2a186a0e9c48f0f3d03ce00d800d01e6074c05a4cd9833e132a66ac54d0a8a16b2667c0630775331e0fd81f303bd33062cb83bc997b1d1439e851b028a11f465dc05f041932de5c38c9f892228da64dc45508b63bfa641c04704c6320a64cd19304b604e48d64c8b8a3a032410649b58432057246cc23f072e167c05e48d791ae23642ae49af8426087410c89b49347268c24589ae990f030496b915a91471d744514c818bb61d343114c7d84661dbc29b4c73813212f41ed4c71811e0a2262bc72f0e6e1c72622c75f0d8531061978186987b08540dd4c0784264842601c0c323ee48425fdc64305952f5e17281869453121c5b9497196ee120c5c247e5864a061a31fc1d72349160e31f826d191a168c2c18bfe8c7f0b942d18c8d180e160e02783ac8a7b0a8c19f923f0a920a1229dc57b0b8e2f5a1d3c03900b20e9a1eec5a3009e0eb46468c02809f0f7402789710a7614f41378bd28a7b3034222826f17bd14ee1ee8c0d009e14f422884451a2614ec1368cc88a7b0f74606804f12e2338421d8ce50a7609b4662453b8a2e146c35c8c4087bb013c2b3823712e22fec1c785830a36146428e853b18fa33d42238ce1073645342169195196603ec00d80150a9618fc2a883dd19ba09bc5e9919705da44dc16587e50a7a0a8c2df8c9e8a77013c2b3823712e2045c5fd838f0b06146c28c851d08b6115c8d58d3919320e6c8a6842d232a330407d801b002a152c31f855107ba343c29d82cb05da096a29dc7e50a7a16ec4fc8d42809f25c42d18c3d188a045c28b851b0a32013c514845b08a246ac64c8d2d085a14ec8ca4a298a2e146c28c8c7d19ea3384229842d232a339429dc0150a9614ea027c2070a361cfc28c8a2918fa33841cd914d085a46541818015009d28a608b82070a361cfc28c845b08a246ac64c8d2d073645348ca8a290606152c8cb4c45987a303462e4c3d92e211146294971987a150c8ca92b912e130f61d5851b0a3230f44b8c117188a2f7c223843b17ee25c45f14c45822e09bc62e8447087631bc4b88c60987b33f42164a298e62145c28d873f145231ca5fdcbfb0a3614746224bfb99762fc607b8cb697af1c5c2f74bc583ae4b0a2c1c5850b0e160c6388bf119162fec66c8bd71902308c61e8bc4984706046114c3d84de315a29dc53b04b52fee2c2858717f6116c2228c9b19a92fee2c2858717e2322c63885a317f6306c61e8c870886335265dc26f1789326e6068c8697e316142c38c9b19aa30345f88c87086e336264dc5850b0e168c21c84531936321a5f8c5850b0e168c6068c8708760eb49868bf0995707642824c9b98362fea64aca29149d321e28d851d190e0f0467b4c798a2e146c08b8a29094531c62c3858518e209b462b4bd78a3614741dc4bc58a3614745eb83c1178931ce36284a298e3146c28e8cc7078231e25f8c51b0a3a2fc2635c26304de2f1262bc51b0a3a315a624c08f050d30f635c8cf8984701649704c1782ea03b48dd4bc98a2e) (q (ReplayFast.packedGroup 6 0x3ec66f68fb104c23dba9f1c291052635e26a2cd5d08a635127ebcfd71d020a347b75339a6723ee47bc82611bed4ce699c8d8904c6366299cc26f267121ee43d93e2a4a350649289223a81235da621cc43244550ee621837aa7cf088410a8a6ca4a303d4171835f0e2e0d8c38d9409283217542fc937d0afa0aec1539443288a50ec5658ab324a22962621c87b27cd02260448c429acf114c6b34de788aa10f46f34d959b2a36141318df0a88b362c6be845b1abd510ea199443288a3dec7a9944788b63a8aa22c2611f3e115c75a544384d209bc67b5433a86609841378fb4a88338941308e32a87f09ac1308f96a87b099478f543ba8720a346d154399a92098c6ac54379ef6116475154359c4a09a470a54339ee609a478c5431a8625012750cf631d42111c7bb543184c209bc1468e32a397433c8e5542f9dda3dc48658eed285b10dc7b44f139eb609a478953399e3a09a47bc52699d8a3b4c2218ec89b2f0c6499c4d87911249a467c477f805601bc3bf91349aef3c6c3a28d871aee099c6bd47458e8a09b412f8d968e8b1d146df4f1ba85a09c4132826b1e3550b6a158f0d04d23d12a15c26f04c23e4aa14c599226d4ed62cc82ab226d1d161318d8e8e871d143a1801500c64ed2a13d42708b611148125427a02a111c805516380a608e40449162a84b3e541478f7ea847508c6b38d6b088635d2a11d42308b611146f354239ba2111c6e35421888a3da29e0c03f2781507e7a98f0f04d235f26d1cda304c63632a0ecf4d1d2e111c7ab541b9b4a2d0a61ec215187950662c794178aea16c2a0ac48516e5504e6dd8f4104c23e3aa08c4a9093e04f423f540f96e6121c518540d96c6502e18c8b38a6d72ce418b8a2a9c5f19ac6224cbd877233049b58e2f097232f2a04c2ab280f0d7c15d534d96164d345785405a80a09a41378f0aa80b3cac1308f829a97352c1478d46a8070a3c7154fdf851a3f7a29ccd5b0a72362271dc28f1c755006397873d27bd4ffe74f814f1e814ff6867818aa7f74fec82c9067087241429fdd3fb086e113c84f53fba156110c8484e2f99824dac00a84308093012c0248e2ea7a719649e952978b7a0a44041929701554fe62b5818ca7ef36741478d7aa7eb3f0c1478f3aa75f0c3c4514e1d9c3a4eba4fec7370e5e27f2636c75918d932863ad8ca1244d4fce0c88c92a7e3060c0c4813d093d4fbe81a82931e892cae0c9819116554ede3ac93b6a41b1d6410d920ca7731fcc3ee8b90a75f4ee49d753ed8e8a1d0c9f5d2e508594ede2ee920c96ef4edc249848716ed4dae39e859726d64ec29f4c221043228c29ccc7450e86452a777ceef08863b6a467ca65273228c2465c8cb0636233a9f3c75b0c4547fe94991ff0c414f969cc8a65144d4ac63ac920ca43b083c95850f784421d7429490f724394f8e3ad861ea7c319ac36253df8cd61b1a9eec75b0c3e21ec91153b58356083270ed3b90432084c4fd46f98da6064470e86f88fef4b3c3fb9280a5d317241fe83d4a41f1d143a185cb05164ed4049820ca08f087c9074e6b8cbe123c27491b6902739ac974881307e20fb4823520f814613bc907523189fa48c242fc4db10bd1fa63f492eaa7b712640c34bf997f242aa9ecc219041e27029ebc2210a514f5643e86f2a3371d748cd53d3822a10c29e8c4fb0e394f3e9cf847ea79b04948c853cb807201da9e4c7b102c54e6624993989197233c18788caa78f0f7c1f68e6ca78b40d472783ef20214f0e3ad837ea76b025c9da53c1821604aa9dfc5d921614ef61f18ede8fdb144c3f6515b8eae456a9ddcb4317120c6c51953b98442085410d89f2a76f28bc2428a34a76b172c14553b399c22b929d8c59707714e9e1188536a5db14fc9d34ae5a5da2b92586c13302622c329d7ca27041e29ba9d6c7570eb62e229d5cb3d090a2d129d4c48916794e9e2a08614a74b13e42728b96a74717241ec53a1811a022c106539f80be0ef29cec5cb050d4e6e04b820ca723433c9c88022a73312445c2539780160a1a9cac01b02554e2608c84f70e9e12449c451d186364742988c31b09262242903c49109d64c428f5c5cb0509474608c84df240d251e8f581e702324742467c8cf062a251a7cdc49114092ac6487890b0ab929865308f9b15614e4e2c785b0a723047c0c1536786424d9a42fc5151a321b5442f5207841e481c1bf48918232086427b8891240f1ffc40187a30f62481a9c7c3030602050c89b5365a6ca28442488ae8a71b17042f7538b847e090c1805389841e149442588490f461eac903d20702b94e1e3699385911e1bda42fc83d10bd4e0e27b92fd03221fd29c0c8030f6247729bfc58f0b594df62e085f0a6f71d2c32f869ea6f33bcc21b8edea6ef004400f80baa6eb2b142428acca6e706a41b25371959a124c502536fa05640341f78e4aa6db00fc095536b88f611dc0a283bca6d30e6c1cb84769193231c464855c924b248c492855ca6cf0b4c92a51eb8922086c08c91eb237d12c636a819709614d96249848f14194d8e0cf8430a6ab1d3c9aa4c07814e301a9b0c19f03bd4d7636993598cbe1bda8cdc22123354d562768520a69b0924758534b89ce13a456c4c3d987a148a99fc3f11cb1050623e814108ed492e04982869a3734644148d1a9c3b492c0dc4d2f863638723f6c6d30fd9074e10d81d30cbe) (ReplayFast.packedGroup 6 0x98c6688be707ba013c61b83ad182e304aa57c6430c8252b665c87391a2d52ae1598414a36f13c410a91b6a953137445052c189be4b0241ec68508ed20de41e8836a94f18ec3654bd785d22f5a8bdc21522f5529616f911e834f164c1dc41a3834e068aa51c13d0deb088c0c2438187021bd2962d2c50ded49de37b927717f95286442937a870322644028380a93f15dc33841a38346008aa4ec32f031149e693c837ea93707f426754998db6133a90dc1a924351b7e36f86e30ab94e560059394a92f15242f854958eca524e34286c284fb005409541958216008a043d0eb010e09f40ca8772a9231924165548f80e2461aa46c5fb09d62bf2a45c49b28c54f7606293dca9130dd43438746800b026c002547f80ca51faa43c5ab0b521572a42c6850d8929560068a54a907003c00e80b6a17342e412e5481a3de077a06dc1eb01b54c6e052931aa8ff167c1de547d8d1a11f2968c34725a151ee2a085b2a50301b44fa47f583221fd494046558caa19443a354798d121d1c32a847ea8ef10fc7a64f6388863d8a863c59504b526ee107821113750cf6863833c8c9b28ac03689da8c97193432587468fd308743ab87e906fd47ee10880a10375333606291fa99973334665820c913b1804124889ca8eb08b43b1911f0932441c29b84fb27a551ce34186810ab94bfe10e92fe85c304ec116868723460ca40c382e1260951c633c848d0d4151be19785b4a20b0ca4921485990b244141e6546d843a01b497fd2ff01c151ae09986790eae0dfc3ff87a3107222144da9253088e1a7aa34c75f0e39519e3428233066204f49648cfd030e00eca0a47278e4e1892a32c663188934960238c5f04c63492a31c68508f94ec61dc93b128c3166c3a3545f8f3e16b2a2ed17303bd516e3b3849d0a6d516621e84552139515e091811d06ee478c106819b24e5515611f82aea8a746041575285a50a0c1aa28c21d07011f5e2fe86230fae0a829eec601251e4f74150544f89ba107c84c544d921e24d44af86271309512e97f80dea89304ec0c1479d90420aba08dc79d023548de82e8441209d036610e923701b132162bd8c850bdd510e327842a9f033e0483254338bf6493a485c90b121e008aa18cc7d058150be1ae82c0a85314fc2a485eea843137432f91aea8330a24157541580b601e2a04c5cd07a94fe62e185eea7c716ac2d480bca7bb20b43ef45838b060a7a927c75b249e0df28ddd1bb05814f662c985b0a78315d42a485c30d7a16ba57ec75915f94e6622b84451ce94d9e08080ff1fd94a761fe90fa943b0c5c1858a1ca5231d643a78b569a5b134c696526183b24f0292cc5d527f1494610b93d8a4471b6c94852018c0249628cac68b26cd448e3489260a233167c8ca4d3d8b9234f23dac5150f69444e1b791229e470ddc94e49719e4625c283cc6130c0e0aea7cbc31715692c6e58d8f97169d2c6e185831916353e5e1898b049f23051c2504c6d98da4b1a790cf2106260c645814f2196260c2c5a24cc188023302314c62928312b8657091132231237e79088df169d3c8618c831d14493c661498f209cfb415473e83e320f128f6133826d1e31268e7cb82631e91267e7c8902f04c63d0a46fc3171479236e46d89a311bd236e90088db091a267a900c4950912235a791c48f282938e62c785790b61282e24184911415386e70d829305223c8a70dce39051e386a7efcf791fbe3a2a871d3a7082118562c78614a1b3432c7768451086e3bd27ebc1610f4f1e9c1bd4fcb80b250a27d8c099098206aa024c0f700913e1e2238e569f0342742228f069d533aa4a108ea69d53110c22d8e9c9c7741941318fa092df2634618896e809318bc0244e319c763f5a650cca10efd36566ff9338986b1d6461a92929a8b50cc6ca45998b32095a43dc87b278529862418a4293fb1d6490086228093494402489fd14c21cdc397866b21c65002650cf2105223862530c0490b6a488a4fec35f0e870aec30984108093494407a80d70e7a27f45308ca10cd60cb41b1835905c63aa411884fb28120aec6a282990c22184c0638e310e8614ac71785b10abe150c2bc9399009250ba754c0f524a23284196866b05c629844fe84d1061250246a28da11c630c246ff90d90d8238ea650c35f14c235141b18ca09bff4f746a54ca18b6a17e49f18acd15662b2c52c85a51941368655988a3159129861af925113fa03d46d0866b065e0d8c1ac82e31f0e168c2c786c12812351407c80e90b623ec42a185792886298427d939927f529862fc8a609b4316d47c347439982004c3a14d9f9ab2099c6a44d45854e0aea554cd451e8e2aa46c44d459a8a2aa412f8d989a8b37041308f94955309ac1328f1c8eff3d1c728828d1f95012601491350f7e1f1c875880f00921dfc6a28cf51552367a3bfcd5519ea3682024c2611c623aa40248dff02a21dfa718ce3119ea3e02793c2931e4d500e6f58d9304c6360a9f1c0f51a9650249ee5207842a046490353dda80a50c414894349f0f4944a0493389d5309844458ea908a63e1a86cd0d91a974f8c6a550d9a1b20a441498e9308a63cb286ccf2721b2114c7144f2784c2500a718ce3104c2388271dce3b1e4e0a447104a619c3a51249ee8ae714c2283aa24ca0309222ae2a21c5392892510c75284531ef9512671a82611c4d510e130828d1f09))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c107806e90533fbc659824b0e661e7c082820d105220ac095939516ee00249d19489172520ae1258cb32216059c6d482651fc920a623b88330d0a4e54a3d83d88e671e7c9d89185273e051410646ed80020fbc1258cb307e23fc41f48feb0dda12d425d8fed0e6616cc8818ff521fe10e47f747338c560ff420846ef8a96150c2d646ed87e20fbc0008b8f1fe118de32a873283c70fbc0008ff3049632cc1f88ff107d23fac11f859503c63fb425a873325d2150c32a86510c6e14bc2d691170a05078e1f7800103c63fca2ddc4bb2811162e25e81c50a09078e00083ef07d23fac1f88ff11966092c2c58da90b2a16cc86e83ef000217541778f3108723fbc0f1826b1fc916ce31d85b48b1716542c585b30a8231ca2d9c059007648fc6238079018e442a2c5c03b00b230948fc807b231216ca2c4c0f707f318ec20a43cf8b2a437219ccbbb07f6436c004800b183e0ef2000c001001a439a000c3f906720fa41f8858906724d241d290e700020f3c7fd45898b12162c1b393491fed162e9a48ffe8b1316241b3826f1e6d16261378f3287f3150c1d243cf84de3cd219cc3e907e20ce21c6c64f06cf12d42184339874a4ae487385411b5e36ac005800119ca36b2177c5770af23fd213dc6872209093627588a2847b487c06e40898422028c944404d861a4a82001cc5f0006092c023804d007a09845f0404d9a4a000c870824a80070e7411e800305d20cda001cc5f000634a499b8ca3051a15cc01b91350f8e1e343df90ef21d6020c11e824d196a0e34023823905d230cc07f877300a6013413d85bf07c645c44408089088a0f3c9998339053a0fe441492c084f71c5c2bd8d050b8a17d211ecd2b000634a41b9837108aa348438d845b047a30ca126d3471a220b7c2218d2a8007093404f839d00060cda126cc1118be082601983ef0ad62fb2001c00305d234aa001c56b071a011c11c8bb506e60d9c1bb84431a224d1c65a864318be00dc0018ca318f64cec6828c110b760f840429121052648a43df87c70dda1bbc87788550f1a0f342c6858b0b1202ac0618bea8007317c01b845b1866110c6889347196a190c2b5838d008e08e42de828f226a1efc87587e310aa08245fd8003049a09ea104c047040a08240fb81ff05de0b8c66544b38ca60b521fbc0a7192507961e286d5032e3464259883f03ca20ac1fb4727855244da0cac34105a9038e01d819481bb03740f280e28d431d4c3ff8801110a21d439386a099a707dc102818499a31d440c984e51925330e26a83c50967149c95684b29973029c2f082969963095c12a85491a6d329e31a85f2991f034c32a914a98cb0a0c049939a98ab0c648f84c51a4ca0382625c31f224530ee33586c8986f0c9c615c6870d95308ea13926891ab4f4c5e848d391aa234c0114c1384324ada5d2c7510eae2e925f4c395113e093a5f3c10329212f2639e8fcb06092f0e2e283da97274a2c1064b018aaa151c2fa4a9d8cbe40ca549c5730ace4042548c437089e39ea4dfc031226a4cbc0544901a01a40842228eca91fb153c2a385ae913f154c2a285ec911315242a085ac910f0904a2a487f99c2446489147c586ee1dac304874685b70dd409f927b058f1a1c18142c59c363f3c7aa828d1cbd093e2958812849722246288047189631441bb83710062092c890913519de4d0c163424b8f8a32c412580ff110e30aa125c7bf18a200c45808375049e24041bb8a91008e08e41258772849f1f1465882db18a2011c1bb82c505de330c17182e518560cdc6798035160221dc3df824f049223f2127c0470472093c3b947c597d20dd41b9934519be314443f843b19c50b6e023837306ee227c16d83370f8a2a4a16dc89f008e0dcc1bb8a93008e1f1416d8cb105de0b8c661489f86e60dd454e88898f8a221c19b47c598a2027c14987c5266e33ba443cc51008e0b8c62a48418d6a48523f3c5831df6416422290908b074de4228843b20a115c610c821d137d0f76190924287830c8489143918122449a080c10118c9069e28d851d034d040664683dd0c7614740808be70a2e334a080cc13078234e42c18d0707ba040467485790a32147488783d682032e4c65380830ae200c408083910fce0fbc5e18d348fcf4afc44343918a3a0f7428b83908b070f0469c8571182604041ee8261191e16542c18ce907c6221c39cc8110f9222222c1c57921b90e4606b873882030e445f38101078309841358583191e33442ca863b22550e4608083c10722160a1e0c5170a3a0f0460980ef0e7318ec20c43c1820215dc149828d1a6a329c38b8631187504060808ca7051e0a345e441019a722e4c6838c370e72304c14980851a6a0404a56439184c60a7a080c5c7006a04045c98d07072252bc11b82070a361cfc28e8d17191e0f0444f82a300a233ec19f884100261f9c12a80070606012c2298be71846348a420c335067e0b3465c47399a7230dca5887391a2e210464747398e72081c39f85490a82345c64782a3247e095c5f3830308a609bc691829f0d82471a68bc26304c20a7c98e8be68e731ce42238d16a96334e461b94ad88b633a261bd4b1053e30dc2ba85c70c6617c261bcc371a6a0a4ca5654b1986e168c1d694ad9826023c0eb80f525852f266098bc91a69305e2ba86330bdd040608080ff29590f7614f826d04de) (ReplayFast.packedGroup 6 0x25a23cdc4fb11dd149e29382b112d9149e4b6879b0a4e0acc1af84d106ba311c47888fb11f217ec471874d190221c443e835119f623aa601c35d12d922be17a825a8a4f25b43cd88af0a4d25a61cb839b093211e2293c90f0566149a462c3990736257c90d89788a4f149c050821109a2311c1cc839b118a266406180df0f261eac8fd9211032625a490d89a8918b149c050821109a2311c1a888c51336300c4b548c5814208443a685db249a33cc4b048af92da22bc3cd48c3a86a09bca2048af856622bc62384169177255c5e889a0915f06b42938c47003e004415980b509f615142a9839507320e6c2f888af1236248448b83c5014622ea457c4fb072a0e641cd80a1115e26a44cc898f078a22ee1278ca2915f028427d821109a222bc2ee898b130e064c0619246915f0e541cd8e5f0a5618da293cc470a8a007c2a98011073222f429388c10566230c4578d05115602cc46284fb117617c473788be918b22bc46185450aa623142f785db11760e541cc839b17d2029c683c6371cbd34162fd850109fa22ec4629161117d149e29382b31185149e1ae88ab042a13443ac852710921eac43e88af1a0a22dc1cd8399243622fc94c83551189341626892cb014e22ea67dc5db262526ce2d28afc8f3722e44b6835d0f3526c667d89b10eb226ca67dc7530eaa26b230ec5fb0c391e6e4b6801f002202cc159835f113e1e6a477c399073606ba3cdcc47072a0e64409898711de030c159898f0bf6245c3cd835f132133ce06185fb0f3533be27b84e911ed33a609e847899c7028c9084cdf8d0a4da265ac4fd105d32ce116945a995f1a1424b93689947399c73484371ca9317e00c801100f1311e30983970732034c2034c41872a0e6c6124c37a12a111477f4c33872e0e643038406984b423482a8443214920be0cf882e935713cc26d89aa982b034c87a4c11864e1a1c1ba83030602081c0a193b50e8d2fee343830123ca4e3a5f6c6d11a2a1d2c32f883b27092fae8269239212d2f8693594809797088c96d4bbb9a8646925dac22326c12ea62bd85f0972704f424d8c40971f102469d4b298b361a449af482b864a470a414c19109de029c8bd4819842a13648e7481789e2085491e48158b361a149af47d18b82170c3a347b58cda16023c5cf4f1ec2111474f478789222ea23c2c73d0e5e1b2a3c1c6630cd215723c0c769186d1dde1119457030d1dce805843920291cce770844b1db51bb63768efb089e3c22376c45108b642aa31bce81086e39e22b0ca911ce6110c74144258842439a1fec13d0d0a126c23d43f98b2a0bba1d9c21f26490bbe09d91c0853b272c0368a0484771a449784239896a4f4a0f1c22b289101be97284b527d60d9c23485510475009e025839321da1dcc212932880030fbc000806f03c608e407c9111004d0a6e98d89ca847300041f7806f0472078e0f18da8847300041f783e91fd6009c04c824b1966002c07b920883631a9424f402780020fbc0138f8900de098c798402780020fbc1f48feb01f63fa412383f11fe203f4037824b196608e42a4919318e60f64297863d07fe106c07c80f7041a42ec6d480270f9e06c412a827105e63f9211cc00107de08e487587bf0f0d08ee639820c804f205c2c2838f0ac20fc41f780011fe20fa47f580270096305499483f527ba43ec1eb8fbf096a08ec04187d11fda1094003423987de00040d8923f1b5200041f7806f03c709bc79841b180020fbc14c82a319ea3efa037c3ef00020fc47f883e91fd63fcc0f18ec100de3e242ca863b0b6215041778f31052621dc3df90eb036233942238fec83630fa41f780011fd6004c04d91371f7e0a6467a40fd8b9a12ec1ed40fb87f651fa043c5ab28e501be00083ef07d23fac03783ff0dda03a420a406f80020fbc0f18ff307e23fc41f48feb00de0ff40438fbf0ba2026c0028ce5097618ec1258cb30b6a43fc88190ca810f0fbc0008ff30c760fbc00083f11fe2078c760802f07f23fa403783f501060fa47f580fb0522021a07dc0530b1a0e3c11c88150eed021e1fe9367096a4d9c07d824b1966021c20d852f01531954218408787ea014c2c6802f01ae102c68580a917961e22037c00107de0fe47f480530b1a0e3c11c81e31d8200bc65783f11fe20fa47f590fb1f7e0a4404185bd0c6e14ac7f786ed082a035c07b8da902a201bc3c0878521d643b404387730f1633d41d980fd01520a6c14e81b10f691bb600083ef0c763fca31bc00107de4d447f943f980020fbc7f9824b19660fc47f883e91fd60fec8c2801300c60f5c25e820d0a624d420f1c3ef00023fcc1f48feb03c63e2437687330b120fe47f483fb230a004c1eb4589812a0ffc1eb43f980020fbc1f88ff10dda0fa47f58f890e660fe404c8c7307ae15242a084090b610fe61f883ef00023fc4298824b196614ac7f783e91fd614bc39992e90c6e3fb422f80051f7e020c148882b281220a40d685891b52009c3c188190f1e02a406b83f89057014c2c683f5076e20643e4800107de1e1a399c00107de0fc47f8852b1fde14c429783e91fd612d425d84bd09f613f47f6873307ea0fec7f4858d00a6117c1db88190f921e1e8908f308e670fbc0008cb304963fb47f7811707d23fac87d834f0e663fa4029845f1052080c23c85891b52009c3c18b2914ee2de440c80a32706)) (q (ReplayFast.packedGroup 6 0x230c07b8744907f26344c38937131e18044d948259306155c2a285530a9a2494494891b0b4a52321f9c45f0aae15142a9854d12da0c6464991a707e625ba3d9c45f0aae15142a9854d056e25b43ab8c93234e26341f9c0a712490796044839b09fe23b20cbc08911de13441cd84ff0f36260c22f819711ee22ac3aa821f0a4a214c402835f18aa25b20cbc0890f36117c0cb885f1319065e4c181970eae26b20cbc35f12da022447784d112d2063c3cd898308be065c46083191861065e2ab85450aa615348238e1b124902264b981e51332065c1f98e7d082a311c479801f002206b405a8983072a0e6412785d5130224d445c875301110fce0cb89791332138c0d681e5072a0e641e28d19107e20943d983f30baa337a3d9c45f0a8a154c1ca8399013e317c2f8824e832f007c19a8021133206b40d5897909c6065c28881e50a2e0dac00c8409081e34441b882b304660354106812d117a346468d884311621ecc98748bd917a396449c4d11881225b44ba84e308be0f1468c88430f66477408b8c5f0a562482681c0c324e9330e2a2801f0aa60e5400883990be2345a4ccc36311d924fe10c93c292430e541cc839b208641c42228ee483cb260c0f28999134e24844c5875508be139c66188bf043e26a4294893b10a624fc2934cc3856e3b024ccc97b133226b61af896c9353087c1d980a5255d26662698eda927f2014a28485f86be3cc242ec45f23bd1b5620f92e683cb106c691885d0daa217c0f285fb0c0224fa0f2c9b108be07944d389a909ce4a4c42688752546248246bc397073619e433d88d68dab14544d8836b1306117c1cb839b131a263c688898b1a5a134c36a898913324a4a42fcd2310ba14544d8836b13060e5c1cd852710be26344c78d11131634b411084d30daa2624689899997a2211c681894a90bf149c691885d1362117c4cc81e5134e26a411093b71241079642f84d503c9217e1b589831176217a4ccc7250bf626b44d48221032e330a42ec9b106d6260c22f8997133226542878d2d09a61b544a785210cf6213c42e85fd12724ebc2934d2388be0e5c1cd8d230e7a50446954f31a3be25b276dc45f234d39be1cc839b099e1dec2634e67a12e417c22190b09cc70d6c4b34d37872a0e64409898c9a470e5c1cc86369a2f443440948bb872e0e6c33c867b11752676289851113390da61b4836f1a452fa622f839507322fa469b4ce98a8a154c1ca83990bea337e9bb824f11e5253e1cb839b129e2f444c948f388be317a46bc99d17a22552435d3d51091117e66f88f30902117c43588d71a2e25ea4d2c7670a6d23ce241897691af33a44bb486b88be12042ab85450aa615344358e6711ae26844799303134923ce73388f30aa615342a2855711ae117c010839500220e6c0958119216e3b6c21a8ed699d312144c1445f88be07749bb845e934b124c4d2493d89a246c23b9c773089e10dc81248dd83f6061a435c51f0aae15142a9854d11ba124446b46378192101a255c75125fd117e22f84ab12f517b62fd85fd132e311c49e44ab890633a222fc97319d212ac435845f1cc639bc4c08f310bb2261222fcce9095621ac240839b0bda3cc444f845f07c618da798c79b12f20f1445c8e7d881625d22f6cce9095621ac2a285531e661c6c2f64e6f872a0e5c1cc839b1cf9398e1f783e11cc5117e1ca83970736414422f903c90d7103c45c44ab99d2399c0a58e6f09561204476897510d6102479a898499c710242f644ab99d2028c73181ad095612041ca839b12f2142c20f8f311cae1c541f08636895712ac3cd8cb511da028c73180a3042213446714e6f99d2134473784ab0f3632d447682110146398c671c8c5130a1b4c6718f311eaa1ec432e83e1112e1bea737cce912f20f1473180a5121d399e24388d09cc70e5c1cc839b1cc6117c7334ce992ee337e2408cdf1cde120467488d09eab0e541cd8f311cae0ba421d8e0491bb120c24388dc9e6f399c1f7863520e93cd644f8481072a0e6c46889810bb204943f34f33872e0e641cd907508be41aa798c39507362a4472b84391cc13b068d8896c9033064c40c4e7da07e117c81d48d38042006400f801111a539be24989829cd33d247e6828d1ca5396610880c101464a6a674c397073633a23f8c7f125f9386e0508c929bc30ad403c4dd384021d1a6d7c5611cb136b61498e4a9b5718d41604da98d0e0c026a1c0f7233934e615a91e098bf118407b8c5f08c134561ca83991a2a416a69bc89f0ab74b8c2ad904107d23962694ce7d1a5241041f38e58978f007c0088bc68ab70f842ad4d3587c639fa695c0f708c134a61ef83ed1cd1348e29389348ab70fbc73444618a8a1534230855b1a464374692cd251f5e09847b64d2584de09a478b4d239a4a500a230cd2308c234946f5826d1b05218e4318cf49a4b15142a690dc88c30e5c6e9839b17a225dc6f084611b760c7c190832312da23448d589829a470e5c1cd8bd112ee348c692831f06420c8c4b688d113060864a354d259a4615142a68f4104de43748144d238a8a1534135827121ba3db2690c27b11a1345e3b3925e9a2b3a0c1f1907e9a2317f42fd8937188e261a685c7350e561b1a682c75f27bd33ce1ca839b1dda416c651cefd088a424a640c5fd276d25a61cc839b293123e624090d891e3087c06f4871827a) (q (ReplayFast.packedGroup 6 0x117c1cc83cb2109065e0448197067a0f14462433d851610244ba41e58112134426d84f503ca23bc4b2835b11e9065e0cb81bb89a216dc47781e4832f02241cc839b032e486c4b3833d07360e6490d808909fe23ac10a8969031e260c3aa845f0a4221243d5839b0732486c4758905014e06ea19ec98301120e6c1cc81972436155c2a283970ce239bc4b587350cbe504419e419792f60a2c0cb840d073e140c2a2801f0aa60e5400883990bea02dc409439f86b20a2c2068c470112260c22f88b7126226a448241978112105c20f8961132a0e7c0cb44af8cf60c3c34f419793061d5422f85570a8a0e5425786711336197c368819720c112be044835912c1107e1e2841e873f0e7c282441f8112231220bc9a7078a265a1cfc35b0a050a2e4c0808908be0e541cc839b051613441cf8417083e156c12785010a0a486c25785dd120914061cf80890a0217741ad89048a030e7c20f8417051613441cc839508be156c12780890a0230d4731450187320e5422f855b049e260c2f685a523fd107e1cf828b09a2022422f85d518be14ac257850506b6259c61a85fd0bf6107a257c45f072e0e641cd921b12d2259c0fe8c350bf217ec2038960882f0e7c1458089082d107e20f8960882f027c268801f002203d405a850106b6259c20b88b7190e107e6238930873f0a2c4c185570a8a0e541cc839b0ce2227c1cf865f0bb20e84833909f088a3c241d8c0f5178d0e7e2ab85450ce20a2c044845f07320e6c4b5921b0a061e6c285428b9306155c2a2828b0ce2227c0f2839f0762177449741e58f6613cc0f288fa851715142a985f105150db68628e4c85170a2c1ca839910260d6c9bb428b91de02244b284db095e0a2c1ca8399073641c482683e1212d0a2e04488ef12ca136c4c18753083e16fc1b6867b051617741f9428b87320a2c84144af8a8a154c2f8428b8a2212bc1e28961188e0a2c49845bf872e0e6c4b18bd1128516de27384db134d0fce1ac890487630e541cd8e66873f197c9df436ba0ba39741f39044862b064c27183f6851717f42db41e187320e7c845419789da0f844359354811307841f985570a8a022433883351306008400c801f0aa60e2c1ca854d072e0e641cd865f09e6065c16a83150762149c145825d06d6260c1f981e109e6065c18a83b112da02241ae850c8763210c45d874b08be210c9ae8957112a0c3ca5043a19a7e39c482483e91cc10e7e2a285530be90cf622f8c410762143218ac1e107e613cc4c1865f0aae1514044867108be33a418a83b118810c564c1808907e607840cb8ce9196a0cd4010855705aa13cc32f85450ce2006400f855307160e542a6839707320e6c19e83150a4e0a2c12e852b06d7421484c906120da40047ee8fb70c92040c1cf83a10b1a16fc8b1433d89e6197c33c86750cee19ec46b88a50a560daa18ac4f30cbe1d2c22f837926ba2254442937b061e232c4aa8871062a25420cbc197067a1bcc41788ec8de7117c379852b18bd1bce1cb839b17a207841f984f31306197c3a5808908be14341ae896d10864d744d08895110a0c6497543b188be34540ec8cf2867b0e5c1cd8bd105da07841f984f31306197c2ab8545011219c422f8395067a19e433a867711ae22a41b58503076214ac82d43b188be0e641d883cb8a5641fa1d8c45f0a8a154c1e283e1129e338c5fc436b87160e541cb8399210a418483683c507960e7c43683b0867b07841f984f31306197c2ab8545011219c42a9839507320cf4842906107c217d4858433d872e0e6c5e883f3130607842ab8545011219c42858503067a07745f4433d933a13cc3a586d306d6102419e89950de6216c300893b0a4e0ad445f821d06321bda379c65f0e964e1a19ec4f30cbe1d2c18a89931a3220ec41f431589e61b4c1ca83990736107ca54905320ee20ec1f0888f0de507864c183f30aae1514044867108be0e5c1cd81e1067a32d44c5865f062a2f444c4944f083e14ac849431587e6078419e898308be32d44c5894b0cf620944c4887109ba1d2c469831526f6220c43e935c8def197c3a5845f06fe49dc3ff84dd110a235c9bd433d832e23b20f0c85f032e260c1f988f70cbe33bc3a586d3113239ac37b81e1067922660cb898307e623dc421852711ca09dc471485f93060fcc4c68c0310871b4c1108e6a907f223c9ae48258daa20dca54479b97d207642958cf283cb134441789aa832f06b42ab8545011219c44c18021072a00441cd87b303ca142c1f986d30f36262c0cb942117da04ac43889888f370fcc3698089035a079428587b30aae151433889830e960e541cc839b0cbe421484c90610dee0f8c22293c9112d0fce044898483cb02240f286d307e626420f2c1e501121ecc3cd43f387e607923d9c4f509ee26423cdc08913060fcc4c8874b0cbe1bdc44788990fde20146878527126e4bdc48b43f3835a022467441e5811239bc36781e4832f260c0cb898c83cb02240d68545003e154c00883f3016a17d404481ad0a1a260c1ca839903c90fce04481ad0a1a117c2a2855307e60adc2fa937712da477c69b43f3811206b42868983072a0e6444f937703cb34dc4098197842a39ac4c84089930602243cd8969031e23bc268819703ca1ecc66a8d2313620e6c27f93770a8a154c1ca83990be20fcc15891e1104a20fc0538bbb0706) (ReplayFast.packedGroup 6 0x523a2b8c2210ae11f1628b87c4914f1a04a3248a58eba4a4244fc08f25a1226600882990bda478a44ac5971979223e10a91ce9107029c99348718eaa251a436c31b2355178e32785e290d709aca15485f81ea217c1b1823f04822c0431d80f71b29217e1b1892d10be0adc483886189d246c242fc40f12450bc617887fe90bb151c2aa804290a333342068918908700cc999482b848608fc415483f91d2028445a4837916a240c466806d0f4920d614c9124905f099478b48258ab2090c2a38555047e153c11d882506420c8c46d4825848608fc11d85590a8e15542a791c31b52236a403c13d2915200606192fe8fe717eca1d47d59f2a40d41318f468f6f3e3c13190288f67086418b80768f4b09040f247a18ab2151c2aa854f156114e606185388f3708749e146fd8476129234fc243047e0c8c6d4467b8632169403b45ed92661a7c2f69483002e003c03c85590a8e155411f854f048218d431d867a8df7230ca1c8d468def38b470c82611a991bce0618bdc8bdb1a7c2f646e584be1dfa36ac3831ca11a7e15a80f50d3d1b462ee85d912591a7e2aa85470be2153c07b85b10ab2151c2aa823f0a9e090433dd3391bfe2ac22f6c5b7082916fe18b946c8b6f034c30988868b4320dc45045638cfe20922abc4ef2361154e10b806d02b115363a68cfa867b06a419e45458c1a0aba29cc75725fd149e10d84910a51148637e871f0df50a5614a87d50fe5144623288208a1f173c624450185460aea27fc6a50d621d1a267cb87274a29ea230cb292485117e22b8445204510d63048bc8882f1cf439786c287e71a0c2d043cb9dda432c47c8ca2878f00f403c43b58ea2318c1be439b84d23c521ccc0110dc21b94a434397889e10e482643958896112421a90528717137c27b84eb17590da610a82130422276219ec24304821b9c1a7428b899e132436d850c832f004410180cd01a2062c0718186811312a467040778eb63272034cc751aed0046034897b11e6004430b852b198625ca034c28b0a4e25b4008835f07e5008607b82c0803f1d6498440119302004419e801f00ee02244a488b9081a0ad44ba8935018a180412482a10fb6450c3f587fb25f221444bb8caf12f5007e4b682b71171004619e8011129100661fe91528023117c008801901ae01e4230801f067a153412d8077011201a46c78249126a149c1e5802080d3117c008801901ae01e423080890d720084196896c8043117c008801901ae01e42308077011200841ca839b032e08744bd8caf093a0da44bb8b0d02c219fca1187a1025620d465a86d512f1007e00f8019067a153412d838b00d226021c5c32f011101a6033835a804f139c451401f80ce0cf420b8027130200642a6825b056a01dc010801f0aa600444a489350492242c1438d771e1a18cca124027882e117c033846100320cf42a6825b01120e5c35c86c1130223444a482b500d601a449a8249004e3e8c1378f10804f260415a8935081a25d44b9833d129209244538395004e0e647cf856307150e6619e894904920e6c2b7838b08863eaa1c5c24900ee022434a85850b4e218466690ed0fb6409c1da402781121a541c5839507320e6c7d48fad1f763e841e383c90b0a15942d38861004e215220bc50111a10cf6044832306790ff63cb880106f50cf64c0833d07fa105c044850f03c24784623839707362f444688977026613fa287c12d040630cc46884ff843213fc280c06d117113fe03b845f02c21e943cb897522a622e220bc0890d0e1d941fe88f3082e18ec36244178022006403d80890d6a0ad48f08d76867b02244b687690a4e1a1c2a68417271e0cf431d82df0d890cf68f085450a9a0cf220fd3f71b81105e6a183fd8112117c00c801104f626041fe84611a7201e21fec089093a25ec20b8089065209ec09d83fd279a21744764417811209ec8f08019002237821fec52723c10b8624e82e0876319fc36a428b88be43da0cbc8b9043a117c3ae8529051621344ba8797188e201c49a407780ee0ec40cb83698112117c00c801111a201e424e8460832f0ec403b8089003200441cd88d1117201e41b4897b07fa087c2878977082e149c4b691e1126a09ec4a4813506be0d741a8898511da243c4af84e90322065a20bc07711a2117c184830b129204ec9e691df11d90ec61d889490616149c4b682b706be26041f9c35128990ec603b8309011215142a6868707621d9c468840f093a16c436543b18762117c87b897a876301dc044852723c2348203bc30900ee0c5c188896d129215142a68379056e16c41d843cb8d6a35da1d8c0890d0e1534293896d0ed21b1416f938e873f1d7c9f0428b8186339a03bc28b057a478400c8011029601dc184835b8c7635da19ec5b11aed0a2e18b852683cb352c29c41e18d0e0c120ddc74f0a49065e06087b723f502264b981e5037607940cb80891306155c2a2839507320e6c145867106b6140c286921b12d6197c0f09077209239c422281d91dd50a2e044828b032e0cf41ad83f3072a0e641cd839f207e41242238ed507623954053835906c623aa1cfc39907360e7c83b845b1dc60ec479b439f872a0e6422184451dd60ec431a83a086b70e541cc839b208641c42219084867b065c38c82e9124107960f2808906b2257a0f2c1e5032e260c2ab85450ce20cf432f8984867b)))) (q (q (ReplayFast.packedGroup 6 0x240a491c48916f1248607a82bc923f05440a98bce923b091c63582691781244e3638ae492071b0425148ff920623fc28b8b5e91ff240c28c88ff06c6244a48dc0ed123300e46348078922f120c2488a38922713a42698b9a89b3136454384d71505136626c84f1173523fe481851911fe243e27584d3150524162a885430be1240e652851d0a32240c1ea85170c6a308448249038c6a240a485c00918d1241e57a84ed15f5240e4818905120e242c68683df19e1242e1f583e519b9241e2a090cc920b241460c83e71a1924161f883e5181d240e28c851d229229244818cf107e2302a481c3eb07da306247fc5170a3232a454284db151523f687383a5001244ca47dc6130a3a0ddc64748f784da09ac937460f8e7a1cbc307860b11eb23a436348b7990622da479c2e5294919fe33f92e691df3a3c1468fe291db0d7415d48eb89da228a474c66d0cca01ea473d11919c12396050928291c31a1436348db85223df242cc5d928751396272885891af1eac8fd48d384ee4ee497b48c99aaa14ac6ab48c7826a0612462c5750bdd22fe5058a0d090e2b7a45ac063197522ce0519128915b028432b489d81361744143482788120b02390c0df0e42209c3c848938812102c16040d181a2008a436c3212565217e10f8e6a90b71d442f0928c90b3064c8fa92132449214639e872f0d891dde24190f68b4316542d845978b2e51821d8c5a10761004600887768f0700443c140878022021a071c01101c51b7e00886de834700440d1483f80224a9241bc01127c520c60089472904b0044a2b47e18022496a3d2c01127f91df600891ca8e5300449c846d180224c022fbc01124e5157600890168ab300448bf455580224aea2a7c0112389151e00888928a2700448ab433d802217da05ec0110179090e00890d0826b004486740238022008a03dc0110ab900769c0837c802f0fa41f78f98801f01ec03485ed0532005c11f800f04860cf415c88ad070600744958135118e01d4188886c803b01a419e88ad0bda0a6415c835d11c2007400780b30706090c03d823f062638b40518912826b01a419e88ad0bda0a6415c835d11c208441a8890303220d7c49680c1070e0e0c1c482bd04860dbc372891d0a2604d43be87b9108e1f7444e891908121e9219ec24300f601a42f6836f0ab2151c2aa854f01ae0cf448186d106120c44189830b119224ac483822906ba0d7c1c482b711c224b449386d30bfa1d34372891d0a2619fc42d8729108e1f84666891908161e9696789228dcb1a145c9849b05d21b1a368c6e5056e01a41af892700f620fc11f83831f2a1b4448946e580d201ec2f682990576241c42f88e104260dec3fd914310a10cf62f6835706b20cf41a888e1125a247c48382131a1e139466888310326200c3fd87b10ff2450c0dc922d199a00bc42c424380d208fc12188ff0476247403d85ed0532005c00787a50dca1a7c495831d104a20dc15c88ad00ea0e0c436c06d1b1d20de034831d091a217c15b88e1120e083ca35482580d224ac03d85ed053208fc49382bb11fa16941c18f928f4b15642a385550a9e23fc37288c880f720942f6824900d208fc03d87a51aed01ee00b800f00f61b9447f482b9d9e098c74a48258c76151c41b47a580d208fc12185ed049223fc11d891d0dca231c099829906120e0c19182bb0572241c4958825043221b433c826922b51b96121823f0642470a034c6e501ea17b414c87a507060aec3728069047e090442e882b049222f411f824111a2234a415c321065e0c242f6882b12b625143ab837d0ff6450c5c8840d12991e963d286e4907f151c2aa835f056e17ba415c5ed04ee250445f8357067a0d444738953118a2512372c0690bda0a6400e8241001e0ae41a8838306ba20ac05986e5049222cc4a088e704ee028470b825f1c6d1b9600e800f0bda0a6415c835d01660e0c1a8823f04821b9446b88b51e16385413b883e8dcb08fc12088bd047e090437288d1851e0a4c71547a590ba03dc3d248bd9c2a234478e47a581ea08fc55488db04821e9445e826511c73854468c2911e1520de2a785b080d301a42f68299106e4c7a412c40f104922fe4a0835912b920de00b800f18ea0d741c1835f06a2234403488d70bda090c2a3823f0a9e2aa441b82b70b5e36a445f824912b2176c4ae48bf8bda08fc1208f0d1e1609dc45f48378bda007411f8241001e02cc41b87a5117a09dc1328f0a91a301a446b85ed0532005c00788d1057201d41c188da91a301a446b85ed0532007400788d101da236c1c182bb10be02ea46dc23f04822aa414788db04c209aca1248db847e09046ce825f1b19234603488d711a203dc3d248d78bda0a642aa8633280e305a372c2410dca234e11f82411199234611f824104c23c9c466cf85051a38d2465d4051b4635e2034c5ed053201a41c182b901ea01a42f6829907060aec11f8241119637fc31a9338919717b414c83832641231610984e519a20a4441848c184323f5a45fc94106222332034c23f002e003c03448bd8482328245dc2e5292922e611d8332916f011c6338267189922d611f8241116a09b412f8e33051a3e0a45ac23f048222c41468f7f04c63f22458ce2d04c6393a0ffc1ff1ba50e5e225839690d71da4608474590d61d12455c75d27ad0656088819483c70c940f148a98272) (ReplayFast.packedGroup 6 0xefa632c96904a9318e11281de98c31c2436d94091025300e3848c0298bf0c8c47486c498bb01241b24ad180162b4262ac1c91025314e3438323073d313e3af8930960300245804c4989024eca623c90304b5310617a87309867115c4af4c2992be116c8d746e18dc201ea610c4a9290a128260ec21b136d306e3c1885098330a245edc54917b52ac65588d7302a637b2608c44508b639ea607c655181b24948c54c0b9c0a384c2218e0898071c4c3984bffa77a3ba25fcce051c220f847034bf797ee115c22c901497ef403c22d903297e311547664bef88b6116482a444d88a2114c226906097db165c1de468b8d1e1a2c03d4be9853217b41bb827f068a04d410644cd834613325f1c5cd0e612f7e249937a97bb1bb482c4bdb8aa21a4a5e9c7530eaa2e0a359c6a70d661cc25e7c45b08b2417a5e5c01b02912f2679d8f4308ae3a525e3c46f094d2f061a2809719fd2ef61a2820c8417082c5a04bb98e0e1c443984baf8d5a1afc3984bad86ee04d44c2447580c611d25d3c3fb228d17d62fa86d700f52e6e41886c49727029c05289c2969305a40b9820c961b1a1c3624b018a7e096a457c59d115d27e64fc85ee9563055c0a78efa951b40ac768844d20612a0e1458504949f40e481884591da1090e12d883f04860832524c7350e561b1251cc0411a81282e111883293f320c428949c78afa17c24d9c46d077505ee0bd89b182d608324d6c16d02fa08324d5c941016d26a641f820c934f03c4072820c934304d4897499d9392271c18789d093370dcc1ac83470ee21e7a4ccc099012a24ba4cbc62d2725265626181fe93270d34144439986e60e6439841f9810a07e24c8c3310ed21b1a4c7cf291c460a447ba498d959a2b142448ac8931713c426b8a78834306940d0802292f71c741b2447588ea4ad20e0c03f02ca05c44a0897b016a0704489498983ea498a4c3c3750276083244cc11f024e22624c2c229018e08324c1c3d10dc6526c203498186424f324bdc00f128200fc2fb80b492f31d8c27d853692ef4ae48f7818492eb1cc40278cc092e713dc2b345218cbe13dc290496f845a04f49ed496d91320aba4b5c2a3113925a6030805d0419259e31d80f7237525961a5820c92c7448c217410186ee0dd4080804692c31a1424d86c692bf257c4b08ef508aa3b5a4b0c43d087e3b824afceef1e05257626c8c3092b7025c10649598d0e45024abc6d3236d25564a98acb158217645674953975e2d842f08b8a92a30f641eb85cd0995151e2ba854727f1253e2bd87170c66305c9fc938d1036222245ac8b5129e055c0a88e94929f35ec0a98d5e916b4ffc6c1404f809e22d22cbc04f0b2d13fe02784fe8fa3013c3e840a9809e02a24a6c04f1795004602780109297013c87f417f809e05fa4a4c04f18c912ce02784b280df013c03742db809e0b6a4a3c04f27d5251602794789287013ca2f4825809e20924a0c04f2741195602786548c97013c325493b809e4ec249cc04f217124d602792089267013c9e04931809e5222497c04f221524b60278c988f3f013c3cf492b809e37d2322c04f0c891eee02787ba8ca7013c329455d809e1572492c04f25c915560278554923b013c7914913809e459236cc04f0db1240e027919291ff013c69346bd809e1af2289c04f0a25206e02791028e8f013c40d473f809e4402082c04f02091cc60278746841b013c10645678e964d6228ec1910da64b1228dc223198e061a219c04f0caa10ca28cc04f116a0ef226cca8d09b1145e3b3849729250eb607b8924853f052c8fe420784924f72100c351050907e689080312681013e5f8804e834f152c2a185b082032c3c1248af4809f23fc0808cad034e013c18482070e62145c28d81f90e7e08040c586c71255080628b851d04024d445d34201809e0c2464a41a7809e09ac47f8101040230745a481a718c2013c184820703f2062c39885170a361cfc4894201834e31840278309040e07e40c58935087631720d3c04f0612081c0fc81a7022e060c52741a7834e30744988201053e1ad499a8c6f0886314a0d3c5170e7e0eb414f81a70a32307460d94108a33013c1848c78875b013c18482070a2e146c0fc82010306128a100c5a3022e0eb428c8bfe809f159c100892d125e0a7c6468bff075a24740274567925a08042b391c90d8224ca2b3cc8d125a08045dc803112062f4c497829f1492159c5ed893917de448414987bf0f8e1f0c877878d10ce186249cc8ff13f20402481c939191a2ee44968201177a0eb40bc89029273116c2228bf7181a2f7a28cc8ff0202145c28c8caa925b24b45f18c610a2e14741379351053d0b3632482cc926f0e0c199493198ba306c60e492d8402145c28d8971065e247ea078483092228ba105cb3d0916288a100c1f9040e24c408b8183179e313c105851b0402293c665892d123e30344998a2f1992069c68049358e62145c28d873f181a244a498cc4f179e082c10385170a3607e41008c291262332c24f8c291836332449986b5266a335c2218cc4926709bc14f493191fe040410387310a2e146c0fc873f0902062c5728b490d8d24b610582070e62145c28d81f904021cfc363892c8c831904406492f8a2e146c360849e925b2b94665492b95ca2f8a494c7e317cd249e004825a895b12b45bf492582ea01f2481c5170a36)) (q (ReplayFast.packedGroup 6 0xd941b98ca107ba08323f6c1a50eca0c2415b8069044a103c07a862f0fda1ab48f783a51a5a2e5c0ff47ed8c7603d4207840d034a1d9415b82b500d224ec45d87ec92771a1c9ab86c28fdb0c2456782e306ae1fb46d084d109ae13b4631819f15a506963b280690f420adc15a86351a860d94172832306e60e642c081a50d5a1034074862f01f22ebc3708349127631941f941a580d21e8415b8d4306ca0e641728765056a103ca4a86c3081a03d439a8d29113a339c65081a507ad34a645f850d1a5234fa6a1c63500d20adc112840d081e03d469f8c5506120b8c6964c55a28e315269fca071a732b6455a92d915a934de6d28ab29a5b077c695c4d11b410e663b2862d0d560e6256fc4bb0a051fb654c8adb0c021fb2557caeb141a2ba49888a5e91cf239c11d41d395722af450181d3157d1fb65758ab915322b7c5528aaf0ea209243f64cef99de288c18c8a349a4f3e341348db28dd312ec37447799b7a40bc1378f428b4f1d3c8ea45658aca1de42d34b9786920d940cf9166950b243c5cb84df1509243e273890e9a47192c33840698c6a01a226ccb5b09b22d8a690c0371c31346e7e48e4f051a3d1268bcf8d1e76098c8084d1584ce09b47874d1384be3eea458c8b11c3134467e18e45051a3cea26cc48916bd133e26c84ce919b3aec7f084591fb10d3e4668f1c859f0d94167834e9a1b0a3c1498e3e9a0304149b64cfb838e0d041b24cf39e2635fa038c0710da206860d08364996b14fc2a586708f4b32d43d24be7a3662f9a678cce70a0d33be18e83171689339e1b282d71929338e09a8023020a061a585cb3926d60c2c13d8b0a948f1dfc0f2826b04ca238c55449459bda09ac7b748c39a9a35ec1498dc084970a4c809406981ea230c31d8069049603dc0f2832310ae1dfa461c24b00d21d9415a862f18f224c2125c0f504950cde1e28206849701a43b2840f081a092c15a80f70c760adc31781e5066e12046ca825704aa19842a4801310ae091c34183d919aa011c3988bbb04de3f7c2f08c610201215e138826b1fbe1d0671282911e550cde125863b01ee0ad40348765066e0b943b286c30d06095c6ca4337a2f23372125c0690eca103c20690fb056a03dc31d82b70c5e03e43a0848104960c243568cd518f21cc41b98857148e4ce45dd82e305260cda3a0c0f9056e18ec07b82b500d21d94207824b128a230c3a089b385ca1b0a4a2c309148e19841ab933906b233a42f08b87168e466c54048c3881e01a43b2840d21f60ad407b863b01f2092c15b82e50eca092c19786c3292a1a0c12b894506b20d5c6748bbb26720a4c4619438928b0a0c5e589489277013c4d9820c87bb2f2c143854121b60024006814887830dcc19f881b0d7a0baa080cb8721ee2d1a034c0f90c7a18bc15b863b01d203dc15a80f5081e103403483750202338c4a2947f078224ec1ee494581ee03d4206840f056a03a431d82b70c5e18f407c80690202338c4c38ce7093e130e09d83750d222f444a287310226130a673ce311b2a51fc670897099c7338c2548e3099c73124a3f8d9492771cd449d4cdf86ea465424f869122461cc4a3f84c28203040446fc8df06ea31e41a28c8c990f08eca3f8ce092cb2b94624947f0475237e1ba82851292173c643410186ea04044c3813b22de25244b2849e820343ec08088df148d25961ba896491bf4c342538ae50d1a237c47b8cc59eda09c46c148c79bda429c1378f6e820343ec1ba8101118e25960a38965223d231e2538ae50ab6237c3464101850a0a0c2a48013226e35da034c0f90c7a0adc31d80f7056a03d4207840d0202331403486611b2901a619982e300d23654022824728fe095c12a859d008e152c4818013002a25a4463849f098707ec23f84c30861331607a8cab9e421dfa491c4b305d51dfe3bf892305223c62491ce19051e38da346d02b1b5a3d02080c0f90c7a18bc15b863b01d203dc15a80f5081e1034080424b9aee22dc66e865b069a3192080d0fb19be0ccc080824b12461a341b98a47850a291c141468d98f21a3439849238a7e1524662468d9956338a125c5510a863312080c33305c60c24346810110ae092c19b8cd326720fbc2408da516711a3617282e318f21cc467385490d1a0a14664835906ae05fc674890312464ce2674cb5f16ca29cc2788c2c924717842ad8b8d12462e1a616cc2d16bd339e63c873119c60d14419817f0d2619541e54ce3850a25242a8813d0d25337e63c8cdd9aee22dc4818256860f051c34882cf060d335e342814899ab2ce46d28b5e99a34e545e2468b8d164952665c1f50406033c0c58187007601e2664c0971d3124e68d09449127133169cb90da9987174c03d41f783ee08140c14ca199420d9265ec097051132662ba8c98997715d42f84cb5807e0622121c59512d2090a2b7c56f0ae649647be4caf889a3c0a656c091080d24e62ca89388e53049c3944cab868a20cc34949438aea457ca1487110e0e250a654c2cf06c91d1e39e872f0d8d1b861b987310e8e1b825decbbd1291329641886c2994726b47ce4ca185ae0d3a64ec7170af632663e885ee98f3173c63c4c958dce4662647c94101752f2e0098bca991b0834643c2f70e61320e70693991cb531e61a3828498eb19548c54c6f869e0d92635c769126125663b4895898d31da48f24c67809e) (q (ReplayFast.packedGroup 6 0x291a6c1cd830da209ac1368ed91bd5360e6c1827104ca3db478b8ed98aee1682023c0470aee1abc35193930b621cc42ca86ff15513b5e3b487810562069276ac87f04aa446412b814528f93b062fe92b09d331da474c4ebb8af24f62417c82f1b0517be51785750bde16c42c8c59117713aa6063924a9d331d941604e8f8c760b0215dc4ed18690ae615c80690575144e34385128e671ccc22645138ab2144a6cbc5511b2d39f65a285a51685323e64783be9ce32d1c5a084d7167d134e26984e9170139be754941c9cd7098c7de454d90fa1532544cf611d3e111c7b849fb9512121c4fd4e578a92465c2a245139cd6144a715ce2b1ead391e21c8e569c573d3c21c8f4c991f45a42cb4c3383aa07241064ae38e061e7a05dc0bb1796323a088c1d1038e0832086c10d02211c2e38585f292bf2b8c4af8459186530ae3b38c2a97ff1a1c361436da18a0db471583df1c8d2fe656685a515951f465fc8bff07d20fbc76a46ff8af61f4437f85ee9cd7094c1f94e6797c60f521b3cce50aa20d9a4cac995155d398e3af879e9cb7245c66a4e5997c60f6a2e4c5c90b9a1af44444d938ebe1b1264dd14d1936364a5f1c5c917c539562e485cd175d38fe3818ddc9c6b24c46234917922e2d7a246cac5140a12345664e2ba18a391264dd14d1936115c8574e238e4a49f270bc8311a09381e5178cba983f0fec60f8d3a99531d7c6524a9f926632ea530cf97140d1a3e347923e8473447c11c8bd0945f15242a085b0943b120c5174a1b8416287418b830b0906286a4b2c965153e0c445014a4d99520baa3c3c78714c229323c3c4870f0d381682b8ef908b642a26fac7371bd301246504ddd8e6a1cac3614dd395ae281c55a8d2f15a92f6e5ed87309b5b10f48494da38bfa48326cbc5430bdd36565b185a516c1364e832845920b91be6107811909ee1be2385c57b0e161f442f84d8f8a7e525a6c6c049177134d683d8d3520ad35463a8880090b7138442d46e5865e1b920cbc1f5032d2096111882497df08646a8498388a62fba257c757095d182e3058982930b0ddc4c24981827626022f5c4b50a820f6c00d8543086117a62f585e9001e01ea039c24700e535e607b840c9aa31214a354d4b8ea6480a57ec4ef15f9350e111945c995f126ca3349338b8224ca547ca8709ea13cc5474733889232ba226cd43089a1cca6a1d05520b6116476c4d3f9a7e3b1421d900a9853003c6144caf889e32ba69fc43708a23b2269bcb5509e62d2a619c4411866414a696c5491a57004c89b47e1a7161f8247ac3e120350446088820c810f16a43b2808711e934a63b286c4973f36cc1f78dc0969f2e7c6d28b4e9a4b1d4493c4cdfa552058a66ece2107d23d62661c48f168931368508f6b04de37a2614c54f198507e61f481f8979b13a45a84a2584362892553c4ed154d2efe5df8d5107c2356a5dfc3ef07c63772124caf904922c4a571d1af185247644af4a8789ce2a1a557c92501512a1e27484eb150d2a9e3a791cd26a92846177822912d2261489b4a0181320f5a058c0af0162008a4d8cabf09da2ad24b2c317061628024aecf9b159124ee1d7920091cf2b242478acc881f36945744129942613b45034121824204a4011440d9a4a500a1cccab3062e281215bc75706f90ad6093811f004501c656a90f7156901a6473863b0c7a03e431780e901ee103c2068071056e0ad403483991176240c1ba813b2892261c8c3810519bd240e46f83dc9177120489e898c873322ec24d839891cf18ec31e80f901ee103c03882b7056a01a4473877726ca0f72473c8bb11ce1a1c36282df1f220b1a473c8b71aee3374632825714921c0c1a49169033e0d9245dc64722f21a1c66e4047808e22ec132825f177d237e6cb8abd06162a9a45dc047179a098462647eda29e36ca3e0cf41205209bc6dd47778eee2af418b8a108eef0c6418e8a02834320fc0d046d184d6097c6c94603956643dc564439995662b243bb8ac481cf180c30288e910a101c603482b700e2103c07343738d22127a19bca5909d62b220d2c24704ae01ce023890280e301a415b840f00e208a407b830905c60cbc0394071881e01c418482b700d2103431a863b034a0ccc16b896507b9069618482e51c5e34ac58440e7861210ca038c309056e0ad403481a504520e641b2832106e601c4240816f081a103c0748d37066e2ef46734071856e01a43d081a507320d941b98071065e0b8c1148309081e01ce985898d07b901c611480e700e601c44d84399881e0c2415b8069073210ce24083dd9a6e2b221ccc1a504520e641ee80f7024a4c2a1eec1a5045201a43d082b7131a000c1ee80f506120b8c8b98d2c87bb08a407386d113610e6619781a4866f2b5454c8aa515b60cdc57141d38b2e319a0d2c309056e0ad403481a506660b5c1cc840d081e03a431780f90c7a259446f8ce703a625745574399856e069416b82e3066603dc1848399081e12a21ccc22506ea0adc15a8069081e239c572840d0c6a03d4074862f0c7a18ec69681c9033e0e6421984251a7e231c73983f121190e6662a8d3e834b0c2403482b70eca1fb41b2840f0c5e069435687c1099e36820d2c1a50fda03e431780e9081e01a43d082b706ca0e641b9832305ca1d9415a86c3292a1cd456783dd0352142c2198425117e34fc279908c87bb) (ReplayFast.packedGroup 6 0x257200ec5af1d8a114c80a4003803a0b3c00e86f70f0e02bc001894e815f19f442b80e5003a38c400e88570b2a1e1c37b8003015e19b42d840af847e2cdc05748898ed20e1c4ba868518cd215e00e86d18da2504a1dcc1d701710c1689183b9199e166c18247c186be17ca3c3c67d0dee16d23c0c61302a51bde31d867d803a0b3a332c685077d0c06180847505fd194e03480b88ab312ec8b442cf8f8207be662826d1bd5054e06982ae803b0074467410f9756367c13882651c65039615182b906a20a14696828281770a8c43f834081670d7c0f740b190ae1dfa032c06d13d10076058801d00ca191c34286871dd2286a058ceeb003a1d9403480650c8e45e43438d770682311c00480130c6a02dc3bf40658c76007646780bb016645e42ac80651aee00743c082c10a020ae4128866b001e0b7c16381fb027e0b3c05888570f9a318a00ec0b300ca15640a98d77017619ac8bc800f003a0d0486480e50d0a3bec77a94630d9650a40fd8061021e1da442b82c101620b7c63740e594360d7477180e483df0d441ae81ee8ab30ba405d4341854632c20f7c389070e07bc13ec013035625a205dc0b3017507be12d9169188d0656004827c816716d40f78943003a02cc2bb866b1db22aa40ca8737113e327c2d885db0b261e1ca318203055e24820caceeb001e19942bb855910350396241867c81673bac685874716a60bac4fd876906ba0d44498865309660394045800d016502be17587471a1616540ca80af149a017403082e7134e0d0467d865396aa1da432941ef83de19ac4a9804683df01944a181ef0dee0ab403246f7945e0b140f28a4704d6003c2ca88e9089e1bba156ceeb055a2aa437b88891afa113c6c5488984ca453c2278f1e8def097c13582931a911bbe71488db1e5907be2bc8a2f0b620ea49ab90db0b2a0bac00581ef148d19f64fb89bd148619f452246cd81ea28e230fc5b5145e385c46245af889e114476942439466169451a406580ca28a412183c10c3e28cc2ed8a370cd6233a1e0c7170be5090e03280bb8d92233a032c0bb0dee0194121888918e20d440de899b0aee16ba121c08f105e3bac44f83c1103631c499682eb0aa20a945aa89fa80cb1bdc03286ef0d9a28742bb937f04860d7ca4f4a1d92861b340328c850dee28a400e8a510582090c0248a1c94a30d7c50e46cd80ca46f42bb8c8512861bdc514801d0d9a2876528848f163a176c52946cd86be27ea032cc851286003c37b80bb00ca2aa43f686cd0aee199450e85598ab2248250eceeb10363bbc2288e948d9b0bac685874704861da41a883cb12624d12121c2b9058203941574065990a250c00786f7017628a4775859500ca15dc33582df015e1b3464a86df06ca206c43582ab0b3102be1ae88ed03ba07440e382c10552434c05782428d9b141c3668a8d17920a3c7e340658b2a003c37b80bb1452007477582eb1a161d1c0ca8cd1149a019403094631439293671a8a4d218d33461ae88ed03a2071c16082a9021a25a4058419586be341462782c10d0247040ca89a6990b47b437bc9431dd61dfc1568aa90dee0a4c05d8a290b6a32143358438990b3a5417581bd1e92111c79f896392c64d125d5ce4f1a9a09a471640bb9dd62cdc77580bb1aee0ab41748bab1452346c734869714692eae05d887a96a7075c405ceeb01e102ee2da80bb16a6075c01f807f1dd6202a5a9cbab1dd62d4a05dcbab017628a4775877f055a2aa421cca330bb628da05dc2e90e8e342c1b18d05189e1a043428439007e02ea21cceeb0efe0ab455486f7052610e47a44bab9dd60ba45d54c6ba2b22d324a1ceeb1286253e4a78bab8e8e17ba156c50105460d441c4838718f2196c8f582ad0e620bf45de4b558ed20e1c498810d05a92d4e3bf8b3783ae03c601f8cd102560394078810486970d2c0d54a4d8ed2293258fc35f15630b0455882b89453124400e40bb9dd602e407880ba916b0d44141415382ae054c51488b4960f1c5c6424ab181d20aba00ec01d119d27ee07a82c0901703c40728d00803b0074518461fa06a37041378f46803b187c00e85db1705007600e86c910160ba44fd4a2984da35c24fdcab122a121ee17486c890171b2433585f28c3f0074364866b196d0c463a685db014e13e40b187af0f6221d444b880b0c3d0076518801d145e32dc4628b830bb621ec18b831113f6011c583487b803a32dc5c185db145e23142d18a290d0a011c5c185db0d8e1da46e0903902aa2e0c5a0844b10f52c1e3428d0b0e8e1b1c58f876916a62c1c2ed911f05ba2ac24fdc311062e2cdc55882e91a161d1c1058769126227ea59bc7870bb6121c5d54b1da072113c809401d9462341434386850d061cd433587870b6215d4a34836306b20d7c2688a7b1436082c3ad8119003927ee2438b1c803b121c4fd801d166d2c7e5aa8c6b163d3c4615991189bd709ac6f5482f854e4e72368c6d1105d3c3e75582611ac92bf62fe8afc9e1b1a1445f4f0b9b863c0ea1f8f4890af215c0f24efba1924704a314d258ba20aba21cc43908a63cfc8c78e9490f721ec3928d249deb441c864847708f216748e04eef9dde0a4c14782610dee227c7bf4eef8baa35ec20f8293113e3532776c6850c8d3bae1b8837705713ba63b28d7722f21e0415981a49dcb1a1c3234ee39aee45e476b4edb81ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e843b780af053a164c15686cb0d0a0e640f742ad802e02ec05793710c3e189205dc003002e1dac77580bb22de011c11689870402000c00b80bb045a011c8b78987031604e41568f21000602bc00b80bb031208b4023916f130e1dac29b818b027233f40ab82ad00d2164c56689cb15662b045508ac50eae08749e2837f04d240b205dc003002e01a4057829d070e02ec615864712ca1a146dd8399940a121c56240bb815e01a405d4387815e01a40018017053a1e842c98ee9015e187a00bd349000616cc3b380af070e18ec51782c110ae08c420580e9274e03d43b9879d073245bc4c388a9218e005a3ced27115811dce3b38eeb21f60f641ea8ab1002612ec71a4017802e2b0238ac95515510e1e001863b0b6626540d383871dd61c549828685181a0d7c4aa93fa8e2b000c2d9863b10ae31f477582e90e32206c4ba84b712aa1f9a2c9cd4d173e2b0205dc29d0eee4dc46dd4017802e2aa2057c0af000602ec3b385930ca71b2446d863505824e9c2f7c7150be5164e05783118aea18cc51785f082af03d432940af815e20640ab8311103202bc05d85ef1dc60af2188c819017602bc77481578bde0ae2057d34902ae011c8b78003045a261c0c58139218e33f40c480bb0c76069c8c787a105d20c44057889321f61b445548773002e2c2a188c157000618ec023916f045a261c0c58139218e0d7c4a98aa882af4d24775800301761d9c0ab82b90c761e841608857145e03a49d38311000602ec98286871d663bac00180bb260a1a1434382c104621dfc2808cc9041a2f2c1448aa906b2254a188c57710361c642d88595055e0d1c8b484fd06c9055e001863b034e28bc3ce8c7d070e3bac2d180bb0b264c143428687111226541af895d022e076c4d381e51c62055c4fa8a2b14660c4451b49a7999208345e591f6932b03a415e80d32955222698286870d0a1a0c685879d18fa0e1c3bf91e7199222241068bcb050e0ac4a558c1519ca26522c9c0bb000618ec42b879d1dd61a8c2bb881b0b6216542c98a47068e01fc8c082b113373054a5549958ee61a324bac577103616c41a8916892bb30341e549438ed601a48ba40bb8006250c40c80bb129f16cc05840bb8b6602ec001804722de08b44c38945868235da05dc0030176250e46d86350f9a0b049d387630be5236e8728c7c817716cc40c80b10b660b3c2d98d7701762dda45dd3ef1c9d11ce2398c0c9033000c3d0c79d01ea0b043b591748f3b325c63e465383b202e2182d47f060917be6bb82a301611576309879d182911d623a840687130ba40c441278e321432043c7350d0230a203fc38918f21cc2023c1f523e5000e0238003031221ec32940478ca63bac03f85d50aea18cc0238a2f0b62342c7318c1680ff000c0438eeb22de1e840018189010e194c057812500fd02be057806910ae2ac203fc07f0006194c04382b9054a157403488a9230e08a40d3813d026e062408b812705d22fa48c58d0b25e617ba057c2b90582332c40c407f8006062499a80031dd60624329808700fe15748c3813d026e01a40d386d105d202bc8c587728abb021c747407f857200fc03f8069115208a406388570ab901fe15c82c1199601fc40cc62d055d021e3298eeb000645bc115888d0ed2021c100d17903a724b46bb408780063bac1158201111a062c09c90c7010e0d84554863b12a9021e77582010b46021c0e9806905622a5c5658a5915922bf456047298b26319a0e9ceeb0ca6000c446822b031604e48638203001e18ec15e885703a60aba2f7cacb14b22b2456387591031080631986290bdd021e001822b031604e444690c7010e01a41588edb145e0802043c0030456062c09c888d218e06241018653001e1ca452392c301220ba468587470ba60abc04382bc8e53000c329800f1dd618ec15e81d38456062c09c8769227e06248b7872905d2026c68581d311b5215e3a3857727251e9687b8b848ca7000c8b78eeb0f4a0ae442b86530556250c0348a110b3a22ea4a1c7a51b56194e2d982cf11ce1e9400189430276461c16082b910ae430c2d982a30ca602c24a1c5b3059e239c001916f1dd616cc3d282b910ae0aa4167894f054625144a1494f941625c24a2c0f50161250e3d282b910ae0a8c2d980b121920b3c00182e704b6167496489708f4b003c2d98eeb000645bc115888d031604e415688570682432463291c105620aac2ce87a511772ee4a1447a5859e22ec05887a50122236e60a841890af16cc6bb46f78dee35323d0c59514223a3a3c3cf251c3e0a447b340179776097c13580171a9115762ae8ab085030a0415746f79c9e09bc70c42ad856609546bb40af855a291a001c003015e0b3a33ec613182a034ca29462597f240a230fca05063a2b32307d3c5021e349c5cf83ef04d23e52094c75f1c6a2ac2001c1290c6615d400187a10c3d04a6057863b025215e42d885950da104a631d85b500061e84057885701ea04a430785b50c4a16d45078a070da24dbc2ca86f71b06259433e8d0b189d04a6057885701ea18ec2da80030b4604a4312c6d10f0e165431248578c76106a312c3170da21bdc5594129941a283c50487590bf6189443c884f252622ac094835f14051e1e9b78f411b0e403237bc769056243c4343938f05be1b1a33ec9450bb2284c18b8abe8b5f265410640af8006) (ReplayFast.packedGroup 6 0x2abc6238c7712b9207e1ac8b0900d2035c5fc9411119a207c50886e308b2383c751888b1e0932c61578d450092339c1c54c41890201a46378740958f0aac62043b195562a8456283b1158d32b603482b9182a219264ac52f070932165fc895515821cac7454c6b84be3e7a616c4bd140126f64de83e920892a165428c2c956b31ac55a4c798e56397474583eb1d091cae395906307da42b2395c3f107de417237fc6931b190d2e39a872b0dfd04361ba8987021a0d2a569cad3133d31ce1c182b8903f207c7bd434b812e0d2a371cc731d09131e983918105121b8c26346f18de24a5a639cf73215a07e48404c7187e20f9c83e4c6f95ae369473e45f18afa17c49be8d8f21d2171400492d4924f01a46c7892721d1319e0d78ce695af2e142d28b828e833f7c56b8740903f3a3440f90b295af34347ef4a63957a298c56b855715d1318684790a9088e3be260ec0c91032101a569cf7304be3ed2270cac1158e13845674a278ae230724ecc571144e085c4ec4a5b851e3902272cad914b62ad42728ad2944f15c460e8a26936336944d84c5f9a8a1bec1f8933898ab373c6e283e91a9d287650e8d36989f197c3f44c1d843e3072575d34b09e62baa434c0b9007e21a21cdcf65073636024f9c635148126be4d789f2984b11048054c11886e3a72605ce7f1aaa09bc7104bef9d5e09846b4489983ea080c44c818694bf26546f8826d1b0924e692089388d3f1a7c52f4a5d8eae2972399c4810e6507e614981f886370c6c5f748578c7606fa140c76710ad032e065828097ef13444094bf1838e315249cc1f712712f563838c6094bf1a1c62f4a5d892647421c5ca5d0716297a5e1ce0d1d12111c73a4a53905e1cc2522d0bd20290e5e5068a4514a60e5a0a9c00502a52ede227942c92bb2574737826f284529367378a4d2845054e5db8bc30c262f540a94bcd979a1de25eac01304b52f361cc83ed0ded290e5218de29797370c6d984431b712a2e7058e83088e39ca210c03d19e61084545409d83360272245ca7b14ee122c4fa43c780b20f1a2ccd0c9182a16625d5c5330ee12e7e90784068b5f11a423385ae870b0e143b843bb809e0eea5c9c0bb226d169e39285a696ab10ac1e54b378ea6188a26dc4db14e6137c5ae44db89b613d453c4b1da20e2dda57ec4f509ce29ea514c90f14512b8e6fc82611f75166688c82550b32017420340d1819a034255fca11080d2a9e08684b2954b438c20a481998e62062551c1cf03092a367b084431ee1073e0e781c504192a2e6eb82611f490b6616c86fd8dfa0cca526c2611d6128365268a0d1515294e1378a42948b378c526826f14890eee24b83ba8cab19548c74397a8b2294a1cac395072d2a2ea3b8f5694a7413c21f906494a313cc27a8a80949b3ddc7b18f50948b42bc82e84432129290e6f38dc7087e37424f7c9f1057d0e561ca8a4308aa27ba521c3951b5a416a1cbcc25072e418421b90989473169431043e3a0ba3a141f1908094532a1426d84f5151528762738bcc943728ec9558b1894273d5c6e882611f4128460898fb08a5b362c2968f7a941b115421e8f689413028c06e4a078b8a31ca4fdc32f23f927de19091fc93e31e048648c1493df10fc82549ed9a8e09c471249bd87c60fbc84345cd8b9a44b2434c1cb1355179643485e4934f45b46e783f11a9d265613582711ee525d60e191a092bb3e048eb8ef108863b724adc097132525466058c111f0e3982472c21f11c924fe15c862f055d02561068c75012a254234dc7551ac61d5434d492d95c62102187cab915d20c3c5524519845a5122011c04f041a1464066802291eb024c4ad48a982d2224e4a092c291130a6c8be48578d0a48d214dcb93053514e65b18b590a722ce2332c6830cc920661ff820c8f4330cc286479d957e3694575477396a236945d043818ea20e02043c683010d07be2de81ee8e0b0fbc6e54673811632b2329cd6d08b637ba325cbf71d8a2fc47694625973e3532178c2f107bf0f7c1f683ef20610f7e72883eb1c990e1e1ef838707d623d21efd01320620f7c80f461f8bc21b4c553460fa7ea404a048c091016d164e00980fc873340446d9826f1e750e1e80783e5201102d64a080b485e3404c80783f11c8907be2b68bd52269074e32a842a8167192ca4f4017802e27b424289f0815f00241df4017891e120c4f740038006005c05787670622194a057c1ef0b6a005c0018eeb11b602cc15c8231018e02bc8b789870be61d8c9d3870503a502be001801711b602bc3bb81ef0b6a0e1a0f7c635002d02ce46d82c0802f02cc00b81ef055b4d5c3644201a3de06220f7c0b323de062400b80af26e20b3a05dc01504f902ce00b80031dd607bc8b78047045a261c0598767040102ce05981ef008e45bc001822d130e02bc46f80bb01660b0400b80af01ea2fe49e28ac0816707bc023916f000608b44c38eeb002e02cc1588c651aed02ce05d82bd03de005c20a86130312000c63e876f045a011c775810522de261c6bb892d2192101c25d80b283df02ec00b80af000607bc16082ad0ece30ac36580f512ca19cc3428ac10b264f145658a0515662a841348aa305e224fa1c3d3710c4907be05d8017000631f43d081ef05620e1c36491791dae1c6438a4387815e187c05d8017015e18942468ed50c1e2b020f7c0170006)) (q (ReplayFast.packedGroup 6 0x23a2347cd3f12010e6e17f868f24a908165148d44812f03dc114839b040a025c0c582e319a50e6e07b839a8ac31584723439b8736025c001439b80d251bc07b839a8efb1df47b6439b905e49ac114809712ee04f410183a50a86303429f90f9247247bc212935700d20cbc49186fb26720a4c1cd492397f24dd46304905981631c462648d980d237d4558442187d21082417c0f700d251bc1c182e3105d23565db8e2a905f20bc074809704520614985806905ca0f2c60689470a9624144bc90f9117b255499c45978b2e0efa417c0f505c620ba447c813150920be184809704524c2c0c2813b293a01a44b889031af231bc60585011eda0a347ea477d83f241ea267c4cf1a891de6521874384d628321f1cbbf18a90dae5bf85a516f90d0e1f193c706d5026604c834303fd1cae138826b0e56389237fcb4106162c3a35fc6bf0d5a101c5d780990dfd1c5653f85a514f91bc637890948e1b16d46ca8c9a8de339dc1f8909a8dbb01a42da80d71b2a39dc7e89095213a1bc484d442f885e0baa358cc231d62097c73745b99d6a3eac2228f9e8adf1dfc3a0826704da22f204bc0f7012d141e46a911e812f03d404b41798a0e05e41308eb51f56111c7dd450784c609bc8b58d6083ef1c3438081fe831b15bc0c64179a2d635c2094cc271ae5025e0348507012e12742da40978a0e04a40748069012e04a428381f70b8e305c99b817904524fc43548629177107de283812901d201a40fb809782d21ac435486bb012e0dc42dc40979dd60ae45178b49054e025c4c987308d6301a42da41f78a0e04a412080e902f208a40349449030646840fb93f1027204f439486b50c364d2420880450efa026c2038c1523d61ac41aa81a70a1a3034409934c8d6341e42034655a5da4e4a283ceeb025203a40bc80690a0e05a42dc85d38a0235da2dcc22905622ef2283c179025208a4a2489448987403c22f8ecc85a72d0c87b8b82825301a4094849d0b6a04a40bc82d30a5612740348b0701622b0452c84f504b10b4e094852b0a6605e467e80e9045201a477582d324722414606839685a73bac24e840b02f201a416984c323de02c464244c380d2130c058895c898708a40c1944907170e9429f91c11aed0b4e1c591ef05a50e2e38e86dd18ae08a4a2482d5954e0baa169c71d17aa09f60588ac0825301a4094827d0d6a16d213ec12900d209f45838eeb0d621a9464e427d825205e4058827d0a1a09645438aeb15a909f60bc8ac115fa1c6412cca5f0ef104a677580e902522d2403482d504b216d42d0827d05a50d0e26283da85a716543548eeb02f208a4169834305620d445c94343a36a2e5c4a542d383520d9416e82b124aa43c213ec0690b6a165477580e9045204141af91b512961b6c36e827d04b60b748d1425980d20b4c2f9812905a609e416a8eeb01d22d240bc806904b2126c3af8851104219542dc839684b304a4169827905aa3bac0748b4902f21204034849f082209641af90790b721c4483c84c31e422f3466a4259893e09642358bb885a701a41698eeb01d204a45a4818f022e05e40588acf15922b2c52c874d09d2223a169c2d51dd603a40948b4902f2141c8f7823f05a61d7c524834285a747bc2c08481093e0e2c88f82d317a201249868abe85a708fc07d82590b3e23642e982d300f50e2e1af8cab12050b560bc806905aa0e2c5178c170e29141e0348410871705e46bb434da24609ec24f434390a2160438e858b0ba62e6a16ac06906be0124558412982f208a40c18139289201a416a8129145e431c3148b1f182d04a60bc822903060b549f8813900d2214452481290be50b560bc8229030604dc034834d034e3bac9f8944905d60b541a183510e86252a1a6c22927e2060c09e8139026e01a44288a49025220bc177854b18d2462c1b2834d0a0e02c41c58779132a45ac6b7482f80d208a40c193f110a204dca248eeb15621da41a8892282533bac1af81288dff131472c45b9940e4b7a1a6c50d260d05e62dc849d09323bac0b7822901d214cc0bf8179012e20bc37f832505622524143834d17b51bfe77580e902fe05e42dc852b0a66127424c80970dfe0d1496882e512f505e61c18eeb01d216e42958069037e127424c840b02f20ae2272c3d9049d05e60bc86ff05ca139237fc069120a17cc6c783210dfd139603484e5124e25765fc8c9a924f07943a082c504de1bbc22a898e89cb0c841848229074a1094873853f0a82150c004800b181a096c1ec82af1a8a1bec99c8c67009237fc1f884e4903f1774a1946eba30206a400245b982de0cac15c8985045203a4190832f1dd605e417285b90dd60d04153834519920d942a485410aa21c4c60183a50d2616bc52646eb84520cac03485b902de0ae44c283211dd633c41ac80490e121c4c5588c472192005413e84bd195916e6172816f06560ae44c2885706420cbc0bc8309090201a440f834117820d1466483650b721bac6a2892717f21bec99c83f1245650da493c0691a8a1bec99c8c6f052650da40fc2e502de0cac15c898501d20c841978eeb02f2207c4ae82ab00d217cc3888229093e249c2d7895e92bb0b940348545055e271c0248c5d119b365c933895e903f05e4172816f06560ae44c282990452215c0748321065e3bac1848069188232c486482ab103e0d941c28ce70692) (q (ReplayFast.packedGroup 6 0x7e68c5839482a718d42f98575060e38bc342832311b20ae477580f901ea012407b89050afa15ec2a0853f0a6e0d2445f90f9219207e42cc8c1d02a613041ca48bf80521bec6bc88bf122e029c24545378c6a17cc183875f01f21f3429b43078c6a17cc77580f901d2236401485750a820ccc18382f51b190c1e775804900522ac46bc892315ca0c1c0a38cbd0419248e4bc8763155e2c72482c63512030d8c2f948fb85c6077a46cc0f711ab0e0c00148c58e7a2ca4203482588e2305203ac03b104a01d2447c5fd143e2cdc5d9482582ca2092443c88708a23042443cf4d08763a5a320c3930c812196014849d0835064e0c9920490b318249c647f19262335a3f3c4b7155d1df6034807c8ee70ba43f344118a6e1dac20a4349869210420f6c84d03d6485a0a6d26d1a6607ac0f381ed02991dc62fd88588b8b17145d44749926627e2125cf3b04963912371d2d114a51a8649988c48bef403c6c38f428ac33804708828f1bf9138e3f88d0e89c313845a58219147513861108a2487ef0fdc85144d5a2724a3a246c3831da50fde1fb933f20b1104e86a80dc881f01f400143f787da0fac74043e7924a0e321e9c4fd25f50e164f280a114fd0dae2958865069301a4209433788da17da11dc18123f901e6006801500f1035602a80d483ff2a442b08e60836f084405181b683f325a445741a381ca10320bcca75018a299a04bcb69018a2bd2040c1a3035a0c24014806901ae0d741b18357066603d463980e903f21dc40ff84d11866051c17b82f302f21bec99c83e9012e0a9c8c0873119e64b442b68293010226fa04bc029055e37fc2fc809715c20f4a0bcc06902f24ce20ffc1a306c60d740fc80e918e60d5c014833301ea0b5c18481ff0e92318c0cf819b198e01a43b8802906660c2406b928505ea3964246802900d22fe473e8ad7081e13541b541ff98c6067c01480691ba607fc072823b1a8a4ce45ca8b990bb61dca0ffc0691b2a1d020fcc1a301d20d74014833301ea102c0fc8c330a56051c1798b77081907e61b1806901ae318c8a381f9091a2fe41fb80d7091a01a40f2895504de3d747ba83e71c4d07e66319147033e01a406b8d950dc607e40728ac112a64ce20fcc74109c1068e16b81f903fe01241af8359069203d402280f500520ccc1848069034608ec55891810d41068e034841101d231cc44380f901ea00a4199830905e60bd42808251041a300c0d1833707f6223a19bc02900d231246378741066d0d2601481ff06be0ccc1ac804903f20b5c034840b01ea03a41c280e5230208ec1a486fb26720a4c5dd941f0a5a3654a2341f985ae0c2401481ff06be0d6419980f503f2138c3a4c0e5230208ec350c02900d2035c2538ae518de16da271c1f903fe03d41af8309005201a427187410e2a31bc6ca93e50aae2b5a271c02900d2025c5318bf926ca1d4c350837d156507e607480f5005207fc1af833306b2012416b80d708161d8c1c280e5230208ec271852b09f610945bb81d303f24242271c763005212949d3448d8efa1b8a1a4c02900d2035c5fc848d0b6e14ac1a443858ec631cc014833300d20abc17a8ac718061b6ca0483490e82079438a8d9504de0dac271898e869301a406b8bf90dc61df456041ff805201a41c18c7301d203e4199836503fe0e141a482a7068a0d1c646434980d20e141c1836501f210443c082f3158e0d2464541ff80d207fc1fbc0e5117907fe0148383066603a463982d703fe23640fd928483ff0e0c673840b06ca00a419980f901d203d4639806905e60bd4155820d031e28041a481ff0e9232542998c8711aa1d0438a8d951cfa29441fb48d5805212344828ac08f3b0f8c1378bba88431bec21093388efb1df41f383f1210d1df673683e51d150cde19b870d959230c455946dd8e464dea2fbc063029116de853877d1cfd103e45193e9170e216c5bd43d38f3a17641e9840e8abf00a4254440f986a493c55c43d3a49e26c455c438b881e2af20fcce731ec207e483742298d0a31120ccc95f0a560f2a0c2c469181905e65d888a31569025e0148069141e2b9c5768d2f157500a6775802880df17dc0c3402981ee01bc001806928de00a2037c069005216d40d3809704521b0435a897501d22d241068137130e0d5c96e402981ee03d404b81250052527404b835d02f208a40c194490716025c0bc80692342318c432907904525124014849d00de1c6427f8503097616646bb406f845200a424d81791312060c04b91a118c601a4432907900de0ae43e6849d149216dc11481830272025c8d08c63008a16045d681850ebe140c1e985e6830b292471a80cb173501be0378c0d080e152c8aa4179865e00a604b82290052061409d8d43261601a41ab87cd02f20e94873853f0a82002c8e08289081a4ce46ff937482f301a404b80291a8608a40c2818906c632541728383026e4914985817909fa251c1e54179882241e463a83ca8053025c114802923424fc42958c62805301a4195809706c62eac01482e504520d5c4c0816f0be623545da81df0336066438683a521ce10942af85410a86459c00482890862311c36e86f117f205e43c3470d8452025c0ef82b9176a01a42f98bab0e1a23ec4af48d5812e08a403481c919162192386cbf10e1920be46a8a8d1c551a76391869c87e70a642f683f30196) (ReplayFast.packedGroup 6 0x39b42ea89bd23de00a442e8e6d07e242042ea89bd1a12249429583a521ce10941b5841b0a8600348398607231610c423384b70c7a1cc2492c85d1cda17544de8ee720f6224e9ab8453211121a6317841a90bb03d405c926b208a0fac0ee90808c2b03d46a0425797b2095a2e5c5cb0c29064e26f81928abb034c2ae481d97b221a20e0cbd903811c9e0148cae8a771d8c29d41bb89d206ea02ec05d0e4d11d639e8474900f276428f8a268197183406540ad80d202b2289c3750a251c3e387892c8bcb15ac2f2407f86e201fa2e3cbd9112514ee36d93d08377086c24881ba83db07b493644cd8ea61d345c64377841e084410989b684832f0c12082bf088239ea120c43f08b23822102c43f1ad5054e75081531d4e11047b44153887e116474e40ad840a054c05642058be614ec15182a706ee03dc1028707100d08162e3853b12022074151918119fe002c00980f70be609042da87070e36133410245c78a7620742e380f70be60a8c1588377005208c44bd8cbb1aee0ccc17b8d8c903b0d642f9480792962ebc6bb453b98e6171c143927f120214ec014939503790a5614a80690f810a561a88b2506be17cc5b28ac10baa0acc578827706ba29cc444829525ed166e240925c8a6f0d7429b43bd88f611e42cd83bc8f931f243aa875716811f265c2875d16891cfe6358f528b2316443ad8751174516465a6874d16a10ad615a91b8891b0bac0de934481e7446c25a85510b1210c40798924857f3a9c15f848d1e0d0afe75387c904de09b41318d751da63adc2c891fd07060afa2c8ca031dc21cfc2c88f090ad6201c70983ef0746202487589b0900f3a9c40e848d900e12346ba481d9e0e2074769826d1d4d20763e4881d1aea03b4520473f94063b8401b8ea6891b09841358eb7091a3b4a2e1c3fb06d516467538a0d01ee35d42c8826f1e0d164650680f71aea1f2461f85911dfa15d62ba885d1b1e4df42e1873e941b28343508e12941b1f24503c5f306c62222501d34914064ae46ba4a03903a3c1a3e4ca030f9220746ba47c9a572201c7838ea704c63adc02c8a07223a00e47098ee119f220443e4863522423c22503cea7100e3c1c1318eb700b23b8488e80391c260fbc31a8f08940718ec783448d98e618ec1848c3f05320a8c1558ebf091a0c9478482c11d4e222c07a8e12864b165411f83249323016488e48f986c602e235ec94b0d7a000a403c807263a3b82403ca030c7616d40d380f700fa01e477e88070c7616d407b807d102a26441604807873a201c8c588f8940718ec2da89f981ee219403e49bf807202424d8c2a3053233d475f46a18c6a00aa2c8c48100ce000c2ba8631187e16c49c985910d4126ae0258c0126511eee30387ba933f3f84746828d1ef5061632781848287050c17f4443888629148194443933e408c221900e933f42f421f900a8d8f1d94363493f8ed64bea15fc029057d1aa649f82c084af49840ec82568b5b15d4a1486a90b59221e5c68b890bb62b3221cc02900d210e450247e784621f9c9d3478b910e1e2a2dcc25f04da16e2354c6bb0d5232624c9cd151a2d1856153861492f7171c47a8288859300c414682c892cf083c1098a0292431da41b8885112b20b52215c029086210ac8cf807926151fc639e87350e5a002400687f08f0b45e43c28e3481e3095c07848a9855e25b40fa8203117d17d62bd84ff0b87170c2fa486b83ea080c0c34173805205cc0b480b4901f01643e7c03d22391ade35b85b48d1716d48e3835a858f27dc8cb40ab81ee5052000c0011f163ce412f826104c63f9c6d8900310ae03dc03e8ffd02ea4c7476184511fe900ae4808c9080030b1c801802b0002259c6d84001815632fc11f82ab058e400c2ca802b064a40140008e430d161d2607a8a408d170b1c31d9002864b18cc2ba874923a500ae0158db11e7209ac7f3402b80560e9c721402b81560a8c7e08299005636c402c868b064a4012345c2c7200647e407b85950c66474c160854710d500ae163900301560aac65f8067000616cc4a58001200a18cc2a34001858e400c000802a84af05cc12b42c79e720b1c345805901560a8c7e0829906491a2e02c900512f6447401d82ea864b447479c80391116390a163c26f1b6102ae163823f057202ac6d8923f25ea14fc2a483250d150b1e05591fd1b6102ae05582c720051e263438d92858f09bc79c4257805222a2055c0ab1c8618ec49040aba47601849208db10b2a095c65f802b0002401431991d3153e0b1a042c323058d00ae2ca808504ae48ec0158061058e16ca042cf39133e40144c987cf101e18ec67c89331fe900ae0158383263100ae79c899f200a00ac06b8f3905260214055878921d631cc4c9c2990546264a042c08501063fe44b58fc0933f16544cac633282d264e67a8fc0930b375438d80690be525ee07b89f292f300e48848bc5011624bc7ce49778da6205a11ec23d0f3525d68fe835a92bb17f463649458ae20dfa0a0c14116a902be1d290e70a7e02ba499c5790b41249e29a803901de244c9e5816d1355248e0c2820c8daf4c5c8cf86d70e39236e1828bd091b3452450081de88eb080c23a41ff83fe36ba462c0d1118a1f8245fc03b030d054e0a986350836236c6d5447388e608322bec99f147a2b4a29bc35103550c1e2fd85fd15fd054e07b81530005)))) (q (q (ReplayFast.packedGroup 6 0x22dc4d6430786d6100c20085c30a561194236846b03ee2a0c619873b0e32179a0fbc1f70ef50b5645891970ded0aee3cf86ca854320ac7554295836637ca040c0690b6a0202142c02901020dc41ba8332849311344c1873308ae4292117d281138506be2d289e282f303dc8888c1e825f079c42487ab2439043e3ce804a818b2b749ee8a9a811313bc52c406b856200a415d835d06be0d4403580c5140901ae03580f706a2022407a835f00d217cc1ae8955021e29645678acb15561d3437c410f865a1a7405840c5942a28b451b89f511a62882044c06b065a0d4407b800306ba1da415d80f5056201a41b885750d6a022416e8bfb21e2000c99a8069145e0a1435a81a70b4603145238a5900d22b0c565948d159103162958497231e025e3bc8442811301ac1968069034e0dc407b80030d6a03a41178089092e4d246068198811301a4035832d01ee000c35a835106e208bc3b480e905760ac432a8029094216bc46d82d480d701a4044806b17f203d46ca85dd012e029c06287c10da9031604b806901122fe407a80f71b2a029c03585dd06be17cc1388d5a811301ac07a80f70b660aec1588069018a02241af85f31bee09ac7bc40c5818a2d645608af116c6352c24a886e818b012c2ee83c3159a2b0c54b84d51a95022604b806b01ea16cc15d82b100521884439886f0fd622148a180c501122b345618a05152e1d4ca389019199a2b1430e8aa0818b0a540624097812e0d74539409780d60aec158802900d2025c1b18a5914fe1c5453389f502f217743a98a39063a444c3eb887314d2091c4429471189629da04bc5b3005201a42f9895506ba29fc38a89f5063a0312035c0f50b6600a40348b6114662e2418e806b012e29f41b185f312aa03161c19034812f01a45658089814e0e0c727406b856203dc07a8089012e01a415d8b6b018a180428a8b89005228cc565897f12fa2d841b7810f00d609bc13482a127ba1f6c3ef87d90fba0f0c1e483c5107220b43e98b7d24020d7453e820f19722e2c27d9223035e063c20e87b924a604bc4d5410f97120c745658b61021e29f41b185f312aa0e0c6e0410f814e4b3427a88c8812f01a457b408985760ac4014810f0492022457c8b6d170a28d418380c50eb2086c31191131d8221e44498b12811301a45e98249021e0ac415d8029147221cc43c886f0fd622144169143012e16945b48a3115ea0c74a38901924022dcc58783af0111025e0878249147221e4427806917a60ac404b82bb0052187c8a291bf06c227d2124c2b10492025c15d802900d228cc5b58b8315ee2e248a2884722862e4413b8355165d043e15882490b660aec07a80f7005201a40878a3316d62e0c57b8b89228a211c24ad1430c4d092601493650b4d043e15d85b301ea03dc158802910ea1d6424a8af916da28d418380c5021e0a843ef884f0a4d043e51a821b15f2091c124810f17221f7c427882d0e3e4b1a24ac5a5110e2bcc51685fd0436125463648879a9621e4437884f2286451450a8ccd1722091c13a8dfe90eb0aec158802900d22da456b8b8514622bd46a5831d17a621cc43787eb110a450c80c9471199a2c3c5b9861d848e312a04bc069012e2ec40348097110e10e42d982bb01ea03dc1589145092a211c42685a7228621d430e8b6b15ee189e6668b91048e043e1488383021d18762ed8d4b16dd025e15d82b1005201a404b8b8915f22e1451a8b8d159a0c1c313821b166227f4278835314fd025e15d82b1005201a45e9861d26ca187c5b48b8315ea025c447911310f22c3c449c82d0e3f24ec624461f80d22f4c0148495142a28b45198243018a44ec88983af1892286230ec2bb005201a430f8b6f17162e1c30e8a368c3f0ac444982bb005201a430f871f14662dac57b9145108e450c5c8827712491c7e51c8879109e13a4949461f8562224c0348b83120e2bd22d3c02900d22b245028acb152e2fe410d895c85771c7c20580f711aa12041af82b1005201a44aa88930b4e28c450a8a33146e17f415d45a78b4e2e2c5c1861f124b0d4459745a78b4e2bd45c389078c4e0d4459645a78436320495889070b4e2bea449c02900d22b245028acb1b462a5a42ecf0d26c91c7e158840b158203dc46a848106be00a40348b5f14562d8457889531b451a760728d768bd717f4150458d8e3e1a7222ec54b232a096a093c52b03ba049a1dbc015001a44721b3c5eb21b6002c0068366837b0edc0259357084a0e947468e770bd61164742404b8baa21741f083e9124a24b472e804b0e8247bc0de82e51d1a383c21290e7074a39dc005800d0a82150c21892d1051233241ac83570bfe114c2958e7e837b4d5c87383a5037a2b42025c85d07c20fa44968e5d124a224c02583b7a3de383a025c04b1cfe114c9ab8e8c80970e9495c935721ce10941b5853f0a8635647468009001a39dc1fa918b10ee117423287bf1cca3054876804b076e163489b8e32925b325c492c85d07c20f9482e83e924d63a12449c85d07c23d4c42e83e924d6389242ecf5b1126407442e8e6d0baa26f495c88f691270b8c773892510ba39b41f890810baa26f47ad8293084a41cc95c8ddb112641ec29583a526ae0dac87384a10a7e42241fa800908ba119443b9069182a1efc02590ed076e163489b8fa69127175442e8e6d137a224c773492590ba) (ReplayFast.packedGroup 6 0x6641578cb505ca465c8d042f5874a2f8429f8543172e1a4a08dc11b2572260208dc029039e04ec0e98023082a18241d882af0446261c0cd894d0c6a0acc29581c5024a236424c853302d612741b1811b0bce459c3d7819882370bd428c91271026046c56043b1839e04ec4a68223130e00a401181c5024a1264299816b093a0d8c65e854119120e940cc41d386ba0ae20e7c125004614ac11181fd03be080c5f08029093214cc0e2816b111e4644172819882d71b540e98405082a18240b541c5824a008c2958bb5038a067c29984990052295443784cb09921734204942e838b1cdc69e923082d74fb498a842c823750343bf40d1806a046c89a40cd843a512a011c2230052008c0e280d109fa03340ba816b065601e4010876b0c5e02a45eb83ca824730541e440cd8046088c066820300aa061c091911c819b0ec4014841506ae158c0148023222203440e7876b019a088c0c3813b127213f41b185b90b0623fc8b491968b733064371458380520d7435445638046088c06881cf019a18ec3b5893909fa1b540e28785098b1a3c215c5b90f150ef65ac8b3916ca1bcc4ed43b18446008c06881cf019a061c09d8939005210241d8800b09fa0d8c29782c106a621cc15e8c1507b6001472b43b181a2073c88e8022839f003c00480130272073c4d040cd801e048c0b284d480df088c007820300aa033403741c5a572008a08ec00f0806016c26a402380460346014893f2861008e27e802301a20cbc08e40d181a2071427e8363005204940c4830926ea0ef42428b7f16c627941d88b8c877b2de44ee8b7116b60ec610e885a81a3076c0c4832f03b61bd409d8189044613f406884d106c60ef4935923926ae10941ab8a8b1512424414983b0877b0f2c65a84c521f210320e2c4fd06c60ef40e281db29461bd409d8b3d168e2cfc581856306ae2c821dec42b038b0e0c08ec1db031103465fa92450da9008e1118905027a003c11186f5110e047409181c500be034401183bd0a96467a215c22309fa160c19793ab120a0494a51842b127645da215c22300520d5c888832109fa10ac2a58551051234ec5c783db13dd24ee09282230b060cbc9d594a309fa241402d813d0e5a1cd439884031065241609e847908fa1a24215458389fa0d8c11189391672076c0c481872572080c36a8b47120a160c2f08ab291eb23d439f4939824a25ba45fc13d0446135445f913c832f04f423c8197080d24d62fd87b2925f120487b492d8bce1b6c3ef492b8dca1c7a493c5db13f91ade31d86b69247158414882931d250a566b982951ab5244e0c8833a840b45ac15f82051add22c60a98241051a0a4c458489391264b42458cebd1fb611047e9408d811a22c239fc73f1a2d241e04591268e7f264c39f48d39246097c1368fb8811b244c12f826d1c65022e045808d11a523d648388f512260fbc491cf7904ce3c72489ce2504ce3852483c7d507de22c247ac25f04da38cc1f78fb88d271a4c2f340819dd6020215dceeb057503ce77580f282f73bac0bd47e79dd61f9a192ceeb0649061677581848f773bac3dd48d39dd6328a2baceeb0ae916b677585ac91933bac4cc41739dd605ca45bceeb12f103c677580f088e73bac23948939dd623d21ddceeb077517d677585f48f0b3bac3c2488f9dd6249a371ceeb0dc5165e775859687cf3bac1f346bf9dd61afa443ceeb154521d67758ac68b5f3bac2d740b59dd602d23d0ceeb0f41073e77581ce90333bac40c41d39dd6074a387ceeb0e1d02ce77580b2812b3bac04a40239dd6008a439ceeb191d21be7758c748e533bac39440bb9dd602ea432ceeb1cb120ce7758c328b933bac2e4482d9dd639521a5ceeb069520ae7758c0c82233bac088481b9dd62f8a3efceeb1ccd1f767758e348fb73bac64e470b9dd61c2a3ecceeb155d1f5e7758bb88f733bac5de47af9dd6348a3cfceeb19c51d667758c028ea73bac5a4473b9dd626b2398ceeb17d91c7e7758c468d673bac35947199dd62eba38aceeb18c91be67758a0a8dcb3bac4b4404f9dd6013a27fceeb09fd02a677580a88db33bac4a5417f9dd605fa36bceeb129112ce77584b28dab3bac4a346bd9dd6250234eceeb126919be7758c8a8ccf3bac41946279dd624ba311ceeb0f3d187e775892a8bc73bac2f145559dd6155230eceeb1225180677586d8867b3bac19e45fd9dd6206a082ceeb0209179e7758730841b3bac10645c385563f2a2d3ceeb181d14f677589228a6f016c42244c598b2527a1bac45706e90b461688aca8833080c9e742d1814229f213dc13b04f6468c194802905c20b442d3876904561b9416f82dd12b231a468e893900ba14f488882ab123a0acc4988537098a157420c45a7a3460b7c343832900520b0431d8d28809b086402645a59dd61af2095ceeb007615540b8812a8a2b4f0c8f88b9c80f7199c337807a89ab3bac11189a8802304ec0084495845a43ca20ec71d0db61b5a1e4cc7b173d0f162278451057d0ebe22d8d7086ef0104048437588aa0afa1b8c2ab24750dbe444802913ea28ac0538a0486ab0ae403582bc81b708440b187ad0f5e1e8c3cb80db02b506be5fc8715014206bc1c241b188ca170c29581b11492364c2f34307982626d20fbc37724a226ba0d8c52b06d6100420183070362127c250882103ee1ad435c886506b6)) (q (ReplayFast.packedGroup 6 0x3b3c1508127824e3592150c3a7054111fe935864a87d749ac7668ec508923b2a015c0f70c6a00ac5038e0281e70a340aa8eb8805b11fc75c8ec5005a0fac76880f3051e1ce21f5c63b07d6019c00185ad0e36192a23fc0e504c23aaa1f5c63b0aee09842d08eaa824f09bc74a40f38ad60e8c23f82bf09ca3b141f783e107d6380c7638ecd01e6049c34744e5a6ae0afa23fc65d08fe109476485111d9a0d9c76383e909c9144632e847f07e213969358e0288ff3b14611864b07de0f8470180f31d8d11b6019802d006e351a20cc19f0419104e09992d687e720dc36c43bb8bb649f21ccc0a3019907c60f888dc85cf268c81b42af84ce3c7a0fac60d0c220a642f68851183615ec42c41558c6a02b43e08daa82a32924498413782a20164115811d030e47e48cb81370a960d7c9708cb50ed21e120a8c059185d0476115813b0fc9038e014800f027a44f48bb818700b64444071407780ee01ac83c407781f201a439b872f0e7a0d242d981a71c72129c03b811d01ee03d42c78069282e172c0a8806b236a06fc52341518b660d2403b80690e6e1cbc2538e39034e163ca0b80f500d603a407c873d005205440df836b092e20ac66c84430fbe204c53041518e5e1cf408ed3030e8e0f4c44a82e3028101de03487370e5e04742538e390b66163ca0b860d00d617e42d1802902aa054452c896703ea1d1c1848077156507d603481a70b660d2407a806b01d203e401481bf06d6125c4158443033229849ca84e482a30554034858f282e172c03591b501ea17e407b81510612291a0a8c0f501ee07942d9834900d603e42d180290efe215c4d28e3109a205445158a23103e28b20a8c7b302a229b459c80a70bba058c90c862082ab01a42d9858f282e0d242e5806b236a03d407c80f7005207d40f28a470612215c4d284d114661dfc42b8e3102a2055453e8b611686029c66f837a83eb01a4565411d80d21952073d339051e232a05bc4130765017e2f09338808318ec020806901720d74485805f0eca003c07382b9016e04743c28069001e010431a80b906ba49ac07380b7055e027c27f890703ea1024011852b0b9a0ef41c3825909e605ba0fac069120e003c02080e724d602dc27f86a50902017c05c835d0572047433682af0eca242c1a48673182a048407e847f04a60e64080825909d21bfa08ec00f01ce0d6c1f99126816f01a448587650d921014483835a81170d2403e911100464b4a020c63b065e0c8c020926b128601a452a890b0eca1ae424b8149103a0664317886e80831d9431a80690172242c196805f001e0d244348673057202dc0908c1501a6010404586b90d5a1c6443280fd097e257a045c7b5001e0b943618ca5115e3492031c1110171017e31d806900c6022c3b2805f0c46330400781f506b60e7c36288210b3e3c44288866d08da1b8420c811c83eb1d9402f8cc100c6188c2f3806906460cb4864889f0d520ae40fe81f501a60eec1a4406380be1d94311863b1366191a02fc06900c6017c08882e68c6318bc2f346238e6a1a142cb461da6461b222f4c5e90e3916c61c182d71171160e02a84068ac73a7c22d8f7088ff179c36f8864888333747b7443f887e110415f40eb9f3a00e49e5910901d6187220cc47f080610622a7cac914b22aac2b48ace8a7b08b44c34507811e4b4a264c67d0579129e2bb86230b6101ce0399136889b0a94141434d869a21b200ac2fb0b3a096c00a84b282d32ac41ba82b880eb01d415c416782ce05940b4800280af015c8dc44298dca096a1bac87506650926399844d04920dd477b440594921f721f3c4a7081d0f3645681e91c350f265438b8709ee29ea157c00f0cc619a42a782af0e0619a400786630a9e13fc3b2800f0a9e179c34189310c6a0f246148069137e000a1e4c68300d2023c485912717e60d6a1ccc2590732115c5e48ecf026b09bc6b2411d82220d92045c08b01de003c1e48039026a4b4c011811d06910f2602d93ca856b003c15a43b180f2042219fc4b50b120f9a19ec6b50d150bd6387934e85b718f42f3404f985a16ec298852f009e1cc20e6c1cd04190abe38186b283c313f40cf822703bd076601f81d902e6202a0e7c03b015507161e68be5104506c624b876711c1066e318911481f7008c03e409d867e470a022c0f7008a00a40358eb2808b01ac007819b0572094c12881c5077e089407a80e900d2140407d809d067a0c240019155041a06c40e18044836307140cd82b904a609441df80f5181201a42808ebb06c60c24001846b005201a42f980b10eee29840d88aeb04b107160cd82b904a60aac11280f501d201a428083090006003c01481c506c614cc2f981cf12660e9405885410d3e1dda0e7c309000614cc2958029039e0c24001868705b6125c43781e10d6a1de20f0c309016209641cb8a6117ee206c47441cf805233ba0e2c225005212842838bd10852067c29e419b861235dc18491230b6607846d480f50612000c01482dd267a331a0b7ca3702d70c5c5a3411b9e760fbc7a3402386ba008c0148826804700a41118023093214cc0e2816b0a56049424e8363082a073c0e982b30c12046c17a819b1232242c157816f02210abe1ad825b196a06620cdc22306c6008c24e8499024a14ac2998029082a074c159860902360bd40e781c502d6077c0ce819b0b72) (q (ReplayFast.packedGroup 6 0x4740148415222203f449583510cf9160e1aa91110dc627c20cdc19b0d9212748fe447d84064bd21f2c6ef0526296a1dfc76929090eb67be83ad23fa060481c826d07c90eb67be83bf0076447402c8fbd04be0eb481c43e5856a42ca1dfc3bf20ce0f1485543bf9efa00f498e911d2166016473542b58c76151a14acd5f08b6362a05dc0f901762ac2133c9ed04da09ac6ac41bd837a3a2a104c4f9116503ee30287370ec20b7c2f440ef95c614b206ac3f90802115c16240c5818a01a411982b30ede03ec63e84090c7618bc8fe92b919da03bc88880d50046061410492f504060b7c4af42098afa073413383bf011903ee31d806901f602e4062852b23fa444414a82b500b2082214ac0c523fa08cc03480b9056604740f88715041311f404640fb818a01a407d40c586ba01a410480b90b0618ec31a80c506b6039412c80b1053a269c56040c58b06102431a863b00d202e410482b304fa47bc1af8d7704b2091c07280b114b20a7427c829507ca03122c1c52b11a9082631d806911aa12741ad835f06a2052c1b7820901ca02e431a80b0841329645678acd13962aac27b874b0cbe082229ec2e30101104e172853a808f45bc023853c8327064c39184128af713e462d45738b461dfc072839a8ac3269c6ab87051be515567af826f1bbd151e0cd85b487f3263c1fc828f052638f2291c60912d903be07789068827121c20940158e5a0052037c06f008d0aee34182ba8133206c04c408f8016023a226c0930899144603591ac88ff0cb4490447383fa1afa1cdc8d30fa9080e09d839a830b16bc2d341738406061201fc03f02e50b9e3288472855f0abc133845b0e7d008631a851100410abe173847f04da0aba133c02b0a4609b41338e908a473a8c12f8eb48a2318d43e044e589fe19c2261c4c31dfe3b7421e8ef0898748dc22b8c36897f0e0c3bf447f9a263dea23ec14b06dd11ee98d89d1014e271223bce23188511b647292cf03d2235c424412f89d6481c097852288bf085427885db124e1c9440b4201a572080213ed2b924724d246bb90e7074a49ac004853f226e0a8c13e42ada6920ab2047c01b011e25b2027c3fb009e0d22228c03708a200aa1fcce87051a3f6a1e7c4f70fe90db63b38b0c86071cd416e8302803b007401b419b8c7603dc0cd876708350af65ee86ed1dbe114c833419b81ee01f41b6863b057a19b42d0832f01ee066a15ec0f700fa0cbc1b6863b145e444403c800f1a161d1c49891f9079e05c42aa81fd05820d44a0c82bc879f03dc03e832f06da1d1c68589310c76069c03c92e105810db631d89f880af059402b4369970e30c45a342ed8c1218143038d2b274509e631985ac848b0db412282e91cd109163bf836d04f2344412282ed06d20a3422a8fc686d30bb47a1877f0c6a0db413c8d110be61c5c1b4436d86da48e43bf436d80560bb41228d1106da0a3422b8fc686db0bb47a18d1108ae00aa1b4c4551cd10bb6872877e848b1dfc31a87cd0efe48e412282ec869703e433742ed9c9a394c22a8e44848b15ec31a85ef247239341a58e450e2e4e341228449006d091627f9353087a392211fcabb00d227220e6c63511e9070602d858281c704f4071847c831b00a40e04017931a13640528016826f4f9c1b48a6e817b17cc343870b0f1100de05e8dbb039a01643e780bd1b76073402c8845026e02f46dd81cd01ee08fc15e82a31f8a0a64815900d1e8215cc01b8e4b031a218a09bc1cd017a36ec07b8dab026e103a11fc635017a36ec11f80390d1a0634560423f839a02f44c88dba839b02f46dd82451e8203dc3db819b801e18ec8fe85b3132e28bc03c9111057a3a6441886e31151063605e8dbb048a0eac9b740bd80ce1b4405e9029048a0f3a05ec5a300ce0b3a059c4c308be3092030c06107f243f4048d1fd000501862ca90fd01220184420825b05f20baa048c63b0b6a18ec1fc806124760aac2ca825b028e0bf466d90fd000602cc8aa82f905da186c2d285470b42150c8c780bd007e03d4048899b058102f699a818d0efe0db40cd40b38b2a08fc2bb86b5094646f43b587c5017a02ca0cdc1cd266a066c0ed875926b50db62368a571e7507360e68f3b1e7e3cbc5f383a2839b44d46c387bf1fca24a4805419b85e2066c1b641c383860732232c21d01861c8432b443f998e4642200c9230ac23a941468ebc87db0f6c07e84bf098e347a1dfc1b314e5044e0899362867310fc84e84591de10a8621f909f08b23bca057d239269202bc150842521360ce495c8de4867309bc7b340af88ca02ba150d2b926ae23f41d2853f21ce00241df846508d645548f782a1080610041f68152854349ac212934911fa0fd41d2853f21ce00241df846506720a840e2907304de375a150c2a11ced0fb629587590f410a8670f826f1aa507be14781ee8413084428e414586be0ae205dc0bb04b504d623d8477028a4612093c49b231503ce468834e805b3d1c79e83e91c3100ae74a802d1d9e00ac09a8ec4805b00ac9a48ec480570e740798ed1005635940168ecf01e63b44015812681e703cc1048c971c0508261048e94805b00b474a40f38542380c079847f1d9a3b141f68d871d2911fe74a84e50c7611fa272cecf026b4ae409a447f8af2168498e8f0e81e73a5414980f31da10fae898883519e90a8623f83eb05ea) (ReplayFast.packedGroup 6 0x3cc08280ad1c0e02f47598244820b03cc3b38231018e01c424b85a70a56035c07b80f500d601a404b83890ba602c2079c7670462031c03884970b4e14ac07b86b90d820e5a06bc06901ee03d411880c701e601c40358ab1015a102c87d80d7000614ac29981f5005206146bb9349049e298422140d7881601c407a806900d603cc55890fb015a00a406b8105029216d45fc93710b6d05260828071046201a403580c701e62ac40fa80290ece04d42d382e3021e0f2a09ac071018e102c09a8516821f1d9c9a483a521ce1b0c2a0800b0fe20a241a2820c820b01c407a823100d201ac06380f3156207d42958533030a043c24b87190d5a0cc4082862900161b8a082c20d0052041419188fb032a0522087c06b00520b6415340f383ea08c407b80f30006043c0a989a523de0a9a0a9c0f701e6000c0fa810f269214bc8f782a717fe377463b871e821f00a403580691596102c08785a315662b0c49a8a04821f01a411880f501ee00a40358acb158203cc001815302d20c24205947f03ea0a642f6858115662b0c50282190bf60c9433d8955021e2b3465488a70a2630b42a4842882a705a44d285b517f231e2079c02900d603d40348acb1582102c0fa852b06720c240b4815310260b345598ac3140a03cc5674153846203dc07a80c700d20ce40df81690a6614ac56081f500e247bc15384970b4e10940b1815304de1bc219cc5330a5600a403580f500d22b040fa807106720d0c9a483470eee2fe481a81bd07e2186a1a3ca4921ce00243ee434380d603d407b823103ea00a4560852b067214cc03880c7062215843bb84970b4e1d0a19cc02900d248e42f98e0706221ddc3c4896483eb03d407b806900e20a642f6840b071207d40b485c51b1e000c2fa848126ae2fe41a18ac083eb03dc0fa838905ca35da0fac0f700d600a49ab81f50672000c39687350d4e0dd219cc02900d603d407b806915962b04205838900e207d400183091566281410c832512aa043c3b1892c83eb03d407b8ac1071214ac17281e7862231e4138856081e708643b8407b84d20d3c07988e280e31844306807103ce0a642f6807a83cf03dc038807700d21cf438582ab117901c607b82ab00ee079c295807123de07d428b90e7074a00342a1918b02c6054c6a2826f067107d607b807123de0aac03b82a71aed01c60f3852b01ea01dc035802900e207d41538cef0c950a9e07b8169010107d64af8231018e0a9c39b851710a207d4a3486d503c2339a038c07700e20b8c428407180d201c402485f280e300a403581e719de01c20f3c0f700ee000c20b81690a7906e65bb803680e30b8c0dc81e723de03e407480f500d601c429582f1158101c6240802900e20c440ed850d0e121c4c02484a30b16179c237820c83cf03e407480f500d600a4034824503864a748c090fb041a0d641a3840b178e2eac2f341c38dd609120dcc2dd00d60b8c240811701d203d401491ef24e228ac28a84e1003e04b40f381c3083a29cc26881b909461eb45a7911f0f4621c450d451585c647bc014852b083a12942348442883b03d417191ef24e203a40e185150a6629cc8f782e301ea00a49ca84a50886119c20e86e3048a17dc27b8b648a2b00a407a806b05c647bc9388a2b05ba120408b801f0262128c88f8b051b4a2c62166c7630a76102ca04871c803f00a40348a2b09c205743d187ff0a2a2d2c00f8b4c83eb05a40fa410382060b3231fc0ed0c7d13968b484e4895f0adc3ff8885095d18ce1e28e9708a63d5a1a1cd3506d60d0a314d0e70331188e36e89728a6303e4298841a8c4318ec51743118c3e0bc41888bcc8c3f008417845778aee46e230dd349205d181613386f68b1f0bac1a893448aef05c401d817502ee003c46483ff0f3d1516014858e835701e434e9111035512dea1e8f02896317442a2411b823638621c4c3890d6e0bd40484389856a0bd435b8388894f1dac92f4395887612c2059c0b300550cf65c28b4523be29fa0fcd34903f20e5435786a306790e562bb868a867b36cc01b844908a210dc6de8db9262e12dc30f84a683f315dc19e410b83f20e54085824882c747bc9ab820482ab055412240d99926058c0f4811701b2019c98545f9865e12743358c3b2802342c2a385a48be311b42b445ef89da435a09ac7670d0a125c09a87e70bcd17064b1895e864b2b0c3f98ab282d305a44f9428d80b6165a0b4c0e900d60a3403480ad15620b8c17283250f9a00a42f987110e0e1f5c0b486ad045209242f88aa4851b01ac03485f9061217541468acb249e2aca146c0690f9a17044e385ef00d60ae4155872f0e7a1f6c314802923fa02b44658d450df60a34a0f84550a5917be0348901130a4af4034872f0e7a1f6c0358c5d0bde012417188cc8bdf01ac39b80ad1bd117a655887dd02d109060a98293048117761c180c48b9f07ac2df45cb824a350a2d7c22d09324c2a049c0930136101a267c509099d16b615489870851168625b861e8a0f03b428345958052108a28dc1250a3511b6278846c8b1f0d7c160458389323382128c009002609443f0451d89ee1472262c1250de90cc62e7895a83371dbc014827b06621c9c00182b500f2066c8bc935711fe0ba408484c488eb03143b7822b030e0624014811d0b1e105423a85828b1f03141aa8189045607c463e81790ede))))) (q (q (q (ReplayFast.packedGroup 6 0x164457823b079609244fb92f5232e0aa42a58141097205ec8fe401d848e025c1308081003a018403580a9056a38ea054c24704c20184035826301520ad476e40a988a60ad4702406b9b92359c509406184c6098411d88571b99007604082471846007432582af00c201ac3f6862d0c7201e40544081812e098c130824701020f1405d8e0504760ebc07740bb90ae18ec2a383c50ca5025e05d80970476511413480c910ae3d4a064c0970476511413482470192215c07740c9812e08eca22826908b6215c75140bb9f6600aa054c86f0152119c2d040978c66158c7a7408180c20abc35885b306b601a43b2897500f22584316886e80c30abc03080970a8e0204a22825f1b22116c6b04081812e0204509409784d6099467b4081852a01c612f8d9a80c30abc3588071034e00ac00e806b00c201f403c812680e316d4157406b805603dc030c7ed08b63c2a024c8cf1b49011613f86e2803f007c17280e8803f0204030804506b20d7c024801f019203dc079809700060c24171806b017603e401480711c3a1a1442e848b041646c41bd8b2d10061ec460340bb81e603dc022809700060c8c040806100e20d241ac835f0092007c07a87090eb2169434180ba81eb032407a83f681e703dc079810500050206022804900e203dc0b487d70b2a000a030c0450092032407b80e905c6020404b80610d5603e63ac824880c303a407b82e301020c8c02280971c7e018411494690d0601141ac835f0092007c03880290692245c05d40e980e200a402280f70006025c254406b808a134406480f705c6020404b824880c3011404b8c44808b01a4030804500e22e0a030c045003e01ac03880291c3a01a45d88b4118861c94030404580d601a40748045003e03e422f84f123622d0a07cca6d236213b45394045803e00a4035804501f227fc538831709223692022c069008a2d5a07cc01f00d600a40388e1d01f201a4452852910a620149138b4681f300a464f40e9959e007c52c92cf10a62014687806b156501de4bb92cf10921eac27892cb05221fda030cb5f15922e1c54783ba808b01a45c591b109e229f200fc06100d603a407b80690ba603dc030800300e200a425480e9008a0894064806905ea28bc03b86bb1d521b640c28331041a007c61140e9808a018407a806b01ee000c240807101f10186172835d06ae0d8c171806102d20114064807101ee00a40348a2b09c234e40748bb117422d2c5ce8b35057a11dc369885709a20e045e7811481d3164424885271b4a21245a68b51164628742a6406185c605a406480690252215c35b80f506ae03a41aa80610fa2156c22983a080c31adc42b80c90492011411280f700d246042e490c1041a01843c083d5096a2932094c0f502d2032407b80bd06ba0b941428129044a077c0b480f706ae0b94142835d06c603a41068071069201a41aa918102d2032483c878121f215242a5812d0dd21c62096c955057904a60b480c917e207245d3907908e6092207cc24507b9025e024809701921ab4360875f0cd603dc07480f9030a1d641cb40978ebe012433580c901ee03a407c818502521b64384809682531d7c33580710052308200fc1fb025a120408b80f901ea01ac064807103b623ec0228311003d04560948f04821f0a4c0f280e5287103269ab80c901ee04540878169269201a409a814712aa231a0a3c3231bba105c035816900e20d2462294690d060d641b180bb81ee01a420681a30b3222bc07c80bb097a1b9209ac1152692043c0388029026a08a448f413580e200a448f811501920c8c07b810f269201c409a814728c6143486483c91a89051e09a811501924d240878ddd082e03dc0358071069201a40fd814708e218dc1b383c91a8a14046504147907a3bd41fd85ff099d04d607c80f5019203dc087816900e20d249a48069026a07ec47d8c73028e3bd445e414786ce209209ac0c92692043c08a832301ee05a40349463219222f208ac0c902d24d2407b935723de0a12087c071005212a40648323019202bc0358071069201a407c82b920f230542398719105a035c558809b07d9035e06b8428820b01c42af40c981ee000c0388029094202bc038834901924d240828c150c26439c1d28009001614fc2a083db01ee35dc07c82a304b6447c5e884c1123904160829357269201c401480690952439c1d28851077e0024005853f0a820a1c12e8ab0820b4d5c0578071069203249a48029223e051c5e881150cb212a42188851080e13041a540d78a7e0e92038c06b00e20ae2063cc2b0d0e0e2498240bd8f3a02b6025922e80e308c407b80f5018e02f42d980d700e201ac2058029020a000c2958533030a129446d889b048a02b4087844323de0904527410f80d24d5c1888d951175041617280bd01e70b8c15340bd81ae01c411880f701ea01ac20580bd000626940b480f3026a041408787010d6504d607b8071017a08c406380030ece169c3f386b30269043e0b48309020a1acc36785bb020a197426880690292043c5dd8b65076a2ce20a4c9531a0d043e08282930ee504169fd81ff052620ba079c231017a4d5c9a48ddd01ee031c001876700e201ac014806921ce043c00485e8817b1d9c06b8071018e03d4118852b092e169c05e839d23de4d5c91c842504820a845f540bd81ae03d4035802900d2) (ReplayFast.packedGroup 6 0x1642e182b905521df422e801102da1cec26a894d033e00f4012876504f618ec1b187b5080a139412d402586ba0044005848101160f741ae810480231df4111835d057201a4007805900ea061c008863b05de16743238057004a237a02bc77d044601a4007805906ba01d40c3863b05de167432382b901ca0aa445f83a7006e022c31a877f1319002e06a891b004a18ec31a856f00d244440058057116a0ae202dc67d0691009602c884500d20f1c31d808700d2016c02c82a32222009202dc00b0c7618d402c877d0e820b1488e803b0802016c23e82df04da116c377405b8016015e15980f68017246c3be800b02fa05c40378069257201e2005c00b01160d24303877d0c6a015c0b6810d01a61dfc22683510571015e02b808b01aa1df431a81f110d6024c4c392b9048a0d0431d88f480af035402b877c801703543be800b00af05dc02b80368017022c1a4806f0efa18d4054800b0efe100c968805b027a199c0c387b919920d1423582b30c020d9202dc05b0c7a165a054c069282901be95c806f0efa18d43bf80e501160d2406a822302c6002c96884030192024c05488f48193181c09281f10c7a03220b1c6350efe01bc02d80d501160d243be8223001e20fc6f0889d24e2100c049c73b0cce136401b406f8efa088c045834901aa01bc01b816d048a181c049810d01a60d5c141410d841a070c203406f824a120403781f10df225c203cc88908a2391202bc069007650543be8171007601a434e807900ae1204045800f12e24b2423c873d0d1210c426081970691035631d8087a572022c1a4877d02c603540b6817d021a141404383d11031021e04580690eca21a406a877d02c60434282850d0db613fc31a85e7126203240bb8349080e07f42c0828b091a021a086c08b06921df406a816306c61dec39d80d303a503560b1877d01161d9403488690692191c36491790576205406a886b080e0434111833f06c6022c00785030c1623a206ac6c91dda049494f80d482c7063c0b1887a831f022c3b280410efa058c28d86470d021a1c8bc8eed00d207c403c88ff2316132c514857c82c71df424d817701161d94034886900f221bc05a84c304da4632086c505096a03568bc876505761b2400785050c161e0c28640b58c960424059408b81164ae43be80d50a5632cc06280b50072043205ac08b0efa4ae406a816d0a5632cc0118535018a01a405a810d81ee187a06ac08b0efa12640bb876b257201a406a81990c5e01e443740d5811614ac29a92b90efa05dc24c816302da32cc01180c50c6a01a40c781090346246c56091111636035407282ff098e0a9408641a396360b7c101418f80d201e20b1c0690c960ec4059408ba57203140b1863b00d2102404580f7031e18d447a8b0a831f03143b580590f0a03da0b1c06900fa008c0a5911125721024045876b00ce058c31d8c2b0d961a0c1b782d482c7129c11680c50c6a063c93882b907b222640b1418f80d214e44ed41638a9230b42d684b082a72ae44e7880115b505264198364828f0a8c32d41419706050453e836310c22e2a0a0cb8309d646c2096c02913c64eb45c4821306322ff440187b1028207a409641418052278c27a930e826b028c953412d87322d82095c1910da613dc3a784830a4a45ec8db884b108e212405088390fde1eac97e91db0586111c8d1867f154104a626681290e962d140628b8882532d1c0628b8a824f03dc9dd410581ee33bc01482c081f329fc53b8a7b091222aa07bc0f901ee0c6467781251e42088c436848100461e9207bc0f91e420c24082930d0252447c1618cef024e138c07b87570f9251d45c640f781f20c24082812719de03dc0018cfd09020c6419e40f781f23c841848105261a04a488f82c3032201a407b94510ff61fbc19d86cf0d2233bc09d843505b5041608280f912e21e9418c80f882530c64598410581f23c8467786350612008c204940d024e041424a804723de00fc1b585610b661caa093c31914fd041603480f700ce28243c987ab01460c2495c8409011604ec21a807922221dac007886f024e0dac0bb8104824f008c116886d0822045c09584d1031e06da07ccf2119de04ec007863500d20c244eb80f9045a008c204876b14da0c14a0680a30b0602548888079086a022c95c812702ee04ac9d58411185a156a093c02314da08b40c3886f06d6041627a8c82812b01a44eb802314da028c2048b3b01de4a9c3c987ab060a160c3b5822d027618d424a8047022e047c8f7803f06b60dac12784f505da06dc0c7809481f301a44eb8b41043e1f245a280f9275214a4426879710921eac4258839167a3c84677940d020a29b44c08067016e029455941058cf2087c05184ef1412037c13881e903d61a6c0db844708c503e67908cef168250341848cc3261a2c845a087c900d2275c27380f914da260403390d7156503e64148ab281ef0c644f240f5824a10fa079c125176903be108821d14d903a625d85088193179c235828c81770c3497c4097865e025a054c2230df21ca204bc0a9012e1b2486f857f0756062204bc0a90af20ea404b40a9a692127401492b921ce4d5c004841b10d21d942028d76812f062498e861c8103275c18b89b880d725c424f803680c3185c48689090a9e272a00ec01d04763ab4030859f058d018600e823b1d5a)) (q (ReplayFast.packedGroup 6 0x147c4758da5017e136406480490276369424084c5003e1d7401388a309ae1344475812519c214dc5da8b5c8093147c1bc80d901ee012206cc68701b20c2431d80db925e191a06cc01f0eba009c27488a28193007c3ae802724ae147c1bc80d9019227d418b88eb19d1036628f837901ee0f2445140c9803e1d7401380c9131646c2064c0bf0612010400f875d004e495c00780db01b21a1c49780c881b724f407940d9861629a2064c7650d961b1c2d585a90c561b7c2fe40bf8082147c45184d1017e134c4514027804e279a05fc0f3079102ee1b1863b0d0a3114323862f06121acc45186db121d02d6011821d06f203dc1bf88030f32021c05a8b6716b604d453b40b5843a0dfc40187f90c6a12143f4865d0a760d6426d80b5164a22845ae40b58ff21e6405a8a7514f2346453540b5843a04d405193f3164d021e53f8b63026a2db2013c21d06f2009c51b816f00da16fc1bf880103d61ffc5b787a3081232dc0b04027810e009c184830b01aa2c541708981079246c45c3402796ca08741bf88030f3202d40138b86816b10240118b6f026a2a02054c5cf02c1021e0438b8d06f203dc0548b87091e3692054c023081228dc2df80c316dd021e5b28a8109ea08745b2837901ee0dfc40188b3150101e65b28b6313b62d6c2428c4e80df087c10b80ef1682008c511405793b6272c2f089e68053134c5bd84dd170d00060148a3300ae000453e835d017d00065658087171600a45198001035a046410784f701522d0c1a88b2f079e09dc57b82b113c6103c168806d0902036a02bc087171600a4519807900de000402b8a7d0232083c27b802b01522d0c1a88b2f23b61eb43d180b505d206c45ba40b5890e460a054c087171629f427b8acb0ea2007c1e689e280af2b2c0438b8b005228cc03c835d1686086405484fd00ad02a60548117005228cc037835d168608640438b8b0ea20dfc40187f900f200049818357092e2cbc00f8b7529522df40f0926b14aa02d2054c029146601bc1ae8b430432021c5c5875106fe1ffc3d18079000200ac0ed93030902125c0ae813316e9024e1c48280810f2b2c1af807906c62d0c0148a3314fa083c037800116c213d4053932b0f5a1ea43d5883910761ff41bd91e90d0e3414335839f092e15d45ba853b03262df2014c06f00f212740cd8079004629f401489e31686021c5c58d0f100608245b0408780f217e4037407980f22e0c043802913c6087c037800101260d745ba80a914f9021e064808701762e0c51980c906ba4e2453e40c981762e0c5198491283502ee05d8a33017e2e0c05d80871466032453e811909d6086c0dd88490f56476c49240c986ba28cc05fc317168502ee05d835d00f102ee5c1802913c6087c037800114fa01e40498b7501530d7c1a88b8b02562cba049c22b09361a14071407982822d0a037c093171201bc5a1875700f229f40008a33024e4b3408c831b060e00ac5ba81311d362c42049c07914fa01bc5a1812d16c101be03c8a7d012601bc519802913c60b44108800106f22e241af8351171604a4597865f0a3901be03c806f010d024e5c4807914fa2e0c247835f1716197c4ab8924810f0d7c5c54079971201e40118b83091e021c5c5836105a5021e5c4807900462e0c247802913c613a442f91a70da62d0c1a98b2e80f32e24519831d14664b341b18b8b171201e41ae8b4280f3197c51982b7043230143fe872310fa159c2798b60800300045c1838300f22e2424782d280f301e453e830900022e0c1c18b4323e2200c427832f06c628cc0dd8b8a80f30c240008b83070609345a1405796c2216c5be400180020e0c5a18057004628cc10c8363171648cc3ff87eb10721e8c18482e505c627ec1918b110262021c03c84810d82125c0268b75017619fc1238261088e14b203cc3631716008c519876725f6134403c408786c62e2c0118a33057e26d4225848100f1015e000838316860c2453e821306f61ffc3d1832f064628cc58881190262154c0434001971205a4172805716864eb4000836306b214ec53e8b7d16562b2c26f8a5d1c3628cc01489e280030b9416b8b891716197c00082e3057e03fc184805716860adc3ff888512fa25fc565809306ae008c5978a330da64b3410c8bdf070212bc33b86750bae177c3de82ca81270b941718b891716197c15f830900ae2d0c15b87fd10fa200c3d887ff110a4eb453e811909ee14843118973146610e424084850b1a08b44f181af01b22dd202bc32b06be0d7451980571715021e00f89e280f31d9c10c875106fe200c3fc87ff0f460f4c00f8b7d13c601b42a985bf02c210ec0f491f480eb007c20d406f9712015e53e8acb0e96197c08c888316c1005600a8098809f33bc1b68eb2804b03b445b401180160354008835d011600943be81250446013c1a6830e809f022c06a835d0022002c012877d11ce2ba455c875700d2273c31a8067257200dc0a992ff02da02fc060890715aa253454c92710622013c33e40258efa01a400580d5004a185c1ae823f0022022c092822300ae0d344ce40578016035404588e71b49009600580d506ba009446f80d501161df411181250022448c24f886c804b022c06a877d0016239c10f801106ba019c1c58da512061d541d9846106ae33ac4268ab70f2e19f407080c1152900461ae800f0c6a) (q (ReplayFast.packedGroup 6 0x11c2048b3b018601bc0248a2300da03843c987ab167201f402b8363168e2acc2f080a50c6a37046ad804101ed015e4eb8b39009f29b405184f5265501262ee8b390642022c04a4047803e013c184804701b209ec07b804906be0d440304049808e013c184827b01ee08ac317876d0276002c0c581e306060dcc2f340478032007c02389d71682012404e8ab2808f0d7430b801f008e015c4e58a591592243448485f106a22aaa02bc047003e015c53d89c3045e1d3c2f78a7280af011c00f805713c201dc1a889d480af011c2368a311a621e441a882b30fde2cb497b8af4808f011c1af8a36808f0d44027831d00ae2ccc0238b3080af013c18e8057159e011c5664057803e013c184840f09020d7c5408b8713ce064405083c91879013e0278019003e015c4eb8b411566021c04eca2300da0d8c5a3874f0bde2ce2043c04f0642036203fc0b91591015e1ae804f80ae09ec0278057064e1a1c020801f010e0a7412282b30c5e01fa043c04f00ae0c9c00f807d008222246a6405780ae007c027808714622e144f0806d14f6084405f87950f4642d45b9869100fa1db456480a1063e0acc31785e70c6a3534287841e810f0e0c11582b3010e2b2202bc04f003e015c53f80b7070608ac1598a59010f021c04e40b7803e270c10f822f13ea07b48a24057803e015c05b89b910e2279205bc057119e015c05c80a1042a013c05b806d146a0ecc4268797250e0acc50a40b78142085405b812f146902e600f89cb26ca2814566829d0eaa053202bc215009e007c0a5838304560acc02b884d0f2e021c04e89cb152e03041b780de813b08ac09d8383001609142e381e2810f04ec072809d0dad015e1c182b300ae085497740578902000c43f800b1319013e00c801f168229b409b8049009e1e5c42680870f92015a043c6870652038c24092ee80af330c8df404f803229b400f80491682275c59c80a311e207a413d87c9208d012600f801914da275c511806d0092282459c40498032288c5368b410f2e21349679145168e2d14023c63b18a5006600f83790092011c1848057010e07dc00c89e1146201b41fe80be803302ec2048379003e015c04381f7008e0c2400c837b10061e6405c804f0c9902e650480b880330de400f81f7045e006453a40bb803e015c04380470c6a270c4ed80bb064627943ab841313be0c544e540bb8646270c4f389b926222792043c321008d015e02383210092015c5af804900ae007c4f08a3100da15c4023830906462e145fe88030f3203740528ac880af011c184801f08120d8c02b8087019a02ec3ab802701b64bfc94a829c81b7015c10e8047061210241b180cd01762ff44018799010e030c516806d01ba029456140cd8646011a043c01f0c9a01ae5ac8d5116c9015e0238379003e0d8c4dc8219044e01f431d82b913ce276c18486351396015c42d933913be0bcc1548418808f01241bc8635003e011c34a875701ee01ac00880d9010e0d8c06689b904322ff43fe87d30c76272c02b8dc1206a09bc2b9809f052d033600f875706f21a5407b80db25fe19343ab83790d2a03dc97f801f019a029414e40db86f21a5407b821d17fa1ffc3d1840903d6030c516806d09260582043c01f13c215c4518894500da16fc3ff81eb0f460584240840e80d70de4023869501ee1d5c0358049003e021c92a80ed058608745fe87fb0fde036c53d80ef16d2030c4568ac881df08743038b5f014603340f4857b170e1d8432285e7165a1b3c48940db8812022c67e80da817f29ec5048b5e810f18ec04340b9a2a62d62043c01f00fa02e444486048103012c81a404f826a01b4516404780d601241bc801f009e27944f0804713b60204077404f80d6012410e808701b2013c5c28a3106c60c5c036863b170e12ac323875103d6166a027c08701b2004403583790c6a1dac20483630176010405f863b26d6013c0639357049e1f7c17481e0817f02fc51580ef80821dac31d80c70d8a14ac9ab8310817f010420483050ed618d430b806d0c76031c6da8d4d0d8a36fc295858526ae15846d980330ac902ee1bc80f7017d021e10e804906f202ec07780f7170a10241fe808681df01ac024837901c6120431d80ef146229ec18b839f079222441b440ef8eca1b142408041003e01f431a852b26ae079c1bc936b145629cc1cf889116c902ee1bc827b0175038e3b294a6808f12740458046817704ec31a80f701c501ae02483790c6a007c34380f7017604ec06c80ed00d6038e5c2822d011614640718b6281db036409d863513c208b4045851913b6038e0c5852b007e47bc178406b817603641bc868701ee1a44071840900d5036609d80d881c71a1c3ab80bb0d22007c06dc13b06f203dc1a4822d016a022c28c818b007e47bc295831100f103265168d03140902fe00f89e5171a46a46a88b6c81770de434380f70d22129434386910371012605d80490276036406d40bb817e369424080490192038a024c0bf1b4a1204024851f01da0ca405d891e81db0c84071c0bf14ca369206dc2210eba02fc1bf8803109e369424088a30092147c06480db0d2203e42ab84d881b7120406484d10ec2147c92a919501f6179c36d848f0959032631d8ee4817f0de418480f70c761a1c06d40498192012409d80bf0612036600893cc817f012400f875d004e) (ReplayFast.packedGroup 6 0x36c07c809b0ba233941748bca81f30e746bd802b1b6603e4060845b00c503e66d9802b192e115c6de40bf8baa04946bb8d7b017e039420f40bf9b66041c0928d7701f236f40ab810f00560f8422280bf1b6e0e346dc40f988ae112421e802b006e36e4078864f0272072c35e80f8821f361c6d941079b66370c5e5845b08aa113c0158dbd04ae00da06dcd4d1b3a35ec060888b06b60a641aa40c18baa18946a680db048e36cc019856b0746202440890eb0f1e041c1498cf50592210c06085eb0422314206dc5d50c4a35346d98d7b01b6041e0728d9c81b700cc0f74099827602dc0c14085810a006403a407795aa2b6403b89110ad22ab2042c35101320314042812f00f90216042810706a2026418082df01b5041e08e809081b714ac05785c08133041c072808506be0d7403782a90556094c04c813b05f20bf408780ed06ba324403780c504661dbc08985a712a2036c03e881b0ab9044e8fe8c91194e16d44aa8e111ca23a2c6ad814f0485026603782a906ba0d7c1a8810701ca03141198085041a026417d807d0aba284408780c51922329c07689551c22397c2228e78821f4d5c175409980de0aa4119820d0556041c41080c50ede026460a807c820f08cc3b7808512de01bc479809105520aac0b18185015e0662042ce9b010a031408781070259043e04280c501aa09ec2508002810b01d405b876f027a043c8f781130d0e0d54128835f06ba0b741748ca7272a36a4042836d0dc60dc409f886f0a56010e8fe804301b2290a089c075021e02dc252410f80ea042605b8090820f127c446803b223a264416e814281f3044c3728120817337646aa83e91bd902de171803e815702745b18757079a2b0201fc0b70a5600fa021c04907f21154162403f816e12742d980b7008602ac011803f01da099a021c0b7007e127408f91ef015633f4011831114e602e42168109231e15442a180430a762d945b184f7153902e68f782e9088502de11680ab02ce062a055c22d007602e40ba808b02ca00ec0bb822d0046041c05b925f00fa043c0b0911d00b2037c05581fd01f1043e0ba808b00fa00ec4c8808b01560d4409740f98a1606a425e8123021e03e205bc1fd02ea0634396872f0ec61dbc3b381450a5e073c7a58407029a016492191ef016e3c841884145811601f205bcb3900f20c645b1407b8302022a007c00f09020d7c301402980520b12007c35f06c604dc335875f02e602dc8fe84a1084605c402381450c12003c2f387591a521b6c171817d08d21f6444981e5055201ec3a0417d84820a847809097088e42c20b9c35f00ae0cbc09b8047028a002c304800f06b60394058417186be015a0b7c22300464fc20b6c1690825049635b81f8807f049401f4147875a37ea09cc1f302e5049e31a942881e71d9420240dd8c6a049a037c0c506a900a6200845b0091005e0118223070600a40e481dd065e01bc1a4860706420d8c1ab82b901a620cc0bf86f9027218f431d8017080e19f421485590e3d005e410840d002e1bea037c029039205ec1c180230692034c15c405b8c7a18c2014c02306c6023c09283830612088c09b81df033a0c84172806f1b420fe431d81470052016c6a2803d049101be09283090706088c0ef819d065e1f240798e7106fa1fec3f7802705ca04dc06e8b8515922cb45bd92490c7609d4014806f1c61037607988eb09ae2d7202dc1250706088c1ab80290b9602ac0ef80dd00b2016c15c402987060d5c1908309090208ec04780f3005204dc38683f9028e35120b1c18517a105862a291fc82a718d41e0410d821a2b3209bc63500e9044624e85470311042e51b806d80da029a047c1610e9231cc30480e3070632440e381dd03a218f4020811102a605fc37c898706ae0b941a4808f0b32117409b810a811f045c04785b882a705840a98c7282231d24020863d02c231cc1c18c91066604440a9c0d3069104463a48c730c120e0c08882f305ee054a0b0c74907063244011804102bb00641994153822e023c371404f8096429a00fc01f009d009e00f802680f3007c03c414d803e15da0a0c01f035504f600f83b8826f007c1bb4017803e005a09ac01f07d504be00f84c8801f003c1f940eb803e03aa032c01f00c904b600f83e68257007c1de4129803e06ba090c00f0241049e00f8a06822f007c354410f801e2312086c01f070903ee00f880681f3007c4f740ef803e0a6a076c01f1111039e00f8c3881c7007c48540e1803e193206fc01f2221037600781a081b7003c47440d9803e0a72066c01f295502fe00f8a548177007c4dd40b9803e1a7205bc01f0469029e00f89e6814b007c4e5409d803e276a04ac01f13a5024e00f89e8810f007c4f2407d803e105203bc01f139901c600f89ea80df1d0434b804880d309bc7e4828f2069018e6bb838900c6370c0388d8a80c750fc25b4061812606c202bc01f0581013e23d931b014e0c644e040498dde0f94477404780d223e200cc0470bba18ec00f8019008e012403e84091676275c511806d018601bc07087950f961e448a1805700c20c243c987ab1672018c0278b47156618d403b85e11b11013e5118363009d01de131933901ce43ec0254063967218d46cc82731566178408788f9168d018631a824705e63334577825315660174151806303c9015e00f801913ae)))) (q (q (ReplayFast.packedGroup 6 0x9c10080270022102404b849e804f005400382cf002210242504015802a0cbc19680110c761024184800515922b046d083dd09da120442e8e2f004d00961bd88030f323694460915d012500560088409000a0c245648ac100fe005400b8088802b0c241c18da08027010431a8c5e802300145608005014a001456183490ed6004400283c300322a841038a97019a0054012940907ae004c38f40259566030c0b68465159e03bc3a880230b7e032200ac34921f618ec0668609000e010408b8d1f01961bec2c480cf01de04840f04011800e0d240628015004a000c24e801100323aca008c00700c600440704025800e00541ad82ed069203143b58025006a33f4116803f1312468449585a7020a16ec0594025800e0d2406280050079005600c8349004a015400a80c5000e001450b802a80ab001c01a91ef045a468406b4015800e000c1a4863b004a0bb43b5836b23de14d49ab82eb00aa28040d4801480ab4d5c00380410dca077c079810d0c0900f63bb802b81b2018a00fc0410c6a079a00ec4330005001600380050c6a010431d80b1003a007a010c635008201242298e30803f001431d801f0c6a01040f2874105c60b9413784010092111c3c3836708b20fe200fc0050c6a010417182e50051001644e82b3003e008487d80072302001437381a907fe102463f86350c7625ac02d8025005600f4342805506b2396c02f8026807b001c01e8055802e03b201ec33318921032015c17f0d5a12a2012c00706b5007e01090fb000e460400286e703520ffc204929d113a0c2400182b3003e1b644b58d76803f001c184800309521d4c0b7801f28160432010c007008218ec4b586fa8023001c020863500c6046c31d826f2789002e0d2859304a9001e020863500ce037c008802b007a00740058055000e49c4188802501fa00841f78019073618f447f40558016007404583490c0e0044015803d00760edc020805505661db404292f506a212cc17583890399015600e80d501ed014e87b8b5e801700740058ac0808f1144003401d802200ac01d803d06120b9400e402b8c76447402c80410c2e439c0298065001600ac1af8a5906a2073448a80768057447402a91fd00a60d2402380690dd6189c03280d50016019c07b80070056115c6d04069a23a016402a811680cb014c1a4911d00aa011c02c91fd02f60e0c375811680a7022c63991fd00f6447402a808b02f601641db85230ed6497c11685dd00a613ec9b94053a23a01548fe8be90281011e30381c08083246c0204011a3fa005c0084027968e2e1c3ae80268083023c020800324d60d6c31e8047013e18d402980c5081214ac07180f7003204ac38f85cd070d014e648835d01ee000c1ad82b9054618ec240804700c618d41ee8cd500d23d1c2f0810080a3369403240399a8e0fa46bf403783ca023c07c4035845a0262019cd5d028e0a4c6c5403186c60d2456f87ba805f47f4031402180620914046802f004238641ce92711b0d00c6072808c805f00bc04d82a300a231ec7288031000a006431e86e7034900be0178e191c9e38dc12280211ca216f40188617003218f42f2826f07be018c06f80fd11fd0086010860480631754727807500620f7c30291fd19663652018c0750a6214ac01b8031067e10dc7244031806e113c729402f80663482012c2b500c5001e03182b5017e018c0038e451e7640441d382631f19001e02980bf00c60e440038fc3004a00bc06d90131f863cec722803106aa185c0f7402f804a0e44188802f06aa0ae439f808b0c7a0d7c02c80e900e500be0088354804b036c80983911c8a030479d4007884e02fc0318025000e3f0c4b5873e800f3cec1c88e4501b6404c7f280dd007600ac89087c70f1a1efc87580ff00622a4c8088237010616f467a8299005e3e342c38035000d00be14c847d23f9001e0178006806b1f8c1c986490206203419a91811f85009605f806300723cec549900900a639140688fc301d644d401a802481d702fc72287bf01d63242012c025005503ae05f8063007200448758881053223b2068cfe500723cec549863f0a0e00ac0d680ff01a2052c0754053817e036c85f80531f86039439f4053817e3cec06d9013152644843df87c321d6219c09a4007a016403c0bc84b5200e0e3c2c2800710aa014c3218f8d202a4bd411c944281bb264439f40db8d420374722403980721a840aa40398496183c01c8614817f4ae4031c0631b6602fc91c8dc0817f02fc6bd40c18532222a05fc0c1020e353401885d501f215b40318db31b86043c01588770f7e1f1c3e190ef0f1a219c0788dbf0e8a02fc6ce888b0eea0a646de91191b6a161432080da817f03c405f410f80c636cc6e181071a9a175407c856d046e4cd46df8745147e1efc16e80bf1b4e367432185bd11160a6488c93311b69041e031926b1b6503e60318db311861b3420f402f87e200ba06dc0db1b7103c603193491b65036e1b386191b6d030603193571b6502fe0728744805f06cc017869880c7018c6e080c1017e370c09b852b020d030605f8dc308aa36f205fc06302a63702031c39d01b602fc6de8d7b0182115403140db81f2075c0788002817f02fc06d8db7073a35346bd80c1038a0d6c1fa807c817f03e405f8dc303b2041e2278036817f0e7432e80bf1af6030403140db873a) (ReplayFast.packedGroup 6 0x7c32e800b01ca203c4c8803b0051007e004801d00160084072801b0092007c1c4874104da005c713400980160c240b480090546007a010c00b0042008c07282e90091008e0728005003a049c010800b000e2654001835d05d200444cf402180460b7c0104023803a002c65380e500910086175800706ba001400180e50712002c00d80110e81007e25f800680370074653400b80163242007c4f9041221e444b922080170d7400340038706003c005801b01220e0c119876f018e0624435800303e2019c365917912560b9c21580468037002c1c181088017002c1c18061093a4cf2007c00b0706018404b933d07060ab2005cc7d19660e0c3b78061003a0d7403783510036007c0ca8b53272a003c3628a4910a219943ee867d0015003e13c9335001e18848c782890085007e00d838300c2007c9a4842f12bd007e00d838306a201bc65982330ede1b14340895906ba47f4970847f0b1e039c152820512be036491c88b080370e0c037823300c24d5c1c482e90036178c069800a803b0d7c003401ba31a130c13680b280330e0c0034017802a176c0004015800e003600b8b87002a28dc0118a81014e2b3c050832b016e0214653800d19222c547288475062612745c64015802a0d4400c4015802a0c240a58091063a2e3400b8b87002a0c240308b7902662b3c00d8a8109020464599801b150206440538217029602840da87ad0f46042c0ad401b86ba00660b58015802a006c00c8323014e000400e8b470f36052c08587ff0f46005458a81310aa6005c5c38767014e00043cd88030ff2120411e8b6501462a041e9930306ae2e042688395166500761c180188037124c5c64015829601b4017838300da029c0008b470eb6005200cc06d053e018a00bc51f0009005610c801e8007000c088400180060002009c003159500460018128801f000c0d3400d80062552005c00300f900260018354800f000c02b400580ea000e02080030c76002c24080090642001c00b82e322e618f4006800524be08b4384892b001d00160048003002e001c190863b000a01041a48599001f03b437d400d800600241c1800d002e33a40018009002e0034539838316720cbc005848124be1344055400d801a000c17182e5000e002c31d8005008218d437d933907d233cc5f78453001d0036003800300120b8c172832f01ca004c00680111599004e0208007000a18d431d8003017a002400b80ed037900460058481008218d40108400801b002c31d8005008218d434b800f001a09bc0098e28801b010431a80151ab9002600c863b0eca002c24080030c6a0104008800513f602f49ab86c30d0252548738009001a22bc8c58420803347f400588cf0032000c005848116ee338449b40198c7610240088005008218d447e80bc80232b040708a2b000600448fe801902ba18ec3b58b3900060c2410c80410c6a0dec3ff87a305ca00cc005848117fe525458b845302b1006631a8003061247f401b80e505ca002c240863b0032525448b40198b622e5200ac3e9028d004e1f48f7c801f1554844400b800a18d4020800b0032000c2ad823b0c7602f2005c003004a002c11d8321003218ec007852b0026439c58083a4801f000c00a8c728017006431d80050c6a47f4005862f0c7a000c007838305ae12a429a8333015e0e9425286fd0a7e01740b1400f80060cbc00c801d004a004400186ad0eca016c1a48005008218d4191800f0b3231cc60a80d30f02005496880451026006c19b8148803b001400c801d004a001c31d8003000a010431a8497049e439c1d280090a7e4cf4009832304b5009600380190c76001431a800b809e002c13780410c6a110200ec0410c6a127404b855a8033000c00c832f00060e0c59c801d0eae2d8a00ec019003a009405b80070b5e10240018383167202d404e40258032007400380b700060e0c59c83090b5e01e200ec0030706009a00cc011003a006453980e106c628ac00183091672086404e8ba5003f0dfc3ff87a30151007600c8a7301c20d8c5158003061200740388011167208643a8837f0ffe1e8c026832301290076001801d07062ce200ec01d003229cc07083630812000c184806a803b0044515800306122ce40288b3901f628ac00183090049006651580bb0022038459c8003061204643d3815e80230e0c001c005000e0d6c00180190691000e003801104fa0314001852b0a6a007403180e1007e02cc0c181390c9500769b5849d006a2c6a001c007000500460038005008218d4008927100c64d24016826f0101005600280af182a0d22008c005008218d400880150c7602b200cc0190b31004600882712692001c00280410c6a012c47b8f78802b09c4008c007000a010431a83e3269223dc020863500723622005c0410c6a02e2002c63b002a001c00284810005001600a800706b6007400280150eda0acc042800a800b004420480050c05007600a8007003a007c0028ac0804f014c59c401d804e00442048015000e181c6bb82cf23de4d5c00e81d503921b9401880f327e100760088015000e35dc2048607000a010407a863d005619841598965003900ae9ab81510951009e00a827d002210240038005008218d401386051aee0b3c8f7802b04b20fc408a81b314b100ae05783670a1a439c5e887610e12002438f4027802a)) (q (ReplayFast.packedGroup 2 0x400c80070006007400b801b000a16cc1cd40018002001c1af80070036001400b80090a220ad41cd4009802e001c00d800507062aa2000c00b00122e1400385b30706021c000800506c2043478d8a4a80172e14043800124160052004cb8509ce2d8a002c01b01ca002c00f8009000a001c001894e803f) (q (ReplayFast.packedGroup 1 0x1c009801d001a0294560874d0bb2003a000c001003a005a000c0010d2a16cc00d800511a6001c00086950b66006c1c1835d206a00446488e508003) (ReplayFast.packedGroup 0 0x4003835d14b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33083 : (runProg 6 (evenMask 217) (s33083,get4 s33083 0) p33083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33083 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7629,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4939 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),Z6038,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),Z6886,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3854,Z7812,Z194⟩,⟨Z1065,(R (R Z5156 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2242,Z6260,Z2242,Z2242⟩,⟨(R u127 Z3045 127),Z7029,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4263 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R Z5589 u102 102),Z1389,Z1389⟩,⟨Z2390,Z6596,Z2390,Z2390⟩,⟨Z3209,Z7168,Z3209,Z3209⟩⟩,⟨⟨Z611,(R (R Z4580 u36 36) u100 100),Z611,Z611⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5782 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2593 u82 82),(R Z6758 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3351,Z7302,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7673,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R (R Z4992 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2086 42),Z6110,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6912 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3885,Z7843,Z261⟩,⟨(R Z1154 u24 24),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6314,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3096,(R Z7049 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u90 Z491 90),(R Z4296 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1423 90),(R (R Z5653 u36 36) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2475 u40 40),Z6674,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3234 63),(R Z7190 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u42 Z1730 42),(R Z5813 u102 102),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2645,Z6788,Z2645,Z2645⟩,⟨Z3432,Z7361,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7743,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5042,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2143 42),Z6168,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2920 49),Z6945,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4036,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨Z3117,Z7097,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1479 94),(R (R Z5713 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2526 113),Z6708,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7233 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z4757,Z702,Z702⟩,⟨Z1817,(R Z5964 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6827,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,Z7422,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7765,(R u65 Z128 65)⟩,⟨(R u20 Z973 20),(R Z5085 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2204,(R Z6216 u82 82),Z2204,Z2204⟩,⟨(R Z2987 u26 26),Z7000,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4126 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),(R Z5406 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2356,Z6548,Z2356,Z2356⟩,⟨(R u127 Z3163 127),Z7136,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,Z4484,Z590,Z590⟩,⟨(R u94 Z1542 94),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2542 49),Z6732,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7278 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4864 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1930,Z6010,Z1930,Z1930⟩,⟨Z2773,Z6869,Z2773,Z2773⟩,⟨Z3543,Z7487,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7644,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4944 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2064 104),Z6062,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2841 127),Z6895,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,Z7816,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z5179,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2248,Z6274,Z2248,Z2248⟩,⟨(R u127 Z3056 127),Z7033,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,⟨(R Z2398 u102 102),Z6618,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3213 94),Z7172,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z615,(R Z4600 u102 102),Z615,Z615⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5786 u36 36) u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2607 49),(R Z6762 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3372,Z7322,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z7679,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),Z5010,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2121,Z6124,Z2121,Z2121⟩,⟨Z2886,(R Z6916 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z268,Z3950,Z7847,Z268⟩,⟨(R u88 Z1161 88),(R Z5352 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6340,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3105,Z7053,Z3105,Z3105⟩⟩,⟨⟨(R u90 Z502 90),(R Z4304 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1430,(R (R Z5666 u36 36) u100 100),Z1430,Z1430⟩,⟨(R Z2479 u40 40),Z6682,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3247 63),(R Z7198 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4700,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5857,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2678,Z6808,Z2678,Z2678⟩,⟨Z3451,Z7376,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7747,(R u1 Z91 1)⟩,⟨(R u20 Z922 20),Z5049,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u42 Z2147 42),(R Z6176 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2932 49),Z6976,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4060 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1254,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1254,Z1254⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨Z3121,Z7112,Z3121,Z3121⟩⟩,⟨⟨Z562,(R (R Z4432 u36 36) u100 100),Z562,Z562⟩,⟨(R u94 Z1483 94),(R Z5719 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2530 113),Z6715,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7237 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z707 94),(R Z4788 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1875,Z5972,Z1875,Z1875⟩,⟨(R u113 Z2738 113),Z6843,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,Z7431,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3816,Z7773,(R u20 Z149 20)⟩,⟨(R u20 Z980 20),(R (R Z5117 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2219,(R Z6226 u82 82),Z2219,Z2219⟩,⟨Z3002,Z7011,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4142,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5413 u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u42 Z2360 42),Z6556,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3175,Z7150,Z3175,Z3175⟩⟩,⟨⟨Z595,Z4504,Z595,Z595⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5764 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6740,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R Z7282 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4872 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,Z6018,Z1934,Z1934⟩,⟨Z2781,Z6874,Z2781,Z2781⟩,⟨Z3561,Z7588,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7649,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4950 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6082,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6899,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,Z7835,(R u65 Z227 65)⟩,⟨Z1086,(R Z5314 u86 86),Z1086,Z1086⟩,⟨(R u42 Z2255 42),Z6282,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3063 127),(R Z7037 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4277 u86 86) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),(R (R Z5614 u36 36) u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6654,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3218 94),(R Z7179 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4620 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6769,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7339,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,Z7683,(R u1 Z41 1)⟩,⟨(R u79 Z793 79),(R (R Z5017 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2134 u106 106),Z6148,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 Z2897 104),Z6927,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z284,Z3992,Z7851,Z284⟩,⟨(R u88 Z1216 88),(R Z5360 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨Z3109,Z7062,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z518 15),Z4324,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,(R (R Z5670 u36 36) u100 100),Z1439,Z1439⟩,⟨(R u104 Z2495 104),Z6692,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3251 127),(R Z7217 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,Z4716,Z682,Z682⟩,⟨(R Z1786 u36 36),Z5870,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6817,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3456,Z7390,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,Z7757,(R u1 Z103 1)⟩,⟨Z960,Z5054,Z960,Z960⟩,⟨(R u42 Z2151 42),(R Z6194 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2952 113),Z6980,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4084 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),(R (R Z5384 u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2348,Z6480,Z2348,Z2348⟩,⟨(R u63 Z3127 63),Z7116,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,Z4448,Z580,Z580⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5724 u102 102),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2534 113),Z6723,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7253 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4797 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1911,Z5990,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6847,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,Z7476,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z172,Z3827,Z7804,Z172⟩,⟨(R u20 Z990 20),Z5147,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z7015,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4160,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1366,Z1366⟩,⟨Z2364,Z6564,Z2364,Z2364⟩,⟨Z3194,Z7160,Z3194,Z3194⟩⟩,⟨⟨Z602,(R (R (R Z4553 u36 36) u100 100) u102 102),Z602,Z602⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5774 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6745,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3316,(R Z7286 u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z742 79),Z4899,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1944,Z6025,Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),Z6878,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3591,Z7593,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z7662,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R (R Z4981 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6096,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2860,(R Z6905 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3879,Z7839,(R u65 Z238 65)⟩,⟨Z1129,(R Z5323 u86 86),Z1129,Z1129⟩,⟨Z2275,Z6292,Z2275,Z2275⟩,⟨Z3087,(R Z7044 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u42 Z472 42),(R Z4282 u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u20 Z1412 20),(R Z5621 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6662,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3222 94),(R Z7184 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4640,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5808 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6777,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,Z7354,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7687,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2139 42),Z6158,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u88 Z2903 88),Z6936,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4012 u36 36) u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5369 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2328,Z6436,Z2328,Z2328⟩,⟨Z3113,Z7070,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z543 79),Z4340,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1465,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6700,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R Z7226 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4741 u36 36) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1812 u100 100),Z5956,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6823,Z2700,Z2700⟩,⟨Z3464,Z7395,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,Z7761,(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2155 42),(R Z6202 u82 82),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2958 113),Z6996,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4100,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1317 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2352,Z6536,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z7132,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,Z4458,Z586,Z586⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2538 113),Z6728,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z7267 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,Z4855,Z715,Z715⟩,⟨(R Z1920 u102 102),Z5998,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,Z6858,Z2767,Z2767⟩,⟨Z3538,Z7483,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3831,Z7808,(R (R Z190 u84 84) u100 100)⟩,⟨Z1038,(R (R Z5152 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2237,Z6248,Z2237,Z2237⟩,⟨(R u63 Z3024 63),Z7025,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4180,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1381,(R (R Z5471 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2368,Z6584,Z2368,Z2368⟩,⟨(R Z3201 u30 30),Z7164,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z607,(R (R Z4572 u36 36) u100 100),Z607,Z607⟩,⟨Z1606,(R (R Z5778 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R Z6749 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R Z7290 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),Z4916,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),Z6030,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z6882,Z2806,Z2806⟩,⟨Z3613,Z7611,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z7631,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4941 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2010 104),Z6040,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2834 127),Z6889,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,Z7813,(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R Z5160 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2243 42),Z6262,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3049 127),Z7030,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4266 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z5598 u36 36) u100 100),Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u106 106),Z6600,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u94 Z3210 94),Z7169,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z612,(R (R Z4584 u36 36) u100 100),Z612,Z612⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5783 u36 36) u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2594,(R Z6759 u82 82),Z2594,Z2594⟩,⟨Z3352,Z7304,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7674,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),(R (R Z5002 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2090 42),Z6112,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6913 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3886,Z7844,Z262⟩,⟨(R u88 Z1156 88),(R Z5346 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2291 u106 106),Z6330,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3099,(R Z7050 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z496,(R Z4298 u86 86),Z496,Z496⟩,⟨(R u90 Z1424 90),(R Z5654 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2476 u40 40),Z6676,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3237 63),(R Z7192 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4686,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1735 u36 36),(R Z5815 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2647,Z6790,Z2647,Z2647⟩,⟨Z3434,Z7367,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z7744,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5044,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2144 42),(R Z6170 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2921 49),Z6970,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨Z2340,Z6454,Z2340,Z2340⟩,⟨Z3118,Z7106,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z555 79),Z4424,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1480 94),(R (R Z5714 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2527 113),Z6712,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7234 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4758 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6828,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z7424,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7766,(R u65 Z129 65)⟩,⟨(R u20 Z974 20),(R Z5086 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2212,(R Z6218 u82 82),Z2212,Z2212⟩,⟨Z2992,Z7001,Z2992,Z2992⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4128 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5408 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2357,Z6550,Z2357,Z2357⟩,⟨(R u127 Z3164 127),Z7146,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z591,Z4492,Z591,Z591⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2543 49),Z6733,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z7279 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4865 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨Z2775,Z6870,Z2775,Z2775⟩,⟨Z3553,Z7488,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7646,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R Z4946 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2065 104),Z6064,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2846 127),Z6896,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7817,(R u65 Z221 65)⟩,⟨Z1075,Z5183,Z1075,Z1075⟩,⟨Z2249,Z6276,Z2249,Z2249⟩,⟨(R u127 Z3057 127),Z7034,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1399 20),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6620,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3214,(R Z7173 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z616,(R Z4604 u102 102),Z616,Z616⟩,⟨Z1659,(R (R Z5787 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z6763 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,Z7331,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7680,(R u1 Z38 1)⟩,⟨(R u79 Z790 79),(R (R (R Z5012 u36 36) u100 100) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2130 u106 106),Z6130,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 Z2891 104),Z6917,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z270,Z3980,Z7848,Z270⟩,⟨(R u88 Z1162 88),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2295,Z6344,Z2295,Z2295⟩,⟨Z3106,Z7056,Z3106,Z3106⟩⟩,⟨⟨(R Z507 u106 106),(R Z4306 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1432 90),(R (R Z5667 u36 36) u100 100),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u104 Z2491 104),Z6686,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3248 127),(R Z7199 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z4708,Z669,Z669⟩,⟨(R (R Z1762 u100 100) u106 106),Z5859,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2684,Z6810,Z2684,Z2684⟩,⟨Z3452,Z7385,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7754,(R u1 Z92 1)⟩,⟨(R u20 Z923 20),Z5050,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u42 Z2148 42),(R Z6182 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2940 113),Z6977,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4072,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2344,Z6474,Z2344,Z2344⟩,⟨Z3122,Z7113,Z3122,Z3122⟩⟩,⟨⟨Z565,(R Z4436 u102 102),Z565,Z565⟩,⟨Z1490,(R Z5721 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6716,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7249 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R (R (R Z4789 u36 36) u86 86) u100 100),Z708,Z708⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u113 Z2739 113),Z6844,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,Z7432,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3817,Z7774,(R u20 Z155 20)⟩,⟨(R u20 Z984 20),(R (R Z5128 u36 36) u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2223,(R Z6228 u82 82),Z2223,Z2223⟩,⟨(R u90 Z3004 90),Z7012,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z390,Z4144,Z390,Z390⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5414 u86 86),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2361 42),Z6558,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3177,Z7151,Z3177,Z3177⟩⟩,⟨⟨Z599,Z4512,Z599,Z599⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5765 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6742,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R Z7283 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4875 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1941,Z6020,Z1941,Z1941⟩,⟨Z2790,Z6875,Z2790,Z2790⟩,⟨Z3575,Z7589,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7650,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4951 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6088,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2852 127),Z6900,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z7836,(R u65 Z232 65)⟩,⟨Z1095,(R Z5315 u86 86),Z1095,Z1095⟩,⟨(R u42 Z2258 42),Z6286,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3068,(R Z7038 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4278 u86 86) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1403 20),(R (R Z5615 u36 36) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6656,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3219 94),(R Z7180 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4628,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6774,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,Z7340,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7684,(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R (R Z5018 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2135,Z6150,Z2135,Z2135⟩,⟨(R u88 Z2898 88),Z6929,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z294 u86 86),Z3998,Z7852,(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2319,Z6412,Z2319,Z2319⟩,⟨Z3110,Z7063,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4330 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1445 u84 84),(R (R Z5671 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u104 Z2497 104),Z6694,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3252 127),(R Z7219 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨(R Z1788 u36 36),Z5871,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6819,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3458,Z7391,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,Z7758,(R u1 Z104 1)⟩,⟨Z961,Z5056,Z961,Z961⟩,⟨(R u42 Z2152 42),(R Z6196 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2953 113),Z6981,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4086 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2349 42),Z6482,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3128 63),Z7117,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,Z4450,Z581,Z581⟩,⟨(R u94 Z1529 94),Z5747,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2535 113),Z6725,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7254 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,(R Z4829 u102 102),Z712,Z712⟩,⟨Z1912,Z5992,Z1912,Z1912⟩,⟨Z2750,Z6851,Z2750,Z2750⟩,⟨Z3528,Z7477,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z178,Z3828,Z7805,Z178⟩,⟨(R (R u20 Z991 20) u24 24),(R (R (R Z5148 u36 36) u100 100) u102 102),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2231,Z6236,Z2231,Z2231⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z394 104),Z4168,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1375,(R (R Z5465 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u42 Z2365 42),Z6566,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3198,Z7161,Z3198,Z3198⟩⟩,⟨⟨Z604,(R (R (R Z4556 u36 36) u100 100) u102 102),Z604,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5775 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6746,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,(R Z7287 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4910,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1948 u40 40),Z6026,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6879,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3594,Z7594,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,Z7663,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4985,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6102 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2870,(R Z6907 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7840,(R u65 Z239 65)⟩,⟨Z1141,(R Z5326 u86 86),Z1141,Z1141⟩,⟨Z2278,Z6304,Z2278,Z2278⟩,⟨Z3092,(R Z7045 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z480 u26 26),(R Z4284 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1413,(R Z5623 u102 102),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6664,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3223 94),(R Z7185 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4648,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6778,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,Z7356,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7733,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5025 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2140 42),Z6160,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6941,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4016 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5370 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2329,Z6438,Z2329,Z2329⟩,⟨Z3114,Z7079,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z544 79),Z4352,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1470 u30 30),(R (R Z5709 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),Z6702,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z7228 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4742 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1813 u100 100),Z5958,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),Z6824,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,Z7396,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,Z7762,(R u65 Z118 65)⟩,⟨(R Z967 u84 84),(R (R Z5079 u86 86) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2156 42),(R Z6210 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2961,Z6997,Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),Z4106,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1318 90),(R Z5393 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u42 Z2353 42),Z6538,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3153 127),Z7133,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z587,Z4462,Z587,Z587⟩,⟨(R u94 Z1536 94),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2539 113),Z6729,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3273 63),(R Z7269 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1922 u102 102),Z6000,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,Z6860,Z2768,Z2768⟩,⟨Z3539,Z7484,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3832,Z7809,(R (R Z191 u84 84) u100 100)⟩,⟨Z1046,(R (R Z5153 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2238,Z6254,Z2238,Z2238⟩,⟨(R u63 Z3025 63),Z7026,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨Z1382,(R (R Z5472 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2377,Z6588,Z2377,Z2377⟩,⟨(R Z3202 u30 30),Z7165,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z608,(R (R Z4576 u36 36) u100 100),Z608,Z608⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5779 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2572 113),(R Z6752 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R Z7291 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4917,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),Z6032,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),Z6883,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,Z7620,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7632,(R u1 Z15 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2013 104),Z6054,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2837 127),Z6891,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7814,(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z5161 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2245 42),Z6270,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3050 127),Z7031,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4268 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z5599 u102 102),Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u106 106),Z6610,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3211,Z7170,Z3211,Z3211⟩⟩,⟨⟨Z613,(R (R Z4588 u36 36) u100 100),Z613,Z613⟩,⟨(R u94 Z1645 94),(R (R Z5784 u36 36) u100 100),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2597 49),(R Z6760 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z7305,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7677,Z35⟩,⟨(R u79 Z786 79),(R Z5003 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2099,Z6118,Z2099,Z2099⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6914 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z263,Z3922,Z7845,Z263⟩,⟨(R u88 Z1158 88),(R Z5348 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6334,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3100,(R Z7051 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u90 Z497 90),(R Z4300 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1426,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1426,Z1426⟩,⟨Z2477,Z6678,Z2477,Z2477⟩,⟨(R u63 Z3238 63),(R Z7196 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4688,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5816 u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u20 Z2665 20),Z6791,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3436,Z7371,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,Z7745,(R Z87 u82 82)⟩,⟨(R Z889 u26 26),Z5046,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u42 Z2145 42),(R Z6172 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2926 49),Z6972,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4048,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1247,Z1247⟩,⟨Z2341,Z6456,Z2341,Z2341⟩,⟨Z3119,Z7108,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z4426,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1481 94),(R (R Z5715 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2528 113),Z6713,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z7235 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4766,Z704,Z704⟩,⟨Z1873,Z5968,Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z6840,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,Z7429,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7767,(R u65 Z130 65)⟩,⟨(R u20 Z978 20),(R Z5087 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2217,(R Z6220 u82 82),Z2217,Z2217⟩,⟨(R u90 Z2995 90),Z7006,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u88 Z382 88),Z4132,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5411 u86 86),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2358,Z6552,Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z7148,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2544 49),Z6736,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R Z7280 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4866 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,Z6014,Z1932,Z1932⟩,⟨Z2776,Z6872,Z2776,Z2776⟩,⟨Z3559,Z7568,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7647,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4948 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2066 104),Z6068,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2847 127),Z6897,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,Z7833,(R u65 Z225 65)⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨Z2252,Z6278,Z2252,Z2252⟩,⟨(R u127 Z3061 127),Z7035,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4275 u36 36) u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5611 u36 36) u100 100),Z1400,Z1400⟩,⟨(R (R Z2400 u102 102) u106 106),Z6624,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3215,(R Z7176 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z617,(R Z4608 u102 102),Z617,Z617⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5788 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6764,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7333,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7681,(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R (R Z5013 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2131 u106 106),Z6132,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2892 88),Z6920,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z272,(R Z3986 u86 86),Z7849,Z272⟩,⟨Z1167,(R (R Z5354 u86 86) u102 102),Z1167,Z1167⟩,⟨Z2300,Z6346,Z2300,Z2300⟩,⟨Z3107,Z7058,Z3107,Z3107⟩⟩,⟨⟨Z512,(R Z4310 u86 86),Z512,Z512⟩,⟨(R u90 Z1433 90),(R (R Z5668 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2492,Z6688,Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R Z7201 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z4712,Z671,Z671⟩,⟨(R (R Z1763 u102 102) u106 106),Z5865,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2694 u100 100),Z6812,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3454,Z7387,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,Z7755,(R u1 Z100 1)⟩,⟨(R u20 Z924 20),Z5051,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u42 Z2149 42),(R Z6186 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u113 Z2943 113),Z6978,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4074,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2345,Z6476,Z2345,Z2345⟩,⟨Z3123,Z7114,Z3123,Z3123⟩⟩,⟨⟨Z569,Z4438,Z569,Z569⟩,⟨Z1493,(R Z5722 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z6719,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7251 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4790 u86 86) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1894,Z5982,Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6845,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,Z7433,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,Z7793,(R u20 Z158 20)⟩,⟨(R u20 Z985 20),(R (R Z5138 u36 36) u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2224,(R Z6230 u82 82),Z2224,Z2224⟩,⟨(R u90 Z3006 90),Z7013,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4152 u36 36) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,(R Z5415 u86 86),Z1341,Z1341⟩,⟨Z2362,Z6560,Z2362,Z2362⟩,⟨Z3182,Z7158,Z3182,Z3182⟩⟩,⟨⟨Z600,(R (R Z4516 u36 36) u100 100),Z600,Z600⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5766 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6743,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),(R Z7284 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4890,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1942,Z6022,Z1942,Z1942⟩,⟨(R Z2800 u102 102),Z6876,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3579,Z7591,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7651,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z4956 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6090,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2855,(R Z6901 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3876,Z7837,(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5316 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2261,Z6288,Z2261,Z2261⟩,⟨Z3071,(R Z7041 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4279 u86 86) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z5616 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6658,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,(R Z7182 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z630 15),Z4632,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5805 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6775,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,Z7341,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7685,(R u1 Z43 1)⟩,⟨Z810,(R (R Z5019 u36 36) u100 100),Z810,Z810⟩,⟨(R u42 Z2137 42),Z6152,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6930,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z295 u102 102),Z4002,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z5364 u86 86) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨Z3111,Z7065,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4332 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5676 u102 102),Z1447,Z1447⟩,⟨(R u104 Z2498 104),Z6696,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3253 127),(R Z7221 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4733,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1789 u36 36),Z5935,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6820,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3460,Z7392,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7759,(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R Z5075 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2153 42),(R Z6198 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2955 113),Z6993,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R Z4088 u102 102),Z349,Z349⟩,⟨Z1287,(R (R Z5386 u86 86) u102 102),Z1287,Z1287⟩,⟨Z2350,Z6484,Z2350,Z2350⟩,⟨(R u63 Z3140 63),Z7129,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z583,Z4452,Z583,Z583⟩,⟨(R u94 Z1530 94),Z5749,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2536 113),Z6726,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7255 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4839 u36 36) u100 100),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1918 u102 102),Z5994,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,Z6855,Z2753,Z2753⟩,⟨Z3531,Z7480,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3829,Z7806,(R Z188 u84 84)⟩,⟨Z1023,(R (R Z5149 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2235,Z6242,Z2235,Z2235⟩,⟨(R u63 Z3019 63),Z7023,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4172,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,(R (R Z5469 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u42 Z2366 42),Z6568,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R Z3199 u30 30),Z7162,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z605,(R (R Z4560 u36 36) u100 100),Z605,Z605⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5776 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z6747,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,(R Z7288 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4911 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z6027,Z1977,Z1977⟩,⟨(R (R Z2804 u86 86) u102 102),Z6880,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,Z7664,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4987,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z6104 u82 82),Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6909 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z244,Z3881,Z7841,Z244⟩,⟨Z1142,(R Z5340 u86 86),Z1142,Z1142⟩,⟨Z2287,Z6310,Z2287,Z2287⟩,⟨Z3093,(R Z7047 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z486,(R Z4290 u86 86),Z486,Z486⟩,⟨(R u20 Z1414 20),Z5639,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6668,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R Z7186 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z5811 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6781,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7739,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5027 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2141 42),Z6164,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6942,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4020,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5371 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2330,Z6444,Z2330,Z2330⟩,⟨Z3115,Z7080,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z545 79),Z4356,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1471 u30 30),(R (R Z5711 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),Z6704,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z7230 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4745,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1814 u100 100),Z5960,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),Z6825,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,Z7397,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7763,(R u65 Z126 65)⟩,⟨Z969,(R Z5083 u86 86),Z969,Z969⟩,⟨Z2189,(R Z6212 u82 82),Z2189,Z2189⟩,⟨Z2965,Z6998,Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4108,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5396 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u42 Z2354 42),Z6540,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3154 127),Z7134,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,Z4466,Z588,Z588⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2540 113),Z6730,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),(R Z7270 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4862 u36 36) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1923,Z6006,Z1923,Z1923⟩,⟨Z2769,Z6861,Z2769,Z2769⟩,⟨Z3540,Z7485,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3847,Z7810,(R (R Z192 u84 84) u100 100)⟩,⟨Z1048,(R (R Z5154 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨(R u63 Z3036 63),Z7027,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4255 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1387,(R Z5475 u102 102),Z1387,Z1387⟩,⟨Z2378,Z6592,Z2378,Z2378⟩,⟨(R Z3203 u30 30),Z7166,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z609,(R (R Z4577 u36 36) u100 100),Z609,Z609⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5780 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2573 113),(R Z6754 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R Z7292 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R Z6034 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),(R Z6884 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,Z7626,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7643,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z4943 u86 86) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,Z6056,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6893,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,Z7815,(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R Z5164 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2246 42),Z6272,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3051 127),Z7032,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5604,Z1393,Z1393⟩,⟨(R Z2397 u106 106),Z6616,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3212 94),Z7171,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z614,(R Z4592 u102 102),Z614,Z614⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5785 u36 36) u100 100),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2598 49),(R Z6761 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7306,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7678,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),Z5008,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2109,Z6122,Z2109,Z2109⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6915 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z267,(R (R Z3934 u36 36) u100 100),Z7846,Z267⟩,⟨(R u88 Z1159 88),(R Z5350 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2293 u100 100),Z6336,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3101,(R Z7052 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u90 Z499 90),(R Z4302 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1427,(R (R Z5664 u36 36) u100 100),Z1427,Z1427⟩,⟨(R Z2478 u40 40),Z6680,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),(R Z7197 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5853,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2668 u36 36),Z6806,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3437,Z7374,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7746,Z88⟩,⟨Z917,Z5047,Z917,Z917⟩,⟨(R u42 Z2146 42),(R Z6174 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u49 Z2929 49),Z6974,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4058 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1251,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1251,Z1251⟩,⟨Z2342,Z6460,Z2342,Z2342⟩,⟨Z3120,Z7110,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z557 79),Z4428,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),(R (R Z5716 u36 36) u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2529 113),(R Z6714 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z7236 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4786 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1874,Z5970,Z1874,Z1874⟩,⟨(R u113 Z2733 113),Z6842,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,Z7430,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7768,Z141⟩,⟨(R u20 Z979 20),(R (R Z5092 u36 36) u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2218,(R Z6222 u82 82),Z2218,Z2218⟩,⟨(R u90 Z2998 90),Z7010,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u88 Z385 88),Z4138,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u90 Z1330 90),(R Z5412 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u42 Z2359 42),Z6554,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3166 127),Z7149,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z594,Z4500,Z594,Z594⟩,⟨Z1553,(R (R Z5762 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z6738,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),(R Z7281 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4867 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,Z6016,Z1933,Z1933⟩,⟨Z2778,Z6873,Z2778,Z2778⟩,⟨Z3560,Z7577,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7648,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4949 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2076 104),Z6072,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2849 127),Z6898,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,Z7834,(R u65 Z226 65)⟩,⟨Z1083,Z5189,Z1083,Z1083⟩,⟨(R u42 Z2254 42),Z6280,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3062 127),Z7036,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5613 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6628,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3216 94),(R Z7178 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z618,(R Z4612 u102 102),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6767,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7338,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z7682,(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R (R Z5015 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2133 u106 106),Z6140,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6923,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z275,(R Z3988 u86 86),Z7850,Z275⟩,⟨Z1181,(R Z5359 u86 86),Z1181,Z1181⟩,⟨Z2312,Z6409,Z2312,Z2312⟩,⟨Z3108,Z7060,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z513 15),(R Z4312 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1436 90),(R (R Z5669 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2494 104),Z6690,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3250 127),(R Z7215 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,Z4714,Z676,Z676⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R Z2695 u84 84),Z6814,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3455,Z7389,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,Z7756,(R u1 Z101 1)⟩,⟨(R u20 Z925 20),Z5053,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u42 Z2150 42),(R Z6188 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2946 113),Z6979,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4080,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2347,Z6478,Z2347,Z2347⟩,⟨Z3124,Z7115,Z3124,Z3124⟩⟩,⟨⟨Z579,Z4440,Z579,Z579⟩,⟨Z1499,(R Z5723 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6721,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R Z7252 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R Z4795 u86 86),Z710,Z710⟩,⟨Z1896,Z5984,Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6846,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,Z7451,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,Z7803,(R Z163 u36 36)⟩,⟨(R u20 Z986 20),Z5144,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2225,(R Z6232 u82 82),Z2225,Z2225⟩,⟨(R u90 Z3009 90),Z7014,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4156 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1343,(R (R Z5454 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2363,Z6562,Z2363,Z2363⟩,⟨Z3188,Z7159,Z3188,Z3188⟩⟩,⟨⟨Z601,(R Z4520 u102 102),Z601,Z601⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5767 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6744,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R Z7285 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4892,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨(R Z2801 u86 86),Z6877,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3589,Z7592,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z7655,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4980,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6092,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2859,(R Z6902 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3878,Z7838,(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z5317 u36 36) u86 86) u100 100),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2274,Z6290,Z2274,Z2274⟩,⟨Z3085,(R Z7043 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z459,(R (R Z4280 u86 86) u102 102),Z459,Z459⟩,⟨(R u20 Z1411 20),(R Z5619 u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6660,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3221 94),(R Z7183 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4636,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6776,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z7342,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7686,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5020 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2138 42),Z6156,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u104 Z2902 104),Z6934,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4004,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R Z5365 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2327,Z6434,Z2327,Z2327⟩,⟨Z3112,Z7067,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z539 79),(R Z4336 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1464,Z5694,Z1464,Z1464⟩,⟨Z2503,Z6698,Z2503,Z2503⟩,⟨(R u127 Z3254 127),(R Z7223 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4740,Z693,Z693⟩,⟨Z1791,Z5954,Z1791,Z1791⟩,⟨(R (R Z2699 u84 84) u100 100),Z6821,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3462,Z7394,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,Z7760,(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R Z5077 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2154 42),(R Z6200 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2956 113),Z6995,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4098,Z353,Z353⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5388 u86 86) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2351,Z6492,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z7131,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z585,Z4456,Z585,Z585⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5751,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2537 113),Z6727,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7256 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4849 u36 36) u100 100),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1919 u102 102),Z5996,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2762,Z6857,Z2762,Z2762⟩,⟨Z3536,Z7481,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3830,Z7807,(R Z189 u100 100)⟩,⟨Z1025,(R (R Z5151 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2236,Z6246,Z2236,Z2236⟩,⟨(R u63 Z3023 63),Z7024,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4176,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1377,(R (R Z5470 u36 36) u100 100),Z1377,Z1377⟩,⟨(R u42 Z2367 42),Z6580,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3200 u30 30),Z7163,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z606,(R (R Z4568 u36 36) u100 100),Z606,Z606⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5777 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6748 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z7289 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),Z4915,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),Z6028,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6881,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3596,Z7609,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3666,Z7665,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4989,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2084 42),Z6106,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2881 u24 24),(R Z6911 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,Z3882,Z7842,Z247⟩,⟨(R Z1153 u24 24),(R Z5341 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6312,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3094,(R Z7048 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u90 Z488 90),(R Z4294 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1421 90),Z5649,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z7187 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u42 Z1729 42),(R Z5812 u102 102),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2636 113),Z6783,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,Z7359,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,Z7742,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5030,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2142 42),Z6166,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2912,Z6943,Z2912,Z2912⟩⟩,⟨⟨Z300,Z4032,Z300,Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5372 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2338,Z6446,Z2338,Z2338⟩,⟨Z3116,Z7081,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),(R (R Z5712 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2525 113),Z6706,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R Z7232 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4747,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1815 u100 100),(R Z5962 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z6826,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7413,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7764,(R u65 Z127 65)⟩,⟨(R u20 Z972 20),(R Z5084 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2191,(R Z6214 u82 82),Z2191,Z2191⟩,⟨(R u42 Z2977 42),Z6999,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4114,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5404 u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u42 Z2355 42),Z6546,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3162 127),Z7135,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z589,(R (R Z4476 u36 36) u100 100),Z589,Z589⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2541,(R Z6731 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7271 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,(R (R Z4863 u36 36) u100 100),Z719,Z719⟩,⟨Z1929,Z6008,Z1929,Z1929⟩,⟨Z2771,Z6862,Z2771,Z2771⟩,⟨Z3542,Z7486,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3849,Z7811,(R (R Z193 u84 84) u100 100)⟩,⟨Z1063,(R (R Z5155 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z7028,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4262 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨Z2384,Z6594,Z2384,Z2384⟩,⟨Z3208,Z7167,Z3208,Z3208⟩⟩,⟨⟨Z610,(R (R Z4579 u36 36) u100 100),Z610,Z610⟩,⟨(R Z1629 u30 30),(R (R Z5781 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2575 113),(R Z6756 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,Z7295,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4920,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),(R Z6036 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),Z6885,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3616,Z7627,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33083 ok33083)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s31723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 909808495569223700) (lf 57349)) (node (lf 3825541157) (lf 9150368772665060474908) (lf 936852083834486844) (lf 3825541157)) (node (lf 114362699792580) (lf 9150566950839874437184) (lf 114362699792580) (lf 114362699792580)) (node (lf 110016824881924623630630988) (lf 81370839941128) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624270987) (lf 3178869) (lf 891820483057057828) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 981877083783725096) (lf 945866979670638666) (lf 92487031319406406267060242)) (node (lf 5436465229) (lf 122609640030216) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028069) (lf 891820483057057800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 95668450983982) (lf 990883184466690086) (lf 1237015)) (node (lf 16711622839) (lf 837765193303277614) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 1004406082137194534) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 6789203536828359393292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 1116999922857476160) (lf 9002920932959310135346) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 1135039055815114804) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 1099000917913403462) (lf 1876131) (lf 1876131)) (node (lf 3408135) (lf 747678904554389524) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1204359) (lf 3244363) (lf 1098959680724369428) (lf 1204359)) (node (lf 1400875) (lf 8855274910680699322396) (lf 891820485607211076) (lf 1400875)) (node (lf 1053955576127045770) (lf 9150566955237920948296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 134148203511816) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 3506557) (lf 945866977925742628) (lf 3154239495)) (node (lf 64324987412517) (lf 9150422822457658785832) (lf 114356457766992) (lf 64324987412517)) (node (lf 131955422773448) (lf 122604942589964) (lf 131955422773448) (lf 131955422773448)) (node (lf 16712130743) (lf 945866977925742600) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458901) (lf 107215269134388) (lf 882798992432857130) (lf 12416458901)) (node (lf 103916399583387) (lf 9150485876150976970798) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 105014769680426) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 7674692288364302270476) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1826967) (lf 113262784528460) (lf 97863783481394) (lf 1826967)) (node (lf 11953940561512599404548) (lf 1116992771199696950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 115461539561554) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 7305676346494193844244) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 990885382684229668) (lf 4630683653)) (node (lf 12617859212) (lf 981870486714155036) (lf 990899676335767620) (lf 12617859212)) (node (lf 59929625501773) (lf 1135039055815114828) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175186128) (lf 93465468026888) (lf 16175186128) (lf 16175186128))) (node (node (lf 1225023080049508360) (lf 107212853313564) (lf 7248478244) (lf 1225023080049508360)) (node (lf 30239992635415) (lf 963862685006004264) (lf 134148204068952) (lf 30239992635415)) (node (lf 14698569875) (lf 122605479493652) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943288) (lf 134148203937800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 107214598144054) (lf 1098971775352274986) (lf 12550643867)) (node (lf 35738221977629) (lf 9298239972726016966702) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241755165) (lf 882810542942093372) (lf 6241755165) (lf 6241755165)) (node (lf 2023615) (lf 891789697939456012) (lf 2023615) (lf 2023615))) (node (node (lf 10773348927598900822020) (lf 1080981569252753494) (lf 909828285704781880) (lf 10773348927598900822020)) (node (lf 118211393167559) (lf 963872580610654266) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 12818677864) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 9002812830075578630164) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 936849882931986468) (lf 13356032135)) (node (lf 532527) (lf 7084333443002902364200) (lf 945864780378947654) (lf 532527)) (node (lf 12322920481182758518798) (lf 122605478772744) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880243) (lf 936849882931986440) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 92369916100648) (lf 9002857875967457067046) (lf 14161240211)) (node (lf 35737953558581) (lf 819750793317351470) (lf 35737953558581) (lf 35737953558581)) (node (lf 134155184259220) (lf 115461539381284) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980599027) (lf 666609717644263436) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164998020038606860) (lf 1116999922454822970) (lf 7674728338052042227762) (lf 10478164998020038606860)) (node (lf 532543) (lf 1080969471201902644) (lf 532543) (lf 532543)) (node (lf 193522637176912) (lf 107764958167108) (lf 193522637176912) (lf 193522637176912)) (node (lf 17249050865) (lf 936825695555420172) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005338427527) (lf 6862945485923151052828) (lf 7674728343549600366652) (lf 127005338427527)) (node (lf 57730333745223) (lf 9298059838636526469184) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 76972793364488) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 7453367392674450538516) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 936830093333495828) (lf 90119)) (node (lf 57728185999397) (lf 900805692213329948) (lf 103361341489212) (lf 57728185999397)) (node (lf 13960290500) (lf 927851479636213832) (lf 13960290500) (lf 13960290500)) (node (lf 13429788191944845590604) (lf 93461307228168) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3375481) (lf 107758045659172) (lf 1155085)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 111057922883658) (lf 1089973376620322978)) (node (lf 663631) (lf 122610311200776) (lf 663631) (lf 663631)) (node (lf 1135043461982863588) (lf 990899676335603720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659591) (lf 1080959575597105187) (lf 1098969576328986662) (lf 5838659591)) (node (lf 16711622825) (lf 7379562416274619760686) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 105014501244966) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 7674647252368028483596) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188431) (lf 1135014321366990912) (lf 936846586007912498) (lf 188431)) (node (lf 581699) (lf 7379562420672666271798) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1004423676739420234) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 846758097832935444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3457357) (lf 909818389160312868) (lf 1597579)) (node (lf 10994736881380117200906) (lf 864776895462899740) (lf 909834882774548548) (lf 10994736881380117200906)) (node (lf 51132727140427) (lf 963883575726948428) (lf 51132727140427) (lf 51132727140427)) (node (lf 8855513644349823500462) (lf 882796790993436680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3408255) (lf 111057922768932) (lf 13892706443)) (node (lf 64325524332597) (lf 7600923341861002149928) (lf 9003002014245277368400) (lf 64325524332597)) (node (lf 131955422773448) (lf 122605478903828) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577781943) (lf 1098989367538040840) (lf 16577781943) (lf 16577781943))) (node (node (lf 12349259924) (lf 117660831105076) (lf 909820590197129258) (lf 12349259924)) (node (lf 7010609527555859234970) (lf 981880382318805038) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 1004410480989077554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 9002857861673805905932) (lf 1007727) (lf 1007727))) (node (node (lf 1581217) (lf 119859854393420) (lf 9002857885863061717048) (lf 1581217)) (node (lf 1026930679425286276) (lf 9150548930943806783542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1099000918718709842) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 765693306419363860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 846774590507466788) (lf 13221666949)) (node (lf 3154468879) (lf 7896134290838605381660) (lf 990899677409542212) (lf 3154468879)) (node (lf 51132458639373) (lf 9150666037728258162766) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 891810587452260360) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 1098999263142838308) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1134999473396219944) (lf 1098999263142969436) (lf 93696104730989123407757334)) (node (lf 14832787653) (lf 105014769303588) (lf 14832787653) (lf 14832787653)) (node (lf 141303956283577) (lf 7248609288) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627467) (lf 1080971125167358006) (lf 7453313365971596410930) (lf 12550627467)) (node (lf 12953559227) (lf 1080963973643681844) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 122608163684412) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 9002902897670079692812) (lf 2105473) (lf 2105473))) (node (node (lf 56628003266567) (lf 1080983770423492698) (lf 8117504242315940200504) (lf 56628003266567)) (node (lf 7896134315035445444742) (lf 1135009369000869946) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 134153237332076) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195179) (lf 828743702544842772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 101162317971492) (lf 9740205152082650513412)) (node (lf 925737) (lf 7895990182247599030312) (lf 1098987168514900038) (lf 925737)) (node (lf 131405666967751) (lf 122606686879752) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 101162317971464) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 1080956280485314600) (lf 882796793409601574) (lf 29139004465171)) (node (lf 66524816023607) (lf 95662612316206) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 120959097602084) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 846753699786424332) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 900827140743299136) (lf 9002893911361545863218) (lf 121506572230797)) (node (lf 1581247) (lf 1080973869248479284) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1098986074036666436) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 945832894810177548) (lf 17248952513) (lf 17248952513))) (node (node (lf 8486322021408760414342) (lf 7895963154052764991516) (lf 882808888305942588) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 1080969471202000960) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255266891) (lf 747678904554258440) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 8117450179329202356244) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 81370840498196) (lf 286739)) (node (lf 7046766601) (lf 1116978477548339228) (lf 9003002003250161090620) (lf 7046766601)) (node (lf 58829979639883) (lf 1135017065582264392) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927759) (lf 107756703219720) (lf 7449927759) (lf 7449927759))) (node (node (lf 5167620109) (lf 3506553) (lf 1098986069003108388) (lf 5167620109)) (node (lf 33538930286643) (lf 8855256902879259574312) (lf 111057923014730) (lf 33538930286643)) (node (lf 7583965261) (lf 134153237331976) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 909835981346619400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 1116988376039227438) (lf 801734199408476202) (lf 1499287)) (node (lf 67623924883483) (lf 8043645202929371578414) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 105014501376038) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 9002812825677532119052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 981894683016511560) (lf 945853785262669874) (lf 1319055)) (node (lf 1630403) (lf 8043645207327418089526) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 122609103372362) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 936830091722522644) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3490127) (lf 91266444738596) (lf 872488965)) (node (lf 12550758539) (lf 9150449837458353291292) (lf 9002920942854914785348) (lf 12550758539)) (node (lf 59928551710789) (lf 1135020364117164108) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695761) (lf 91266713174024) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927837190347636870) (lf 3539327) (lf 990906273405468708) (lf 927837190347636870)) (node (lf 33538661720085) (lf 9150449844055423057960) (lf 115455700959314) (lf 33538661720085)) (node (lf 12470512453668972421186) (lf 1004410478975811604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440295513) (lf 114356457701384) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946378259) (lf 136347495333923) (lf 945849387216158762) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 8855364992568851546158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1004423675128807474) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 7748515293456293724172) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 138546787221571) (lf 7748515317645549535288) (lf 417827)) (node (lf 43435608825863) (lf 864793388137316410) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 14966161496) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 7305712375291212873748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 936846584397053988) (lf 2617319431)) (node (lf 131403384971431) (lf 9150548916650155622428) (lf 909835982286176326) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 9150666042126304673878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679219) (lf 97862440861704) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 107213658423336) (lf 6789203551122010554406) (lf 5570453523)) (node (lf 101717107859607) (lf 9150548923247225389096) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161584277) (lf 105015708942372) (lf 14161584277) (lf 14161584277)) (node (lf 140754200477880) (lf 6567707499954620760076) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286173) (lf 878307492936286266) (lf 828760195219259442) (lf 1286173)) (node (lf 16980091067) (lf 1080966172666970164) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 1004411581708681284) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521))) (node (node (lf 88859811120682653817520134) (lf 1117024659922944112) (lf 990893079266000952) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 9150666026733141884986) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 801717702841434120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 7453331363877431509012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885804043) (lf 3342697) (lf 909830483788398628) (lf 2885804043)) (node (lf 32439284441139) (lf 9297942731852075089960) (lf 1098987168515031110) (lf 32439284441139)) (node (lf 131405532684431) (lf 122608163454984) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681444) (lf 909830483788398600) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243022085866012676) (lf 1134999476013858856) (lf 909818390100131878) (lf 1243022085866012676)) (node (lf 66524279119913) (lf 1116988373152989230) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106488855) (lf 12818677796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846119099) (lf 936825693676011532) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 927848738507571264) (lf 891810589734125618) (lf 121506840682637)) (node (lf 1581121) (lf 131948912148532) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 108864469663814) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 76973062422540) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174565) (lf 9297915703657241051164) (lf 7674755365147364638780) (lf 31338833174565)) (node (lf 57729259970569) (lf 8043708263219759530048) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 846758097832804360) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 7453376399873705295892) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 990873289130475540) (lf 1204357)) (node (lf 1384614) (lf 8855256896282189807644) (lf 7453376426261984362564) (lf 1384614)) (node (lf 129207314800843) (lf 8855401035659521736776) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 5905874952) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771370446980) (lf 3375485) (lf 108858631045156) (lf 85771370446980)) (node (lf 33538661834789) (lf 837761894768394280) (lf 8117513262709334491216) (lf 33538661834789)) (node (lf 663625) (lf 1004411577950584844) (lf 663625) (lf 663625)) (node (lf 7986667575) (lf 990900775847247880) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 107214866432052) (lf 828755795830571050) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 900815588086579246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765561280206010400794) (lf 1098983323579875366) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153060609606975676) (lf 7674674273965792755724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269903) (lf 1117002666804314147) (lf 1098976173398622258) (lf 1269903)) (node (lf 11953940561512800755778) (lf 8855337975369133785142) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 122609505992784) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 81371108507668) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 909820588183601188) (lf 1409392645)) (node (lf 12684976269) (lf 9150485866255372320796) (lf 936856481880997956) (lf 12684976269)) (node (lf 59928551710733) (lf 1080983764853276748) (lf 59928551710733) (lf 59928551710733)) (node (lf 8657969257) (lf 891806189405683720) (lf 8657969257) (lf 8657969257))) (node (node (lf 106505) (lf 107212853116956) (lf 115455700910116) (lf 106505)) (node (lf 93089501971846011145191444) (lf 8855337967672552390696) (lf 120953259130968) (lf 93089501971846011145191444)) (node (lf 14698602707) (lf 990896931314827284) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 1098993765584617480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644179) (lf 864791188308672547) (lf 93465736839210) (lf 3959644179)) (node (lf 68723839311931) (lf 9150548926545760272430) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869853) (lf 1098976173398417458) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 882782500026875916) (lf 2056431) (lf 2056431))) (node (node (lf 10773132748219717271556) (lf 1080977173353726030) (lf 882806689282687032) (lf 10773132748219717271556)) (node (lf 98531217821735768226848834) (lf 900822185156345914) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 120959097700444) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 801722103438393364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 97863514603556) (lf 11208351879)) (node (lf 1071961176664260750) (lf 9298239962830412316700) (lf 936857580050448454) (lf 1071961176664260750)) (node (lf 61028197556295) (lf 14965792804) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 1098976173398310920) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 864783491727163427) (lf 7231970444888118886438) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9298140890235679752232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482261) (lf 108864469516324) (lf 16443482261) (lf 16443482261)) (node (lf 8389615723) (lf 7453151215494289850380) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 846774592386596914) (lf 51131384569877)) (node (lf 139101174472861) (lf 105558217064500) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657805401) (lf 122608700555332) (lf 8657805401) (lf 8657805401)) (node (lf 1056881) (lf 7748569336651822268428) (lf 1056881) (lf 1056881))) (node (node (lf 100616656707719) (lf 1135043458626453624) (lf 990893080071340088) (lf 100616656707719)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 891789696731021320) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162419) (lf 846758100785922068) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403029131) (lf 3342701) (lf 990895278289027108) (lf 10403029131)) (node (lf 63225610002451) (lf 900812289283096616) (lf 936859780147445834) (lf 63225610002451)) (node (lf 8781650092566125265038) (lf 122608834625544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250566708) (lf 990895278289027080) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1220755) (lf 837765199141748782) (lf 936839989206581286) (lf 1220755)) (node (lf 12953526455) (lf 9150404811357684154414) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 860285396503117862) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 76972793561100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 981891934036115520) (lf 909824987169898546) (lf 121508719730837)) (node (lf 141300197728441) (lf 1080983764853276724) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 122608834904134) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 9003001976861882023948) (lf 3293443) (lf 3293443))) (node (node (lf 7046766631) (lf 7379481341585722294300) (lf 909830486070214716) (lf 7046766631)) (node (lf 57730333745161) (lf 8855401031261475225664) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930667) (lf 936830091722391560) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 891794097328144404) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 909808495837659156) (lf 90117)) (node (lf 2751766537) (lf 9297942725255005323292) (lf 9002947960054632546364) (lf 2751766537)) (node (lf 114362699792580) (lf 9150666030031676768320) (lf 114362699792580) (lf 114362699792580)) (node (lf 13429788193594314408036) (lf 81371108376584) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3277173) (lf 909834881834975268) (lf 11476885643)) (node (lf 102816619585683) (lf 1080956277062271016) (lf 9002956974950468698186) (lf 102816619585683)) (node (lf 5436465225) (lf 12818513928) (lf 5436465225) (lf 5436465225)) (node (lf 16980582645) (lf 909834881834975240) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691175955) (lf 927837191689322542) (lf 990883184735125542) (lf 3691175955)) (node (lf 12953526441) (lf 8855274920576303972398) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553853078) (lf 882810541465698342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 6936777489418304241676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 1135012667535654947) (lf 7748569357542543196210) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 1135043453861691444) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 1004417079669555274) (lf 1925351) (lf 1925351)) (node (lf 3457287) (lf 765693303332306964) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1597575) (lf 3260747) (lf 801731996492808228) (lf 1597575)) (node (lf 10994520702000933650442) (lf 9150422815860589019164) (lf 9002902928456405270596) (lf 10994520702000933650442)) (node (lf 1053962173196812426) (lf 9150666034429723279432) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 801731996492808200) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 3539325) (lf 111056580591652) (lf 5301723143)) (node (lf 64324987412501) (lf 9297996775047603634216) (lf 1098992666073038928) (lf 64324987412501)) (node (lf 14027440328) (lf 122604942622732) (lf 14027440328) (lf 14027440328)) (node (lf 16577880279) (lf 111056580591624) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402580) (lf 109964249595956) (lf 891806191687614506) (lf 101165808402580)) (node (lf 138001394393259) (lf 9298059828740921819182) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 122606955855914) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 846753701665669132) (lf 1056891) (lf 1056891))) (node (node (lf 8191210140627507527822) (lf 117653516156963) (lf 1098976173398753330) (lf 8191210140627507527822)) (node (lf 15369576645) (lf 1135007169977614390) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 122609640210514) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 7453250299084138692628) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 93465736462372) (lf 4630814725)) (node (lf 1540236) (lf 1080949679992700956) (lf 107759119564868) (lf 1540236)) (node (lf 51132727140365) (lf 1135043453861691468) (lf 51132727140365) (lf 51132727140365)) (node (lf 140753663541456) (lf 93465736462344) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1204243) (lf 927848736091652124) (lf 134148203937828) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 981877083783921704) (lf 134148204101720) (lf 93694038668630720082395158)) (node (lf 120410953375891) (lf 1099000914557960212) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 120953259130888) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 6936804531906789441586) (lf 14698127515)) (node (lf 68723839311925) (lf 9298276001523035996206) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369885) (lf 1004410481660166204) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 8117459182130410602508) (lf 1958111) (lf 1958111))) (node (node (lf 1368103) (lf 1117010368419266646) (lf 909828286778523704) (lf 1368103)) (node (lf 127008023060679) (lf 981886979388571706) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 14966161512) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 891803995751956615) (lf 3260771) (lf 945857082320945188) (lf 891803995751956615)) (node (lf 7583834159) (lf 7379481348182792060968) (lf 990900775847395398) (lf 7583834159)) (node (lf 114912858300615) (lf 12818087944) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 101160975794184) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 927848736896958504) (lf 7305793449980110340134) (lf 14161436819)) (node (lf 31339772813353) (lf 837765192095268910) (lf 31339772813353) (lf 31339772813353)) (node (lf 134154513055892) (lf 122609640030244) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599019) (lf 666609717912698892) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020038557708) (lf 1135014320964337722) (lf 882803389405626418) (lf 10478164998020038557708)) (node (lf 516155) (lf 1116998268757737524) (lf 516155) (lf 516155)) (node (lf 193522637144144) (lf 122608700686404) (lf 193522637144144) (lf 193522637144144)) (node (lf 17249050817) (lf 9002947933666353479692) (lf 17249050817) (lf 17249050817))) (node (node (lf 6715398561535624495238) (lf 7084306414808068325404) (lf 882808886963765308) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 927847081589702720) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255283307) (lf 76973061799944) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 7674728321559367811092) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 9002947938064399990804) (lf 155655)) (node (lf 57727112224777) (lf 85767007666204) (lf 1098981670956761148) (lf 57727112224777)) (node (lf 1663051) (lf 963880277192048712) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358860) (lf 97859890610184) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1946263563) (lf 3408249) (lf 990899676335603748) (lf 1946263563)) (node (lf 1089971177395601554) (lf 7379517376979811090472) (lf 1098989367538155594) (lf 1089971177395601554)) (node (lf 7583965263) (lf 12818645000) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 107759119400968) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 1080959579020197934) (lf 1098969576329019430) (lf 5838921751)) (node (lf 1116998273120780456) (lf 864786791067549742) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526426882121) (lf 122606687289382) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067245757) (lf 8117369110137863028748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1288063580033433614) (lf 109964249628744) (lf 9002947954557074407474) (lf 1288063580033433614)) (node (lf 614467) (lf 864791189114060854) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 111063493050442) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 882786895388770324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3359055) (lf 936839987327189028) (lf 1597587)) (node (lf 12550791339) (lf 7896071240443822080028) (lf 8117477227315245695044) (lf 12550791339)) (node (lf 59928820162635) (lf 981897974504865868) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 945847186716147720) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3441023) (lf 1098989367538040868) (lf 11745222791)) (node (lf 31339638464533) (lf 7896071247040891846696) (lf 114356457898064) (lf 31339638464533)) (node (lf 16107839688) (lf 860278798225293332) (lf 16107839688) (lf 16107839688)) (node (lf 16577650871) (lf 114355115524104) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349341846) (lf 131948911951907) (lf 9002920928561263624234) (lf 12349341846)) (node (lf 9224227824150620029098) (lf 1080959575597350958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 891817741525762098) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899582) (lf 7305793435686459179020) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 303139) (lf 131948912148547) (lf 7305793459875714990136) (lf 303139)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 122610311200856) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 765693307761541140) (lf 3408159) (lf 3408159)))) (node (node (node (lf 107762072780933) (lf 3490139) (lf 882803388063301668) (lf 107762072780933)) (node (lf 7449468967) (lf 8855364982673246896156) (lf 107759388131396) (lf 7449468967)) (node (lf 59928551661581) (lf 9298276019115222040654) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 909824986230177800) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 7248609316) (lf 5570207763)) (node (lf 101717107957927) (lf 8855364989270316662824) (lf 134148204101736) (lf 101717107957927)) (node (lf 16443482323) (lf 122606955348004) (lf 16443482323) (lf 16443482323)) (node (lf 140754200477940) (lf 134148204068872) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 7674674294856513683506) (lf 14698111115)) (node (lf 106115557187741) (lf 864793387331960884) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 122608163815484) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 7674755338759085572108) (lf 8658067577) (lf 8658067577))) (node (node (lf 88858040197222780681601030) (lf 1117012567442522202) (lf 936849884542795832) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 8855401027962940342330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 134155384815724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 9002839851673342902292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3211625) (lf 1098979471933243428) (lf 1138699)) (node (lf 925761) (lf 8043564134837543878696) (lf 990900776652734534) (lf 925761)) (node (lf 114912858267791) (lf 105014769303560) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 1098979471933243400) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 29139004465157) (lf 1080971124227833896) (lf 9002893904764476096550) (lf 29139004465157)) (node (lf 66524279136297) (lf 927837185984856110) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587207) (lf 122610311200804) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 882782497342259212) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 105564055633984) (lf 7748524321546269409330) (lf 88521223348365)) (node (lf 1564859) (lf 1135017065582231604) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 1099000917779185732) (lf 876647) (lf 876647)) (node (lf 1157563659344281792) (lf 9002956940865608237068) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8486322024707295297670) (lf 8043537106642709839900) (lf 9002893916859104002108) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1116998268757835840) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 765693303332175880) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 882786897804951572) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 81371108933652) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1134992876326256668) (lf 103361341620284) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 8855365006862502707272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 108856349065224) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474035109892) (lf 3539321) (lf 909835981346619428) (lf 9887797112474035109892)) (node (lf 31339638579237) (lf 9150404808059149271080) (lf 1098989367538286666) (lf 31339638579237)) (node (lf 663629) (lf 134155384815624) (lf 663629) (lf 663629)) (node (lf 8121147447) (lf 936857579513495560) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 1116999921649516590) (lf 9002812842170206535722) (lf 1761431)) (node (lf 94902964506261946789871642) (lf 8855301942174068244526) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 122606687420454) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 7231952416195958210572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564833) (lf 1080973869248479267) (lf 9002956961756329164850) (lf 1564833)) (node (lf 1663171) (lf 8855301946572114755638) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1099000918181838922) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 945837291111481364) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 91266713174052) (lf 1409359877)) (node (lf 15772115115) (lf 9298023790048298139676) (lf 936856480538820676) (lf 15772115115)) (node (lf 42336231399437) (lf 981902372551442508) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194665) (lf 1098969576328445960) (lf 7584194665) (lf 7584194665))) (node (node (lf 122893) (lf 756694358065217564) (lf 114356189265956) (lf 122893)) (node (lf 64325524299813) (lf 9298023796645367906344) (lf 990907373722501202) (lf 64325524299813)) (node (lf 12470404365078690807826) (lf 1004413777510744084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122649) (lf 1098992666072973320) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1946378251) (lf 136347495456820) (lf 9002956957358282653738) (lf 1946378251)) (node (lf 1548349) (lf 9150512897748741242926) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 105015306682418) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 882782498684698636) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 138551552344140) (lf 882806687940509752) (lf 1368227)) (node (lf 56630687899719) (lf 8043645209526441345082) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 134153237332056) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 7453286327881157722132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 945853783786012708) (lf 4764803079)) (node (lf 131403384971407) (lf 9150566931048665137180) (lf 909835983359918150) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 9298239994716249522262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7718199347) (lf 990889780730806280) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 878301994170105896) (lf 9002812839971183280166) (lf 10134659219)) (node (lf 135802102669479) (lf 9298122875837170237480) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443400341) (lf 122608163455012) (lf 16443400341) (lf 16443400341)) (node (lf 140754200461496) (lf 6936642381429482881036) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 33537051025429) (lf 900827140340645946) (lf 9002839868166017318962) (lf 33537051025429)) (node (lf 139100906021021) (lf 1116994970222805044) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 909834889686761540) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 909804097522712588) (lf 8658034801) (lf 8658034801))) (node (node (lf 100617059377319) (lf 1117024662070427760) (lf 101162049798200) (lf 100617059377319)) (node (lf 44535120453701) (lf 9298239979323086733370) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820872) (lf 828739301008310280) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522863) (lf 7674692292762348781588) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885902347) (lf 3178861) (lf 936852081955274788) (lf 2885902347)) (node (lf 63225610018867) (lf 819747494782468136) (lf 1098987168515063878) (lf 63225610018867)) (node (lf 8781650092566125297862) (lf 107764957872136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681396) (lf 936852081955274760) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836931262867980292) (lf 1135014319756378152) (lf 909818391173873702) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 1135002771930906670) (lf 66524816023593) (lf 66524816023593)) (node (lf 12618104419557713788998) (lf 14966161444) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 945832893064970252) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 963875884313002048) (lf 9002902918560800620594) (lf 121508719763613)) (node (lf 4362575929) (lf 136347495530548) (lf 4362575929) (lf 4362575929)) (node (lf 876611) (lf 122608834773062) (lf 876611) (lf 876611)) (node (lf 3252619) (lf 1098955282677694476) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 783712100559470620) (lf 909830484728037436) (lf 22542605918217)) (node (lf 57730333810761) (lf 8855365002464456196160) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846250155) (lf 882786895388639240) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 891794095985967124) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 9003001981259928535060) (lf 1335429)) (node (lf 12349415590) (lf 7084387479601361141788) (lf 7674737355146901635140) (lf 12349415590)) (node (lf 129206509461643) (lf 9150548940839411433544) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 120952453365768) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3391869) (lf 108858899480612) (lf 1171471)) (node (lf 33538661834773) (lf 7896044225443127574568) (lf 945870277937086544) (lf 33538661834773)) (node (lf 7583965257) (lf 1004418175020449804) (lf 7583965257) (lf 7583965257)) (node (lf 16712130803) (lf 108858631045128) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 105557411659811) (lf 7305793452179133595690) (lf 14429642887)) (node (lf 103916399648939) (lf 7896107279136445759534) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191309338) (lf 1099000915765919782) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445872513900345000124) (lf 7748461250260765179916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 1117002671837872200) (lf 990889781536456754) (lf 1826971)) (node (lf 11953832472922519257092) (lf 9150485880549023481910) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258181) (lf 122609506025552) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 1098959680723779604) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 936842186350477348) (lf 2483134469)) (node (lf 12617859212) (lf 9298059818845317169180) (lf 945863680867319876) (lf 12617859212)) (node (lf 51132727140421) (lf 1117012562409111628) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584161873) (lf 909820588183601160) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435924489) (lf 878301993364799516) (lf 1098993765584617508) (lf 5435924489)) (node (lf 93091568025198314593337380) (lf 9150485872852442087464) (lf 120953527566424) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1004423673115541524) (lf 16309215443) (lf 16309215443)) (node (lf 70926621024345) (lf 120952453791752) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 990885383489945642) (lf 6107389979)) (node (lf 33539064504349) (lf 9298122879135705120814) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 1098983324385181746) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 9002893890470824935436) (lf 2056415) (lf 2056415))) (node (node (lf 10773348927599102173218) (lf 1117005970372755534) (lf 7453376419664914595896) (lf 10773348927599102173218)) (node (lf 98530627489893313900199942) (lf 8855337977568157040698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 122610311299164) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 8117369114535909539860) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 97863783039012) (lf 13355835527)) (node (lf 1071961176664227982) (lf 9298275991627431346204) (lf 8117504250012521594950) (lf 1071961176664227982)) (node (lf 43435743043599) (lf 122608700391487) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 846777889042399240) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 846767995316830246) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9150666016837537234984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 122608834625572) (lf 16443285653) (lf 16443285653)) (node (lf 8389615707) (lf 7674512144379207122956) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478020865789331144716) (lf 981891933633462330) (lf 846774593460338738) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 927847081589604404) (lf 16980091037) (lf 16980091037)) (node (lf 1585337443753328720) (lf 990899682979577924) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 8657969217) (lf 936825694213242892) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005875314855) (lf 6420223628153316507676) (lf 1098979471933636664) (lf 127005875314855)) (node (lf 48933703852103) (lf 8043681241621995257920) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487591464) (lf 909804095508938760) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326259) (lf 846758101054357524) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 103361072824356) (lf 11476770955)) (node (lf 63225878437907) (lf 92364077432872) (lf 936859780415881290) (lf 63225878437907)) (node (lf 8781650092016033906830) (lf 111063492804616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 103361072824328) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312389) (lf 864786796906020910) (lf 990883183661350950) (lf 10537312389)) (node (lf 136902151184567) (lf 9297978763947629002798) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 1004400584578973734) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 76973061996556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 1080969474624847936) (lf 8117477217419641045042) (lf 121508719730829)) (node (lf 869299194305118368) (lf 1117012562409111604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925349) (lf 108864469827654) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 76973062553612) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 783712102170083356) (lf 9002920938456868274236) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 9150548936441364922432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68726792478797) (lf 945837291111350280) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375425) (lf 9002902902068126203924) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 9002920916466635718676) (lf 155653)) (node (lf 7046766629) (lf 837755296490618908) (lf 990895278289256508) (lf 7046766629)) (node (lf 13490503876) (lf 9298239982621621616704) (lf 13490503876) (lf 13490503876)) (node (lf 13429734148749317144652) (lf 1098959680723648520) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624369291) (lf 3309941) (lf 936856480001851428) (lf 13624369291)) (node (lf 133603213631667) (lf 1116985074618105896) (lf 990902974870650954) (lf 133603213631667)) (node (lf 5436465225) (lf 14965997576) (lf 5436465225) (lf 5436465225)) (node (lf 16712114405) (lf 936856480001851400) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838659603) (lf 963877534318641198) (lf 9003001991155533185062) (lf 5838659603)) (node (lf 136902151184553) (lf 9150422825756193669166) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076798001593970114710) (lf 1004410480183771174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 7231925394598193938444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 1135012670153392192) (lf 936846584934170674) (lf 221207)) (node (lf 1597507) (lf 837769591349788726) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1004418179181199434) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 801722100888141844) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3293515) (lf 846767993437601828) (lf 1204363)) (node (lf 10994736881380318601250) (lf 9297996768450533867548) (lf 7674755369545411149892) (lf 10994736881380318601250)) (node (lf 8634058124478159274122) (lf 9298239987019668127816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 828753594659684360) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3359103) (lf 990902974870536228) (lf 5301985295)) (node (lf 33538930286629) (lf 7379562412976084877352) (lf 990906274210873424) (lf 33538930286629)) (node (lf 131955422773448) (lf 1099000914021089292) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577880247) (lf 111057654333448) (lf 16577880247) (lf 16577880247))) (node (node (lf 10738647188) (lf 13086851124) (lf 9002902914162754109482) (lf 10738647188)) (node (lf 102816351084699) (lf 927837185985052718) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 1098983323848310826) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 846753702739410956) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 117653516156995) (lf 1098976173398786098) (lf 1319069)) (node (lf 13490495621) (lf 8855364996966898057270) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 122609640243282) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7674611227969055965204) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 1098971775351734308) (lf 10000375941)) (node (lf 1433647) (lf 1116978477548535836) (lf 107759388000324) (lf 1433647)) (node (lf 59928820162573) (lf 8043744299713359953998) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753663541456) (lf 1098971775351734280) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1543675923) (lf 963877533110681628) (lf 120953259130916) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1080956277062467624) (lf 120953527664732) (lf 93696104730989123407855654)) (node (lf 133605361344659) (lf 105014500835364) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445145505848) (lf 120953527566344) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 7231952437086679138354) (lf 12550627475)) (node (lf 68723839311901) (lf 864791188308672564) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718491165) (lf 1004411581171810364) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 891789699013197836) (lf 1958079) (lf 1958079))) (node (node (lf 30239724216359) (lf 1135024766928781398) (lf 909828287046959160) (lf 30239724216359)) (node (lf 118210990497927) (lf 1080966172667117626) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 134153237332072) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 828743701202665492) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899020807) (lf 3309923) (lf 101160975794212) (lf 4899020807)) (node (lf 925743) (lf 783718699239850024) (lf 108858631192646) (lf 925743)) (node (lf 131405666967755) (lf 14965571592) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 990893079265738760) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 963877533915988008) (lf 882796792335859750) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 864786790262145070) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269451923604) (lf 12818513956) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980599003) (lf 9002677717688710758412) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 900825483422728227) (lf 882803390479368242) (lf 86322065875085)) (node (lf 516151) (lf 1135012667535654964) (lf 516151) (lf 516151)) (node (lf 843877) (lf 107764958199876) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 8117513225325939146764) (lf 17249018097) (lf 17249018097))) (node (node (lf 8486322024707362447522) (lf 7379454319987958022172) (lf 8117450201319434911804) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 963875879145537600) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 1098955282677071880) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 7748515297854340235284) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 945837292588253204) (lf 286727)) (node (lf 3825541129) (lf 981870486713958428) (lf 990895279094595644) (lf 3825541129)) (node (lf 50033081294923) (lf 1080973869248512072) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 101158828146696) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 3424633) (lf 107759119400996) (lf 42333143932939)) (node (lf 1089973376418857106) (lf 819747496258879528) (lf 990902975675990090) (lf 1089973376418857106)) (node (lf 5436448841) (lf 14966128648) (lf 5436448841) (lf 5436448841)) (node (lf 8121147507) (lf 107759387836424) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237139) (lf 1080959575597277230) (lf 7453286339975785627690) (lf 1237139)) (node (lf 1531963) (lf 7600923345159537033262) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 990896932522786854) (lf 8120901705) (lf 8120901705)) (node (lf 139105067049149) (lf 801717706465624076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319067) (lf 927851487487967304) (lf 945853784188928050) (lf 1319067)) (node (lf 680003) (lf 7600923349557583544374) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 122609103339594) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 891794094777729044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 91265370996772) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 8043645193033766928412) (lf 909834883848290372) (lf 11745452171)) (node (lf 44535388921869) (lf 1080977167783411788) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946281) (lf 990883183660941320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3473791) (lf 945870276460675108) (lf 13892706439)) (node (lf 64325255864357) (lf 8043645199630836695080) (lf 1098992666073170000) (lf 64325255864357)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 990906273405468680) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12349341844) (lf 131948912074804) (lf 936842187961401386) (lf 12349341844)) (node (lf 9224227824150620029082) (lf 1116988373153185838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 7453367388276404027404) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 131954482479180) (lf 7453367412465659838520) (lf 319523)) (node (lf 47834058006599) (lf 9298239977124063477814) (lf 47834058006599) (lf 47834058006599)) (node (lf 16376438980) (lf 12818645080) (lf 16376438980) (lf 16376438980)) (node (lf 3490079) (lf 6936777493816350752788) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3318163) (lf 891810587452260388) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 9150512887853136592924) (lf 1098986069003403332) (lf 91277957943849737030778894)) (node (lf 59929625468941) (lf 9150566962934502342742) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255348851) (lf 936846584397053960) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570224147) (lf 783718705078321192) (lf 134148204068900) (lf 5570224147)) (node (lf 101717107957911) (lf 9150512894450206359592) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832787605) (lf 105015306240036) (lf 14832787605) (lf 14832787605)) (node (lf 1153058410315284664) (lf 134148204101640) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 1135014320695902262) (lf 7748461271151486107698) (lf 14698373275)) (node (lf 139101174472891) (lf 900822184887795764) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353181) (lf 1099000917242314812) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 7748542315054057996300) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811120685952419553314) (lf 1135026965952036954) (lf 9002947957855609290808) (lf 88859811120685952419553314)) (node (lf 8486466154191170060422) (lf 9150548933142830039098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 666609712007053320) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 7231970434992514236436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885787659) (lf 3260777) (lf 882808885621522468) (lf 2885787659)) (node (lf 1369155863667130408) (lf 8855220874082240544808) (lf 9003002008747719229510) (lf 1369155863667130408)) (node (lf 131405532717255) (lf 105015306240008) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 882808885621522440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243008891726479364) (lf 1116985077504344104) (lf 8117459196424061763622) (lf 1243008891726479364)) (node (lf 35737953542185) (lf 963865983540690990) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587159) (lf 12818645028) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250203) (lf 891789696731217932) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 107215269232704) (lf 891810588660383794) (lf 103914654638229)) (node (lf 1564855) (lf 117653516156980) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 1004413780866187334) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 990868890010189836) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 8855193845887406506012) (lf 891816087292264508) (lf 1384489)) (node (lf 57730333745221) (lf 1135012667535753280) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 801722100888010760) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 882786898073387028) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1098959680724205588) (lf 1106053)) (node (lf 12349415590) (lf 7084369465202851627036) (lf 1098981670956892220) (lf 12349415590)) (node (lf 99740291233316286277107722) (lf 9150512912042392404040) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 111055640756232) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3187075) (lf 936857579513495588) (lf 10537246859)) (node (lf 31339638579221) (lf 7084387486198430908456) (lf 1098989367538319434) (lf 31339638579221)) (node (lf 7583965261) (lf 882810539720867852) (lf 7583965261) (lf 7583965261)) (node (lf 7986798679) (lf 945864778902454280) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 7305739408983605051434) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 9150449847353957941294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626206978123) (lf 105014501408806) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 7305739392490930634764) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1080973869248479299) (lf 990889780731117618) (lf 1826977)) (node (lf 1728707) (lf 9150449851752004452406) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 122609505861712) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 81369766330388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 1098969576328445988) (lf 2483101701)) (node (lf 102816082649227) (lf 7896107269240841109532) (lf 8117504248913009967172) (lf 102816082649227)) (node (lf 59929625469003) (lf 1117010363385823308) (lf 59929625469003) (lf 59929625469003)) (node (lf 8657969261) (lf 801734195516096520) (lf 8657969261) (lf 8657969261))) (node (node (lf 122889) (lf 878294296783290396) (lf 114356457701412) (lf 122889)) (node (lf 64325524299797) (lf 900812289551695912) (lf 115455969525842) (lf 64325524299797)) (node (lf 12470512451469747699730) (lf 1004418175557320724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 115454627168264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 138551552344116) (lf 990885382684606506) (lf 3959660571)) (node (lf 35738222026805) (lf 9298086850338686091310) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869901) (lf 122607492726834) (lf 6241869901) (lf 6241869901)) (node (lf 2105535) (lf 8117450174931155845132) (lf 2105535) (lf 2105535))) (node (node (lf 1400995) (lf 963883583041880142) (lf 8117450199120411656248) (lf 1400995)) (node (lf 56630151012359) (lf 8855301948771138011194) (lf 56630151012359) (lf 56630151012359)) (node (lf 7449927719) (lf 134155384815704) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 7674647256766074994708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 97862440861732) (lf 4765048839)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 909835983628353606) (lf 855780147877691534)) (node (lf 1695823) (lf 9298276025712291807322) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 97863514603528) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094675) (lf 837761900606865448) (lf 828753596807315494) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8855419032465845207080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482309) (lf 107764957872164) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 7231790286609372577804) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 107214866579514) (lf 7231970451485188653106) (lf 33537050976269)) (node (lf 12953559197) (lf 1135009369000722484) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 1004413780731969604) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 909804097791148044) (lf 1056889) (lf 1056889))) (node (node (lf 96218610196615) (lf 1135039058432458864) (lf 101162318233656) (lf 96218610196615)) (node (lf 48933166964805) (lf 900825483691229248) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820840) (lf 846753699786227720) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211569) (lf 846758099712180244) (lf 3211569) (lf 3211569)))) (node (node (node (lf 5033517067) (lf 3195245) (lf 945859281344233508) (lf 5033517067)) (node (lf 63225878454323) (lf 837761893560385576) (lf 936859779073704010) (lf 63225878454323)) (node (lf 8191291231262545068174) (lf 122608700391432) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316468) (lf 945859281344233480) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1243022086335799300) (lf 95668450787374) (lf 936839987864404006) (lf 1243022086335799300)) (node (lf 11511056563710617616424) (lf 7084369475098456277038) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12618104419557713788950) (lf 134153237332004) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727732084845) (lf 76971719819276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 7674755359649806499890) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 138546787221556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942115) (lf 1004423676470984774) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 990868890815528972) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241189) (lf 6862972507520915324956) (lf 8117477222917199183932) (lf 57727112241189)) (node (lf 48933703852041) (lf 9150512907644345892928) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772246187) (lf 891794094777597960) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 8117459186528457113620) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 81371109064724) (lf 1597573)) (node (lf 12349415590) (lf 7379535384781250838556) (lf 891820484265033796) (lf 12349415590)) (node (lf 1053962173398212802) (lf 9298122893429356281928) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 6979616776) (lf 16175194287) (lf 16175194287))) (node (node (lf 385039) (lf 3416479) (lf 1098987168514752548) (lf 385039)) (node (lf 64325524299827) (lf 8043618178033072422952) (lf 990906273405534288) (lf 64325524299827)) (node (lf 925777) (lf 122604942458892) (lf 925777) (lf 925777)) (node (lf 16712130791) (lf 108858899480584) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 105564055535668) (lf 882798991359115306) (lf 14429905047)) (node (lf 103916399648923) (lf 8043681231726390607918) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 828739303156154380) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237135) (lf 1135017070347386952) (lf 990889781804892210) (lf 1237135)) (node (lf 97926681079912863791333380) (lf 981884780365316150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 122609640079442) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 747678907909849108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 945849385739436068) (lf 4630618117)) (node (lf 1540266) (lf 927827290380402716) (lf 945863681135755332) (lf 1540266)) (node (lf 59928820162629) (lf 1135026961187029068) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753663541456) (lf 945849385739436040) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 663565) (lf 878307490923020316) (lf 120952453791780) (lf 663565)) (node (lf 93091568025198314593337364) (lf 9298059825442386935848) (lf 1098999263142838360) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 105013293416468) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 6980042760) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 864791188510081078) (lf 990885383758381098) (lf 10537361555)) (node (lf 68723570860085) (lf 8855419035764380090414) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 7453376395475658784780) (lf 2023663) (lf 2023663))) (node (node (lf 10773348921001831055364) (lf 1135020368882270286) (lf 891813887195267128) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 122610311331932) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 801722104512135188) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 1098976173398310948) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 783718697629237288) (lf 936857581124190278) (lf 8781505959233624260750)) (node (lf 12322920481182758551622) (lf 14966128703) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16443662515) (lf 882806686598234120) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 900812295390167080) (lf 8117414160427787976742) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184259268) (lf 111063492804644) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389615675) (lf 7748299120674179547148) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164980977407000588) (lf 1080966176089964602) (lf 846774593728774194) (lf 10478164980977407000588)) (node (lf 1135012671898730652) (lf 963875879145439284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 193520221225040) (lf 1004423676336767044) (lf 193520221225040) (lf 193520221225040)) (node (lf 1056833) (lf 8117504218126684389388) (lf 1056833) (lf 1056833))) (node (node (lf 100617059360903) (lf 756690502795198492) (lf 1098979471933669432) (lf 100617059360903)) (node (lf 57729796874311) (lf 8855337980866691924032) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205353373736) (lf 936825693675814920) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 9002857866071852417044) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13624254603) (lf 3482023) (lf 103361341259812) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 927833887449972776) (lf 9002947967751213940810) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 122609103093768) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 103361341259784) (lf 16712114419) (lf 16712114419))) (node (node (lf 1286293) (lf 878307492130979886) (lf 91266445148198) (lf 1286293)) (node (lf 12416639145) (lf 7084387489496965791790) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 860288695038050342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 1098955282677268492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 1080971125838446656) (lf 909824988243640370) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 1135026961187029044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 122608834936902) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1098955282677825548) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999399) (lf 7895990175650529263644) (lf 8117504244514963456060) (lf 57728185999399)) (node (lf 114912455614661) (lf 9298122889031309770816) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722662989) (lf 81369766199304) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408193) (lf 7748542319452104507412) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 8117504222524730900500) (lf 286725)) (node (lf 31338833158153) (lf 864776894657495068) (lf 103361073053756) (lf 31338833158153)) (node (lf 13960290502) (lf 9298276011418640646208) (lf 13960290502) (lf 13960290502)) (node (lf 13429788193594314408012) (lf 91262015537160) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624500363) (lf 3252619) (lf 945863679390810148) (lf 13624500363)) (node (lf 837769598262853778) (lf 1134999473396023336) (lf 111057654448202) (lf 837769598262853778)) (node (lf 7583965263) (lf 120959097602056) (lf 7583965263) (lf 7583965263)) (node (lf 16980549861) (lf 107758045659144) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175943) (lf 981880387217866798) (lf 91266713714726) (lf 3691175943)) (node (lf 16711688377) (lf 9297996778346138517550) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 1004411579695415334) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 7305712370893166362636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 1135012667535679552) (lf 8117504239017405317170) (lf 221199)) (node (lf 565315) (lf 8855274924974350483510) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 122609103208522) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 828743699055018004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3391821) (lf 882796790993436708) (lf 1335435)) (node (lf 10994736874783047434250) (lf 7379562406379015110684) (lf 7748542345840383574084) (lf 10994736874783047434250)) (node (lf 44535388921925) (lf 9298276015816687157320) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 846767993437601800) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3383707) (lf 111057654333476) (lf 11745222795)) (node (lf 33538930286613) (lf 864783492532666408) (lf 990906274479308880) (lf 33538930286613)) (node (lf 16107839694) (lf 105013292859412) (lf 16107839694) (lf 16107839694)) (node (lf 16577781975) (lf 111057922768904) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808402580) (lf 113262784528436) (lf 909820589123387434) (lf 101165808402580)) (node (lf 138001260109995) (lf 963865983540887598) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 882810542271004722) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 846753703007846412) (lf 1007735) (lf 1007735))) (node (node (lf 12953329821) (lf 117660831105100) (lf 846777891995222072) (lf 12953329821)) (node (lf 15369543813) (lf 8855401025763917086774) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 1098993770618060882) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 7748398204264028389396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 828760191729549348) (lf 13221601413)) (node (lf 3154468903) (lf 1134992876326453276) (lf 990899677141106756) (lf 3154468903)) (node (lf 59929625468997) (lf 9150548944137946316878) (lf 59929625468997) (lf 59929625468997)) (node (lf 17181843664) (lf 882803388063301640) (lf 17181843664) (lf 17181843664))) (node (node (lf 1812111379) (lf 1080971123422527516) (lf 120953527566372) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1116985074618302504) (lf 1098999263142936668) (lf 93696104730989123407855638)) (node (lf 8929206034056095482002) (lf 122606686879780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 1098999263142838280) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 1080963977066709046) (lf 7305739413381651562546) (lf 14698111123)) (node (lf 68723570810909) (lf 900819985864507444) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353243) (lf 1004418178241675324) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 891789699281633292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 56627600613383) (lf 1080983768276009050) (lf 936849883469054008) (lf 56627600613383)) (node (lf 8486466157489772093634) (lf 1116994970222952506) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720617126) (lf 134155384815720) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162411) (lf 828743702276407316) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899282953) (lf 3342691) (lf 101162049536036) (lf 4899282953)) (node (lf 532521) (lf 7600842277067709333544) (lf 108858899628102) (lf 532521)) (node (lf 114912858300559) (lf 105014500835336) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 101162049536008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 981891932425502760) (lf 8117450189224807006246) (lf 1220629)) (node (lf 35737953558569) (lf 900815587817979950) (lf 35737953558569) (lf 35737953558569)) (node (lf 134155184144532) (lf 14965997604) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980598971) (lf 801717702841630732) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 900825483422752832) (lf 882803390747803698) (lf 103914386186389)) (node (lf 516143) (lf 963880277192015924) (lf 516143) (lf 516143)) (node (lf 876645) (lf 122608700719172) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 945832894541742092) (lf 17249018049) (lf 17249018049))) (node (node (lf 8486285992611741450374) (lf 756690504405811228) (lf 882808888037507132) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 981890277923455040) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742763) (lf 81366276538376) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 882786896731209748) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 990873288056700948) (lf 155659)) (node (lf 7046897705) (lf 1080949679992504348) (lf 990895279363031100) (lf 7046897705)) (node (lf 50032947060747) (lf 1117002666804346952) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 103358119837704) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946263557) (lf 3449251) (lf 107759387836452) (lf 1946263557)) (node (lf 8929061901273685835922) (lf 7896026211044618059816) (lf 990902975944425546) (lf 8929061901273685835922)) (node (lf 5436448841) (lf 12818677768) (lf 5436448841) (lf 5436448841)) (node (lf 8121147495) (lf 1098986069003108360) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237127) (lf 1080971124630487086) (lf 7674647268860702900266) (lf 1237127)) (node (lf 67623924949035) (lf 7896071250339426730030) (lf 67623924949035) (lf 67623924949035)) (node (lf 1549304248486510664) (lf 1004423674323501094) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141304224719069) (lf 801717706734059532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 963880284506996808) (lf 8117513246216660074546) (lf 1319063)) (node (lf 1614019) (lf 7896071254737473241142) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 111063493083210) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 909808493555646484) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3457359) (lf 990883183660941348) (lf 1089541)) (node (lf 15772016811) (lf 8855301932278463594524) (lf 909834884116725828) (lf 15772016811)) (node (lf 51132458688581) (lf 1117005965339246668) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211053) (lf 91266444738568) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892968591) (lf 3506559) (lf 114355115524132) (lf 13892968591)) (node (lf 64325255864341) (lf 8855301938875533361192) (lf 1098992666073202768) (lf 64325255864341)) (node (lf 50033618214931) (lf 1004406080929234964) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 114356189265928) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 131954482479156) (lf 9002947950159027896362) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1135002771931103278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 105015306551346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 7674728317161321299980) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 136352529055820) (lf 7674728341350577111096) (lf 352291)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 14966128728) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 909824986230177828) (lf 1543577607)) (node (lf 96218744414351) (lf 8043744272225569259548) (lf 1098986069003436100) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 9298140915524447191126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679251) (lf 945853783786012680) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 92369915904040) (lf 134148204101668) (lf 5570256915)) (node (lf 135802102669491) (lf 8855401018067335692328) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443400389) (lf 122607492284452) (lf 16443400389) (lf 16443400389)) (node (lf 136905708437688) (lf 666609713080860684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8043618171440365453450) (lf 864793393975787578) (lf 828760194950823986) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 102259682132020) (lf 12685107357) (lf 12685107357)) (node (lf 138553297944732) (lf 891820491177246788) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 909804096448970764) (lf 1056893) (lf 1056893))) (node (node (lf 88859811084653856798556166) (lf 1117024657037197347) (lf 945857082723811384) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 9150566947541339553850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 76968229961736) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 7305757411287486660628) (lf 3326251) (lf 3326251)))) (node (node (node (lf 5033271307) (lf 3309929) (lf 891816085010481188) (lf 5033271307)) (node (lf 1466419) (lf 9150368779262130241576) (lf 108858899759174) (lf 1466419)) (node (lf 131405532717199) (lf 122607492284424) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306044981) (lf 891816085010481160) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1243022086335799314) (lf 1116999921246863400) (lf 891803992664358950) (lf 1243022086335799314)) (node (lf 66524816023605) (lf 1080959575597154350) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426915254343) (lf 14966128676) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250171) (lf 909804095509135372) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 927847087293972544) (lf 8117459203021131530290) (lf 103914654638221)) (node (lf 1564847) (lf 119852807847988) (lf 1564847) (lf 1564847)) (node (lf 843843) (lf 945864786217418822) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 76972793987084) (lf 3187075) (lf 3187075))) (node (node (lf 2751782949) (lf 9150341751067296202780) (lf 9002902924058358759484) (lf 2751782949)) (node (lf 48933166948361) (lf 7896134310629814681664) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 828743699054886920) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 9002893894868871446548) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 990873288862040084) (lf 1138821)) (node (lf 12349415590) (lf 819740899189112860) (lf 1098981670956924988) (lf 12349415590)) (node (lf 99740291233317385788735498) (lf 8043744296414825070664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 114354578292744) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3219847) (lf 108857557303332) (lf 10537246853)) (node (lf 64325255864371) (lf 7379535391378320605224) (lf 945870276863344720) (lf 64325255864371)) (node (lf 7583965257) (lf 1004410478438940684) (lf 7583965257) (lf 7583965257)) (node (lf 7986798647) (lf 108857557303304) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 107214597963828) (lf 7748461266753439596586) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 9298023799943902789678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 122606687453222) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975708) (lf 7453313345080875483148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269911) (lf 1080973874818842696) (lf 97863514914866) (lf 1269911)) (node (lf 1613893) (lf 9298023804341949300790) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1004423677142073424) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 81370840072212) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 891806189405683748) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8855337961075482624028) (lf 936856481612562500) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 1135024762163740748) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194641) (lf 882798990016725000) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435940873) (lf 783715955829489692) (lf 1098992666072973348) (lf 5435940873)) (node (lf 64324987297813) (lf 7896107275837910876200) (lf 1098993765584797778) (lf 64324987297813)) (node (lf 12470512453668770955282) (lf 122605479329812) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 115455700910088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 93465468403754) (lf 6107144219)) (node (lf 35738222026781) (lf 8855401021365870575662) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369947) (lf 122607492759602) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 882782499758440460) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 1080977171206242382) (lf 882806689014251576) (lf 1466531)) (node (lf 56630687883271) (lf 9298023806540972556346) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798663) (lf 120953259130943) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 7748434233061047418900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79187223900077411688054791) (lf 3490145) (lf 990889780730806308) (lf 79187223900077411688054791)) (node (lf 1071961176664260774) (lf 9150666010240467468316) (lf 9002920943954426413126) (lf 1071961176664260774)) (node (lf 44535523139655) (lf 9298276037806919712880) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 97863783038984) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 878304193193394216) (lf 828753597881057318) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9150566937645734903848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 122608700391460) (lf 14832672917) (lf 14832672917)) (node (lf 8389615731) (lf 7305577262904345001996) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 7674692309255023198258) (lf 51129237020685)) (node (lf 16980123837) (lf 900825483422728244) (lf 16980123837) (lf 16980123837)) (node (lf 6241853521) (lf 1004418178778546244) (lf 6241853521) (lf 6241853521)) (node (lf 8658034753) (lf 9002920912068589207564) (lf 8658034753) (lf 8658034753))) (node (node (lf 127005338443943) (lf 1135039060579942512) (lf 1098979471933505592) (lf 127005338443943)) (node (lf 57729259987013) (lf 7600959383852160712768) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 882782497342062600) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244337) (lf 8117414150532183326740) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597722763) (lf 3244397) (lf 103359999082532) (lf 9597722763)) (node (lf 63225878470707) (lf 864783491727261736) (lf 8117504252211544850506) (lf 63225878470707)) (node (lf 8781650092566125297806) (lf 108864469516296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798452) (lf 103359999082504) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 936839988938145830) (lf 10537312403)) (node (lf 106115288719529) (lf 8855256906177794457646) (lf 106115288719529) (lf 106115288719529)) (node (lf 12618104419557713690646) (lf 134155384815652) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329366109) (lf 990868890009763852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572181645) (lf 981890282822516800) (lf 7748542335944778924082) (lf 121506572181645)) (node (lf 106115557171361) (lf 1080977167783411764) (lf 106115557171361) (lf 106115557171361)) (node (lf 106994141370981130044981282) (lf 108864469794886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 990868891083964428) (lf 3285391) (lf 3285391))) (node (node (lf 2751782921) (lf 7084333436405832597532) (lf 909830485801779260) (lf 2751782921)) (node (lf 57729796874249) (lf 9298086860234290741312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498567338) (lf 909808493555515400) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522875) (lf 891794097059708948) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1098959680724336660) (lf 1138823)) (node (lf 1507497) (lf 837755297698627612) (lf 891820485338775620) (lf 1507497)) (node (lf 981897982089117834) (lf 8855419050058031251528) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 7248052232) (lf 16040943823) (lf 16040943823))) (node (node (lf 647183) (lf 3473789) (lf 936859778536783908) (lf 647183)) (node (lf 29140480991253) (lf 8855274917277769089064) (lf 114356189331536) (lf 29140480991253)) (node (lf 132505178595529) (lf 105012756545548) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130775) (lf 1098987168514752520) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376981) (lf 105557613084724) (lf 8117450191423830261802) (lf 12416376981)) (node (lf 138001394393267) (lf 8855337970971087274030) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 891817740988891178) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 828739304498331660) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1564823) (lf 113260637044812) (lf 9003001997752602951730) (lf 1564823)) (node (lf 11953940559313576148996) (lf 1080963973643862070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 1004423677276291154) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 93464394285092) (lf 2483200005)) (node (lf 1392780) (lf 963856087936237596) (lf 9002956971651933814852) (lf 1392780)) (node (lf 44535388872717) (lf 1117024657037197388) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181843694) (lf 93464394285064) (lf 17181843694) (lf 17181843694))) (node (node (lf 663561) (lf 900827138327379996) (lf 6980042788) (lf 663561)) (node (lf 1499191) (lf 927833887450169384) (lf 7248609368) (lf 1499191)) (node (lf 16309248211) (lf 122605479460884) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943320) (lf 7248478216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 93465736970282) (lf 10537361547)) (node (lf 68723570860061) (lf 9150666020136072118318) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369933) (lf 101160975851576) (lf 8389369933) (lf 8389369933)) (node (lf 2023647) (lf 7674737324360576057356) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414891845003001860) (lf 981902379597906006) (lf 7748542339243313807416) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9298059835337991585850) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1099000919389798492) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 801722104780570644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 846777889042399268) (lf 13355901063)) (node (lf 385065) (lf 6862972514117985091624) (lf 945864779305205830) (lf 385065)) (node (lf 12322920481182758551566) (lf 81368088477704) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880275) (lf 909828284765110280) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 900827139132686376) (lf 846767996390572070) (lf 12013756563)) (node (lf 1515577) (lf 9298275998224501112872) (lf 1515577) (lf 1515577)) (node (lf 120960373522580) (lf 122609103093796) (lf 120960373522580) (lf 120960373522580)) (node (lf 8255135803) (lf 8117234002149041668108) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164998020038606868) (lf 1080971125435793466) (lf 9002857882564526833714) (lf 10478164998020038606868)) (node (lf 1564735) (lf 981890277923356724) (lf 1564735) (lf 1564735)) (node (lf 193522637176920) (lf 107759119401023) (lf 193522637176920) (lf 193522637176920)) (node (lf 17249050873) (lf 936825695286984716) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875364007) (lf 6715371533333206204444) (lf 7453367414664683094076) (lf 127005875364007)) (node (lf 44535120453641) (lf 9150485886046581620800) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 76971719622664) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 7305793440084505690132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476787339) (lf 3424627) (lf 1098981670956531748) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 963862685005807656) (lf 945866979402203210) (lf 92487031319405306755432466)) (node (lf 5436465229) (lf 115461539381256) (lf 5436465229) (lf 5436465229)) (node (lf 16980549875) (lf 1098981670956531720) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220741) (lf 900827139535339566) (lf 91266713583654) (lf 1220741)) (node (lf 136901614297257) (lf 7379535394676855488558) (lf 136901614297257) (lf 136901614297257)) (node (lf 999917328870719638) (lf 860290894061338662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419804) (lf 7674593209172499939340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 1116998271643877440) (lf 909824988512075826) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 1117024657037197364) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876163) (lf 1098987173548294214) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1098955282677858316) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 8855220867485170778140) (lf 936852083566051388) (lf 57727112241161)) (node (lf 114362699792580) (lf 8855419045659984740416) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727060930637) (lf 990873288056143880) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 8117477200926966628372) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p31723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4242094c129031e04b29b6c0e3098d0b1e1b282c6a6d71dc44045369806e0e729b3c39100b602bc1e7536585964bb29b1d233088e4a729b0c07d083d4d7e2a992f3005a04f40d147d1914e1f420aec56102ba4d6e4289359913a1e829aac11302551b8637186e10b25079e0d981e6a64b01f421052ed83664bb27a5cf4b24724c949124f4b9e9610cc2188f609e9749ec2258f4a87070da41c153498dca152c38e533d826e146a992c43908623cba23bc555015e11da8ebc07d084512fe37484bf0a59473e8e7923908923d828e7c447089a3cba7e2cf5d254e112c91a4d3f9002215e42c885693630d5c38c49ab822206a417c812a90ef1b7c09d831690d7185c3a3479980920ea238dc6830e351e1e33280e305151dfe2ce81be8eef16ec02a83be8ee71ecc3b8c8970f0d149630e8642816f02dc8e941bd808a026205bce6320ca082c29280b7238216548ea85e525b21ed43b98877037a18cc30141bd9cc6419410585250b2a1dc48ea92d90f6e1ddc3cc81bd0efe475a409c01f01311dfe37b91d10992135c8e78fc501960adc0784771837a16b2369c4ad09b91b3e369872f0d9d149601a9064816f4d540de91d70afe15ec05b8389071a46f48e791d50846108428e852508c647448e386f7088218c44d889ab0edf1d8438b40b7a6aa398c2ca857f0af602dc8d9906523aa082c21093251e3a011c96c87b10f761dbc3bf883f10261dc469f91c68ee318c473183f70afe15ec9aa84230a2216542c087b30f6a1dc43b9886b10ee175c2b5856d0b6216cc8de90d500c200b406186050882474428e84b7239d4c9610592d90f621dbc4098d3f0176471a69fd33d08c60f948de4105a6721ed205bd3550afe15ec21180b7037a4d5473183f126b2201c3b78813072e15fc2bd857908424cf420484dd097204140268053269104161cb8e6307e24d64403876f10264cf4204845510121dc43c392fd1cc615fc2bc91bd079a018486a81ff00d102de0de91d726aa398c1f89359100e1dbc41a8813072e15fc2bd8d3f26b6144428e9325239e3f1432784b7096204140678421267a471c20480b7087e3c749aec045182305dc04c40b78a66151c608874f016e4c9a9add3550afe15ec21153598b2a0e7a9abc20b25b14d5603e9336a6a71bdc2268608a6a31bdc33b534f835600ec0e0534d8bca18129a5c1ab056607029a4c3cd23794d1e0d28126a68b182499fc80b2673221c43b533185661f1e37c8676837b47540de933120ca16ac8d980430b2a4d0a3bdd3390f8d06f683285ab2366010c1c391d50b2a4cfc3bd839d07a206f23bdd0650b5646cc0218595101e1dec3dc9343840a4b6299fc4310896470403e8f1ca6631ee43bd880f0f621dbc40990650b5646cc021838723a616542bf857b26620e74218843d2382471c7318421267b115423191bd0b62014c1de53318b5644668d991d307e2398a40fc6ab023a0b620dec81f23824cf4407877b0f7216540de481fa3a64cc499f88070ede207c1c3857900d600a400f83d7237a0f2c22a84130bd6446403d9337a66e3c729a0d2d90b9e181299fc3870b2a0e8299ec3870b2a01f478e803d07414cee40f9339912a201a99bc0b91cc54cd631584a4837b01f478e803d010e44640d79335037a419299ac0671cc54cce40f88950f614cc601b8e62a65f198c378828ca65b032c079532b8b4e0adc0e053298d56047428053278316157c3d488a7109d4c96288851d239e4c8e1c6864f019612da990c0f3263f1edc43d8798a63b1edc98dc7770f3203c298cc04707514c5e30d8642a62b187412d53118dca14b2305c3932621181e30585670c0d191e090811f0345190632087310c8d4c4e2f284350c114c462fa8087084103562b585d681a7035406981a2a60b1f6444a88808f7b4c143de44778c4e11da987c38f07fa118c1d4857b084109661b78258a5a71554313847a8e4305940b580950346034c969471f8e3e1cb439052d383660264016816502d64b4a972c1b725c94c361fe8fa0a617155423b47c58efe1f1240cc84d10314c2644a881ea60f1dbc4095305912a21a2414c87d10514c0e2f385e520714c0644a87c6800f001c00185e7044d4bfe08981a290771ddc41d52fd8b620ef297dc77110d520563b88814a5f320943e6425586de0952412c77b10491efe3df88970f914bde44a87bc8f97221c3e552f58b6617623c8c85510fa1e42979c117023600b208ac119022a00b2978c10f021a00b21c0c36907014bbe37281430a594bb603081e8a5d7035c14552e98e6a1cc41168258a5cf4b9c17782e105da2a4a973d2e7172a0b8c55852e785ca0bc454452e581ae197414552e3834a044409551c5a5c6471422591aca5c710e421991b8a5bf0f5c1f883ed1d2d4b660d581bc9e0706cc2c2828503d50a4614892df25b13ba67818ee905423ca296fd2df20fe0a4c8af52db8e6a1cb4118832e85234b6c1548291054a4172970c7350e5a050419652df852e0ab4824490f921e25f496ec26511f9243e1358261121d4b6696c92dba5b60a741599046a5b741ac14c9152a5b3417c8a182a123514b5e31b863b24254b5624e849309323032969c05d03454b4617e811102510e6e1c3839aa59f4b3c9688031006a3b3a968d2cf1bce00ec6e652cf806600e401f8dcea59b4b347b8844925754b3622584471ed9) (ReplayFast.packedGroup 6 0x4e9a848c36f273d3f161f293aa916300cc07848af8b3e4d42456c5a7266122ae2cf93529153473c7e248a788724e42452c44b271d21ae01b93988dc71b8c435489d86de4eca44dc36126f9225e0d59384912b0e1c9c4488f870e4da2443c5eb26dd21f61c9909090b30e2497e484d807e4caa3bfc1ab0efd1c6e3af871a909716749a141b9835606e2112c1af044908a60d78228844f06bc11344178716105a1dcc38907710efe1c483be85930d9416441d1835a07420e6c1ad0399073e0d681ce839706b40e544138716104a162c36505890b0e1b282c2862b0d8c18a424d86ce09320dfc1ab037d06ee0d581ba844706bc11141c183560702140c1b1050109fe0d8827e86eb0d841ba439d870e0e72402c04107350e661c3839887430e1c1d044b5871a12d21ddc38907750ef61c483bc89630e3425844b3871a12ca3c1c8050f05200e40288028fef20143fb47eb900a1faa3e9c8050fa5062e42c818a8f4b21643d2483190b220c23fcc85910951e4e42c879280271fe400947bb8ff21eea3c7c7f90f1d1e2e3fc878a8fb71fe43ed4779909a1de23c6c84d0f1920f6426883c8efb21f43be482f90fa20ba40ec87d1039195644786548fc3223c3f04841911e2102441c89d1135212644e8848904f227441347f1913a1fc23efc89d0fbd218645388608f03229c3c04847914e211a415c8a710551fbe45387ee8fc7229c3f1487b90f6220a421c87b10851fb643d87ec9043221c41047d7910e1f5a3eac8970fa91ebe44a87ae8edb22543b64835912a20d2395c8ad0e5521fe458872a90cf22a43954865915e1caa431c8ab0e552186452872a8cab21fc32a457790c615da42fc8610aed217642f85768f5f21742bb47ad90ce15da3d4c8650aed062e3d6818a8f071ebc0c547818f52062a02bc78100ad1df63c1805680271df400947798ef2004a3bac77500251db63b680128f431584428889d0f4204d40af889b0dba1c0c42788a70fde0a8c18b431386c60c4a18bc363062d0c661b18318882b0e2c20a44b7871a12da9e9c36b27a54c462a89310a75b0da49d653938aa64e4a9dec1b527794ebe1b593aea6cb17149b2538b8bd64e2a9b0c39326c14db6332936ca3af0e4c8eb534f8b464d3a997c1b7265d21de1b18876a64b0e4c992477787121dda3ccc38f0f314c661c79318897f154425f531586de4c52977c54b25dd095e1b7825684bb0dbc12e447b8aaa11ea1d4c38f075114a62a88528884b0e4c212441f8726107a20ec39308394bae0db92ea88eb155423a44738aaa11ca23cc55508f10b5e1b682d685b70db416d42dd86da0b72198c36b06610cae1b5832a86530dac19441e9836607a20f2c1b303c907ae0d981ea850f06dc143428b836e0a2a263c395098d078e0d981e2879b0e441e645058aa61412281c5530a0514062a9850085ab0db416a42d986da0b62974c0a725d10a3e0db828e851306dc144428d836e0a3211bc1b5046d0f3e1c883ce87970e441e543c787220f1a1e4c391079110861c9842088470e4c21144fd8aa613f227fc55309fd0df61b4837c86ff0da41bf437b86d20dea298c5510a6114b62a8852c8a571544295452f8aa214ba9f1c39127c54f7618093dc86b3069c1ac53298aa64ca23c3c1b70f0d207e1b6881ea7ff4bb420247ab8f56062a3cdc84d0f3603c29fec5850d114fee08981248fcf223c3f353f984ce2d8a982d30504f94fde30e863ea7e74fcc5b153f582220c2c09453f384ce2a129f8c1a502494fbe0a0817ca7db19d41cf880f11094fae0649380a7d3069c1c053e783520e029f2c06108094f8e03085c5079d4f8605580a700590e7e1c3839ea7bf161c01181e6a7bb0db4350811105b14f6e3ae855ea5b7052496d53c182264f029ecc33727af04d40af53d590b6057c3d3c8050f4d4f4e373832aa7a3186430b8592a79f0db408882d4a79b1afc9e5c853111b223c4464f578862112c7ab53c98e5e1cdc38b5381870e01040789381073d4f1e1ca838f09c54f1609f809502f94f0e3b08718a783154c35383c30a054efe202840908c60f3a9dec3930bea164a196c36b06594eee0cb8122a773179c0368577044e219c3e7c7f90f9d4ede0d2819703014ed62e185bf0e8d4ece115832a84fb06c413e53b184ca2c529d7c6e7065921ae3b0886aa75b1d8c1bf53ab8b62014c9d4c5d910df01a44378789909a1e229d3c11105b50cbe1b5832ea74b0dac373832e830705040c153a38e9619b4381425b86de096a9d0c369034e0dea9cfc257273b189431085928a1f13ac287539b835e01b411453978812101423483cea43b4e5c92183e524394e5e1f883d924c94e569ca93971e6a10c47bb5397a72a4e5c2178f38a7330fc42cd839ea72f10d49cacf551ea2111c7964b21964209845ef5393822614029c8c437086649229c7c03d27114e360c6819702494e2e0d7807504514e262d083a0901f21344075387831a065c0955385819600fc15b931d26554e0e426879aa70320443cec7f90f394bb62e292eca6ff1d8c38e435986b21d8c1c0537d8ea20dd29bdc759093a15829bcc0950e4201640165377870e10f42d0839ca697167c01a934aa6eb168c2f381af00da4d3c1139373a6021ec29b8c3910aaa154c1e7536f80ea089a848c22d045e108a3ecc8950fb104b609685a70b46493a096d08f0b3e)) (q (ReplayFast.packedGroup 6 0x14dc2b054f78a6a103423f9276a9eb0d541c054f38932158aa78c69902160b22a72c30529c953be3f387f2a7e715149f954ed8fe2219aa75c7bb0f5953a676482032195539e2d4839ea74f4e9c38354e58ece0e0a9f9c33f27e5538e29b8c3aa9c35384108820320cd538673382051c19537e3f5885aa9bb4bcc28154db826e14e4a08855ea9b31a4c16454d78db64eaaa6ac6910d8548ae9ca88a72456112c94740dd81c203740d154d38982153aa68d2891ee210cc9224a558a7e150429a8a54a99f12e427e52cda59a4902a66c36b0282068aa65c141065d532631380af08f1524e0859492a98f529414854c58fe21ff2a61c141275d520e0a0948290fb189c9bc80af04b621f40ea81d7079a11eaa60c10b0d32062c3f482c6a97f02ac0ee825aa97b03e407f802ca9771dd441d84b6a97312e428054958c4e5252a5bc255033a0b720c0c0fd030152d62489462a9670d241bd54b1a91a057aa57c5430a7e2912a56c737265e0b6242ac45f105f20bc42a54ab85aa1a9414654a984e221daa53c271062d5276085949ca94b035c14354a3823a140aa50c55f293f4e9c381549d86c61a6413882c70fd621faa4dc09f013a2cca9d5c74f275552669f0825aa92f0e541c9852aa92b02bc12d54938d320b1aa48c12b025203fc97848338f0620ca5e7c6dd0db62f3aa47c7a702c152363d287f4a7e704d436e93f302c11e862a187a0a91708b412c548982264e12a42d2fb10b951de0e9825704aa1cf4a3b546b88c2117c2d8946b082951de0ce82daa8e712e4994541386925222a00c22b26f302bca00536fa5f620225c1d36f12612dfe976840696e74bc40954b63846252125a9c84910a12bc60b087a510012846a16839e926328445b1826b16fe24c43204a1194224de4a3b8b7f274209a4a394a1194224de4a328b7e94234de4508826515e2504c044948916a604d45c18b72a91351741158381031a0644a2c54878e7250aaa09c26515e24de411d8b53026a2dcc0488b838a82504c9bc833f28be2e0aa42c2830059520e11593a4863304d418c54818226140a18cc33f0631515e424882ca69303f40934a858e5e1cdc38e493192624de49a4947716c60984578861d150a2e0c5bdc7610c7d2a169bc8931269251dc5b1875d04ce2a141308af116e62dec2b0885b10064de4a3b8b6328ae2d4ca2e93f6a8af1d7419c9456a69324c49bc8b7f04d609a45b18a8506064e8211dc22b04752dee9bc853f0a6a2e0c5bd8761269151fe3518746a8fb1034a3dc61508bd51e63308746a8ef069ca3ac769070151ce1818a84a8e31764a37d2fb0f6551b640088570ac5516e0a0945aa8d720943d454698be608daa33c4b90a5a509e39b8500a7f308aca158199274924c64988a8527f2509c9bc94658ed24f9aa28d4630d2f0cfc34b493196e628442a08091284e18aca1c8b630eba15841308af112622e0c499c76127ed24c6428935926f224cc49883450d2e05845a9812f026e08ac5bd86f1065d509e5b98a1116fe129ca13945117064de4a2f54518a824dec42787ef04ca2bc4057862728562d4c19f9450a8c7150ca30c74f0ac1517e3b193e6a8bb08ac3968731065e0664a15545b84565166a158739065d51462a18135282602249bc824104420994578822b16a604d418cc6dd06314bfe2a992fea6f34dbc9bc53bf91061ff240ec81d10a94de69bc945116c60d6c5c1875d277e0ccc5b9853f0ac2216c4019457a8a60dd2a2ac0fb01ee00b2a29c2df043d51461aa9378a89f20c4432544d81fa04a2a25c0fd28934e34a0b544789724e4a43ad2fb10e951160e18218a887039ca1dc2df025150b63dd8810a6f34de4a1d876106ae50b2a20c6df081a146aa1fc11505b550f60528460a8772dfc9bc8357284d50e63b49404a86f1bc4298540583525012a17c4b90a614de6a178b7f14222e0c2a1874f06664de45b1835d16e6124c048856104c2214442d8af126b2200c30e8163113650ac07382df286b06440ce8122a86750a428244f78d32042c27b53798a861d3c199893312620d245a993790d2f1b7409a83630a861d3c42788510fde4d644418319062e057c0b087050e064d0c03685e70ca20324048860510e64c043ec87af044e09f434b861310c150be5088b83285e2dcaa18c11105b150be2a1874f066612442ff856110a2220c38286dd16a60d24a13540b8c1e502aa16cb6304c24fdc578542b84560962a14c7870661509e1358b62a80b0c0c1c147aba6b21eaa9f9c7050f4f1e9c45153bfa80a4efc9f954258276146aa11c237047d5086110823ea83f06440ce8124a77f0d545c1936f14221d3c2a193bf0ac14eae9d58560a83b050c297541b8b8a0f32a0cc1050c11505e0d280fd02fd50560a686f10a5d1e4e3c98800a8274deca08d35b02c1503e69f8560a81b0444093540b813e117aa04c16126b61582a02d4051509501e3b68806a80b099c1ab8b62a807187412c54018c4e09629dfc85126b2213c3f7833306922d4c09a86dd0632058411093b9811208fa9d9c0fd02494eae38293a7910621429cfc80f0f514e663e787aca7232184427538f8f02213a9c4c18b10c94e161e08502a6fb1b6c99e53798ac24dbe2498b72a6d3187412b53538fee216a9a8c0e30cca0a329a1c7030b3e1c12998c04526f14cae1c993bea5fb06bc9dc51cf86da) (ReplayFast.packedGroup 6 0x201c28e839d088e321aaafc0432a9e31dc1eb934194224b62697c27300860e1c5c281b110ba1eb440a87bb19ea07b496c4cf5aa9e0db41b781e303ca013400f858318ee31ec21083d704eb115442c427380860e1c5c281b10862179413a82730f521eb442f880f0f764ce49a0839c970b553c2d88c7684eb1794218804303821ed499c8d0284e70dac1b6827504e62e12674cc6304f706c4aa7836b06da0dbc69781ed0416078c0f28cd519b233d4678804d003e160c2d78387006e0fc411b8cc90bce09e466e842108aa21649838815100e2174447865319d2338213cc5e7070e06c41b5836d086201d41ce88070f5e1db413d8279170934beaa78d2f2abe353c66c8d7b2ac70fc402192d90f721ecc3c492fb0c660db41b785d70b5e07acab0c04d00d1557e3b88cd519e23394aaf8cdc99cb00dc1f2805308623392aafc0370b620f940298389036236cc66485e713321ea43298ce119d23396672839c99d3111c2658ce8aabb160c0f54999806e0f940298998a90b00dca42555980a632e2a42c3e51b93014caac4771806a0f943b84db386d60dbc6c7c5f5010e08da6b8c7b325f634ee31985d69a5f35a46bf8cf5008634861f8877099cb20443c580688ee3014c5de41938ee20e8c0c94c918b620e2469d4c0f885618120c9cc672a9e1dc42ca85ab06de0db42bc81e503da07ac1b5857b003e08dc2be8021051e303c02681931b5a35c41b5836f046e324469048afaa5a22ba648cce507ca00d46d981af0b620e246488d2f05421dfc3d88d3ba60e1ebc42c85eb0bce11542108d8e992319446974c0f9922323c63b8c8b18c631ac63685e7071216c40d5865105421ebc3d881ba83270dac1b7823703da553c0c98c91191e31dc6458c6318d631b42f383890b620f8435a81ab0ca2067ea4285d88327553c6078741033e140c0f6955d07c6064c69d85b10d6a33d46e480350c66212ca3785d69a7733b465cc035177b556496c49998f1201a20c9c3e30e6a1d04365836b033e064c1b68c1b13322ef45cd84eb19723684692c4d1024932e61f1838906d60dbc11b85b10bb221a4983885908aa108465c8d3b1b92349413b85e70f5d32e61f185b10bb221b443d955f19c233746788ccd09a2132421a8c831971557e01a8fc4aabb35dc66c8d2b1afe00d432882a10d6a19d4a96877e981f1cd43a086cb033e140caae955f1aee35fc1fc86b5181d557e1f18c0b0a12303aaaec7350e821b2c6488c7719161ad41f08c0e8ee31dc4633555b84d6099458555578b061082aa9c585051d1dc6aa7819f032604943cc840708fa1dc26d3c36b06da3312641c5990546554a5e6c4b5175320ec40b49318b3a51c43bf47718e82553c0cf850306d61cd40c9836d06d204ac09284db09a21b2ca52830b03da557c3b88c8b2aba320a3b8c7350e821b2c1e880530ee236b46d98d2f19ca0a8401a955a8ee30dac1b68771006a33b467a8ce1199a1ad42758931179a09c45d4477180a601a43b887b31b4e37146768d330b4e0a840df4da780a601a43c293070b62555c1df84eb1b4d557e39a87410d96557c6b8555d992231b4aae8c62aabf35dc66c8d2b1afe557635a82a11261556e3bf95598ee601a2aabc5990d6a3f12aaac0a50315550e064829f2a854cd622a9334aaa7194468c5551907a1ee2aa7c36d06de55362e2806103d5552e3d887b526124ce4209848b0c091e3603787b90f1a024aaa4c4630c1554e603a85eb0829346635a86749a2b0dac1b680e30cca0a3a686d3390c0534262cb8d038c66181267fcb6104c22bba662c65d05112d5619b8b5498cf319c6624cfd82ee33e603e80989957179c9cd4c6799fa07b4633803519561ee496c85a31a2932ae63380351a12203c6558d030b52551a655d53919f233fc14f8cab0542136c68c4cffaa92340ca9c8cf9033e0dac0c98369024a552c3db887b09b6135c07e8d191a1a169c32886770de61bec1ae8cfeaa9733f4633803503da06e2aa4ccfd18ce00d40f685a9037e1ee44078d092a8f0fbc1cf4a05940e281419c8a12aa8b1ad45c155418f664bec3da93390b3a18ccaa0554381e24c7c3bf55418c0a15ac2ea553f87ca16c4a9ec053077d54de01f9536aa77194c06884b4aa7333f40f6836b06da0a2414394a50cba030c6558d19056e00fc2d39537a63a06faa9ad533038154b643d87b69a2354b41854cfd98ce33f468855338f6e21ec33a4cfd998a0da467e836f041654c653b826114b954be0cf8193024954b639a87410d9533f6a968cf906d60db41b48cc505260a7c150829919fa32ac68c8cff061603f4341835caa5b0dac1b68289294a19746558d19056e3312a95c343113554a61b186dd10c1549ea938b5706722d32a93c33d06862ebaa92c33902161a6413882e1058e226c3f187faaa47010c1cc9521a85a4b62a8fc1b50366095aa8ec7650c7d51e63319478aa371a4c13882e50589546636e8704a91700b49f0948aaa2f00fc0dc551581220582a89c5ab2631544612c825b045e075c2c9547b814a51eaa87c83b0aed54362538408aa174e4ca84c72f0e7a18faa83c75502b9527e29b86db0e9e518c1a3949e90ab027c42a8562aa0b06a41bd550380a200dc034936b073554060a686f10a5953fe3af86830d9952863a794a0826702340998160a9fb04d436e8316a9f70d449d254f98e9e))) (q (q (ReplayFast.packedGroup 6 0x6400a85f504fa184c6f38e1f1c12032c2cf81af00da02863e5956480af0e3441a876d096e12d408480a103920edc43b87f100ad184e13e826f002a00640178049074a32ac2fa85df0c9e0e340d585a70d2a070406580cf0f621edc62f8e031bd64c043d7887b115a4dd49cd86770cea184c36e874b0d1e219c3f8831684fb012413e869501a2032c6f646958b4e005400c802f00920e94655864f0bea07043db887b0cea19dc3a581ab0bbe0e343d887af106a160c25b84b509d21b6c1e695850d2a38e42758e3e8d2b1a540d5806d26ea1db41b38613021202840e483b70efa1caaac2ce431d3a01b41db876c84fb005400c802f00920e9465585f50b06177c327838d1bce387c7048e0b0196167c0d7806d0f96089c1228e192a9612d441f883b0fb6004c2bb827d03920afc0f58e06aa9713a4275954a8f97160c2ef838d0f9a1f2c41e877910be12d427483b72a9532ae6558dc59b8a0a841518de69b8b37b415b8e0a995717d42c585830c9e0e34146828b061a37146f38e1f1c12032c15781af00da32ac70687cd059620f43bc8e07096a0154274954b879a384a6e2c5f50bbe06ac15b85a7055a380c6f58def19560b2c3e58de910be16cc7004155809200bc00c80151c0a38840aa87b11b89055601780491c0a032c7108ecd0b46055473f954b1d52006400b9301106a561c14f8e592b12108c28884b70c925612ac4c58b0bea0a34722830d1955561e01780491c0a032c7108d7b1d9955969cd830d0519552e76680491c0a38841d2802f003200542d18dc508721ec43da954b26124ce4ab28eb29b8b3714765554b80de1794aa55585851a0c3418d8cab1c894d3e990934eab0720d43ca55818792384aabfc3cb1c2509fe186831b1c160a8c13f557d879a37d2abdc31b05960a1aabccdf509d637f2abbc25f25b155d637285289b8b16740e092d9053e0aac0f681f51cb239ac71982cb1b8a55ce2c281e882ab0ac40aa9321038155c6338956f8bfe174aab6c1ab109955ae2fa8422aad351bc96c556786b6090aab2c5e50872104c99a8604aac7050c2984c0f8bca18c4607501387f2404aaafc31b0519554e994828a882701bc2f28412aaa30a34186831b195637aa6bbc1ab1aed553e2d883e500a60ef2a16c2b50f8e0554442938326594e7e1f29266a7330b2c0f4531d87ee18c42eb4dc585560a2c1658e6a9b6736cc1dc4db990b236ce5d484b2882710e42094da785960a2a688cd11107d35ee98e934e9aef55444264d71822613fa6b7c085010e0cba6b4c57b0af2118c1e5801f0841358602181c08faf00ec01a8dd68f831f5c3e04d4f8b52010c96c4d338eba1582697c75706ea224c3614d2b81924c7268fc0d11a3d348638a835c9a3f194c25b4d1584ca073a449c803112534463ce80f099eb0dac1b7836916160ce45804cf1a5ee073a668ccc919a133960f792d899c30064012809899bb0e8466cd33f0c09334668a8da709c5333601282868f8f193c3e34cc986d60db4a524c918b160a22647c5130829321e0dd8c7f820a181263dc3e51b81024e049853d262531de2d885d698db09943024c6b837e50b41ce4c678b1608da5c2c5eb27324e2a4ccc08d0ed909ce98082288327064c13989990b3a166c66a49999ac216a46764273832609cc633427ba5f6175213cc58b0d1109ce13d82731b7209e44cc8ced054234ca4cccdb90cd2553c1b68369170a33646788ccd0ca20a5c6688c63133207b46884b859b72553c1508c6d1a5509e666a82a11a4d09ceaa782731a9e358466a8d650b6231cc1f2820b006a35c40df427384f6553c5c28651190e09e466c8d7b04e6082cab14273aa9e35ec1398d2f18f6179c6d98d1e84f3321c13c8cf1191e010c6904279990e0f5c2d8865103620e1c1b5836d06de31ac6318053006e26640f681e303ca007c2c182371992179c13c87a919ba206463f8420933316c40d8838719ca33746d98cc90bce26643d44c6b8ca20dac1b6836f19ea07b410581e303ca34bc00f85830bce08dc6354b8584f6553c5c28d7719da34cc0218dc503da06fc3dc880f18ee0e7a5c2c3872a9e324466c8d2b1af606ac0218d151b8a35bc0f6864f037e1ec43dc87b7101e21ec43588950cee2e14653c5fb0f5d32461eb8d691b8a07b46488cf10086322a648cdc503da34541eb85b1070e0dac1b6836f19ea33843278c9103d6160c2c2828f004a035c11b8ca7199201040d785e7273e0e7a648c3d7070e0dac1b6836f009a007c010828f18c6162c4358237100e33240d78c909b8b0dac1b6836f03c60794010955299eb010c1eb8c8b942206fa13dc27b19ea322a6e0c05300d135a6aa78d271b8234aa67ad54f19ea35a46dc8dc1999a31b60218c6d1a43082c6904db986d60db41b78dad85120a1c2c28d7f804207aa67ac36b06da33d26b4c36b06da35a46628d2699eb34ac6628d7e99170dac1b68dc5198a34ca13dc27b1ac2321e6438c8a993f01ec11b4c87aa9e35dc1ec805319da010c6e0836d06de080c96c87b10f724c1c407888f0172111c2188c9f1b72362c03e8db3190e07ac00a809919d305ec11e4c878b0616bc9928c7f88aa0ef263bc3d51b5909ee13d8ce918e6323c1398c7b1b6631dc2f38c6a98ef09cc63d8d2f0ca6010caa7836d06de557c0f681e303ca33d400f858318ee31fc983842307ae) (ReplayFast.packedGroup 6 0x370c21885e50082032c44a880710224c243ce80a1082a03b4650807502b2348c11c8d4a8efb370c4338d8d18aa358c21885530aa20e549b68d350efa32fc02080c9112a20443ce80f1053e33ba3bec4af1b76370c62a8d630b42219c6c684310bca134c6e38daf0dee268c9a28398895f219c6c684af00de32840358bb9197e1cae07e81bc895f06840ca812510ce36346e185e518aa358c218877d100e4c2420a872b099a368c6d784af18ba00dc646477d9b8631546b185a110ce3634218877d073131566558da3191e371c6e188671b1a1cac39d87330e7e15446d786cb0f96135c6dd87170a261bdc2848c54995706840ca8d24991f06840ca84db0249318e505853916dd317e21983a098bb15542a9872b09d635e49f18d13035a219c6c6838b0eda0144646486790ce368c622c5530aa2155420f841d004a162c26348678aa2155443393611941219e6778c2910ce348a614c5510aaa021c2fa842490cf370c39585551852358c64680bb1b32128c1fe886698530e3403685e70076168c452880710224c043dd9577044d302e32e828c9773039c3e54a498aa22696379854e93470fbc64648679af213ac6d7483d808654841d047f988920e823edc5530aa230cc29b8c368f9f06840ca812a8efb32341f78dae8e5706840ca872b024a154c2aa8c290aa2311429a8dbb0efa039c2a885550aa6311429a87330e7e03f426c8a490d9604dc0489507188d1cae2aa877d1b32128c1e88c5d0e66154c39f8551013e1cac4d28c33134632343e580e701fa28fc29c81371b76136426b84cd0d96358c2028da3186a4f8c3aa8d130ac20574427808b0f020334047839b00a2501a3e5c1a1032a0492395c1a1032a04943e58dbb0a6a1caa3e5c4d71ac61f2c6c684311b851f2e2a8855526c232842258dc28efb154c2aa8489092630a2395c5530aa2150407e8a4e8d2b135c092468f8dbe53b4a5446618eba1b6c29b83432a564efc381461387a2154c2aa8daf190a0fc41f28d591ae60f241e380150af20ea2290c0d9098d11e61ca936c88df0adc0df44139a2a175a1dac74f0e0d0ece378814d065d0ebe2f285a119b909fe0d483070705085e0d9821684fb0184a0d4223893e11e20e3d3cb0d85055e3b286d082ab0bf416d40a3a6de175a046c2111a75015e0518e19014601246f3815500ae071c1578e0d056a383c6e280cb18c631943278019002e005425684e1011a385421084230a22148c2a485210a8e12dc41f87cf02ae0c3418d8e0900da088c9bc82471c0e07261658f030515055e143835d059e0b341bb8379034611bc3a3408d8092379c0e382af1c1a0ad47078dc50196193c1d2802f003200541c6806f011a20fc41c883b0fb6208470f859f0bca104c0ab81ad035e381c70482cb04fe0a1a0abc455002607242bb408d8092379c0e382b51c1e3714065864f00320e340ab808d1c0e16142d781ad051a0c3418d8e1d1c1216645c241c78092379c065864f074a005c00a8e1f038e20f441284b7096a144427484231c2a386420984eb08aa56020e3c64f110a38640e38e1c839316bc1da957e838f166468c41578092379c06584b5011a13ac2e28e128147055444b80a2821301540e740a382aa169c3278049005e028c6e28156814705542d3864f009200bc0518def055a07043db887b021219d2051c049038e05542d3864f074a00bc00c801503924b643d887b7260220d443d84b509d237f42758df5079a16140518e02839307b413e9399039109f62c2828b059607260f78de8838f012401780cb038e1ec44258e00838f005c0248057019603446f6800f02aa169c0d5864f074a006400a838d095a4c049848835038e0acc6f88e032aa2161433081c9084637dc2f28439082610543d78455095e0f2c6fa84fd075e302a0e4c64f074a012400a8511096213a41e69578838f032c024864f0b4e00bc0abc1c10f6e21ec33a81571bf9042635c8dfc814722b4aa88df080af05543278049005e00642ef858b00ae03440658ded1bce169c05187b10f6e4c0443d8dfd021219d40abc6b51c010426159828d1be20c3418d939b1bd5028e2d3858b03820ab41458def059633946f4405782aa07242c585df0c9e0e94024802f003200541c680571bce37dc0d585a700de028c3d881c11b8a0acc156828d051637c46f7830d06360b2c6f58de927364b645c287cd038e1de2051c5830bbe0e3441a87af0eda12d427483b72af9015e0aa85830c9e00bc02b82a30146344404640a3912e055202bc89700ae387a050c06f086e323a046c3a5002a12d4aa58e1880af07242c58583074a00bc00c8015095a167ca168057011a06ac70a8e091c16383c21c831b051e3864994954b134502362cf85df0c9e0e34050808d0f5d028602b802f0b3e50b42c580190f6221347048e0b2abe383a046c057005e167ca1681c90b06193c1d28015071a20d425b84b509d20f34050808d0eda0edc70982b71af502360378e151c9639c471d8e91056e4d3c18d83b3011a2ee2050d30906c621dc36f813b0fea1fe4050876d00de385428d82b702ae4d3a050c109076e3a4420980a30315015e017859f285a177c327838d035e028402b87ae814301b40d7802f0b3e162c2ef864f074a006400a87b1109a0284705405780da06bc980939b00ae089a0e4c58b0bbe193c1d28049005e)) (q (ReplayFast.packedGroup 6 0x2ef433a83f9134919d65de80a10cea15be01a859d011a15bc43846758aa6155433a456f8f761482278d373271502ee2a985550175116698f8c54814316cc2d88bbd0142082c27840a18b6616c42b78c350ff20fe45dc856509e20a843e584110142136440584db08b2111ca91456f8342065409585b10b6615943e584f1006a15bc20892e50596341c60a87b925b130562d78789182915be278803501421f2c3fc85650ada15bc35a8c5d10d6116496c87b710f60ebc26b880a98bb1594a904c358aa6155461a4bb98b6216cc5dc89a498b7082c0df4c47aa5a06fa5dcc5b30b62311c5dc8410988f323c6234c55807e03c2623c4590b6216cc2b284f1188e082c5de4601a6721802623c04307da322a61acd2d27c633ea60ac5530aaa0f1c9b883d12ac12ef62a9855518f24f8c6344bb98cd216c42d987330e7e1b2caa289a4939f01445de48a58f664b62278c5530aaa13c20e6c2450399212e102800290670b2c14445f984c22c0a2e9c5f90ba51fe62d985b113490ebe37b86708143154c2aa85b30b6219d2049c09318524ee2049c00301261f2c1d781ab0b3a00ec3c787b9101e135c0508d551ace179426684d709b21fe23c7c03b109502861cf83ed01410ebe1d7803118c915ce5da826515f90ebe67987cb0126000c2b984d709b2364c1d78d6a8ae7000c04987cb09ae20cc2cb856b0ae617946aa8d870c66229435a83ed0f1e2022419c0930f96135c0018597099a20cc6c28d55071a18cc2258cd9114920ce39f86690e66024c3e586cb09ae1d0c31f8003099a0e2c21c83af0b2e355c22c8d590c9e1ad4681863310e6273c3d743af88720eba3fcc38b0f621ee44078c5f1aae35ac22c864f0f5d1b4e2d9805103fe073a2acc555094d14862ce93568a2b167496c44f18b6616c40bfccc727c6336a050cd5918be361a049c089032a066c04980a1197632cc0bf84371986000c399873f196e1b2c35a85170a2913be29c8a388143024c36980a109de13c421b87330e7e1b2c28a80fd0a2f14e452245158aa230ea278c6d301260284277843709a2000c27886b51b3a144c2a8873b0e6603f452085430e2e30f2278cdb51b52144c2a985510a1230ca277c0031b2613c427786b51b0d13c6399873f0d9513be0018d8709a2361427784f10a2a0fe463e45158aa2308429c80fd147113c62a9855107fa35b42758c4d0a6a30d2277cd870aae360a22dc83308bd11662a985550b6616c405dcd0527c63542050c6d30126028405d8d5488af145c28a93888177000c6b58d590d6a316c39f87330d96154c2a8855518ea00c41fc80bb1a0a4f8c6a88405182a308460d845b08b2156428b851509e213bc9c440bb9ab20fe46b586b50b3216cc5dc40a18e7e024c39986cb0da6000c2aa859b007a1fe44038809260e4bec29080a10d6a115c2d98c8503fe311c05d84a31b29311e001859b07a2311c20444578006154c2aa8d0b27c610144d28d87190a553c22b8d951047155425140a1904602824d2c5530aaa342c9f18d728a43000c29085b30b621042290c0031b6a0fb401e859b0ff2201c40492fb10221e2c26e85210b0a269467b8c93041637024d2d2f7000610446c09371009a324c0ff84129047166c2b685b30b62104401e85530aaa1fe4406887b0ce21bdc33acd1727c635f2208c5530aaa346c9f18d808143112401e859b070e154c2a886751b261fe44039309014213741ca936d1a7a06c43d78c3b0aaa104429c80fd149914862a985510a4102862a985510ae2192405085211b5119d601e859b0ff2203443d84dd0b36154c2a8839526da036426386490ce219d437b8cf3054234da369c0930006154c2a88d891b7e166441189a51aba1b4c6cf839526da34c46d5865107da1ad49f682a119d51b4e6c48093104626943694c478aaa175c31584a6934b000c6df85990e661cfc2688d9f0d9636ac35a89a507f232224d2c80b0aa615544d284eb1aea4f8c6878c89177301440ff93a8934b154c2a88555189a311c2068c34904700c4644480b8aa615542d985b11a1e4f8c6ba4093904632ec659809319811e3e97d85d2812701bc21b80030b2e17944d28cb5099e32c401e83a1100e204440593090f1e4ce404949a58bca10dc00180a1261221cc4d1c5e51a110ebe31983ae912b197406b828c9047134c26d87330aa61cfc2a88895134635646ab8d551aba144c45385e5186602842848823187620ec36883011a3e4b9469449a38006165c1c3844b114a202c99c89a31b12179468149a3870e2294405933910221e3c4039309089600f400185971346361c1f68cdf040a548a4d1c06f0bca024e20a806f0125225600187330aa61cfc2a88d911b7a36c46d28d670866144c2cd803d18660e842848807187620d436883011a3e4b9469b48678b52358241cc5510aaa4d823bed307106a12d4259856d081a0ee21dec0550b760ef2257d3cb0d8905660a889a48007219c6c68dc30bca31546b18431095e36ec3be8da30a26000c0ac8dc70c9e12dc0078005082a4cec44a415982b233ba001c4310bca20e441d8821101a1054001889482b3056465f8c551ac612bc6dd877d1b46219c6c685131b86168421885e500862254403880b261220d499c84151a3e01d469a8d230cba035c146831b1a961bf4304415998aa358c2578dbb0efa368c4338d8d0a26) (q (ReplayFast.packedGroup 6 0x345c10755ab85fa07aaad4c30902ad53d608994f4ab4719b43aa95a2ab4f044c692540f8682503aad2c6932641568e2ad95a190a6214444688830d861c9c9d15411a8221572acfc4ad0a6156762268f32ab373674a2bd4571b45566636d81370e061e9c0af51f1881a47c2acbc47f1a69565670c82051d79564e68190e8ab2308140f78e2eab1b1adc94f502ba0565632ac7c203217d563685981ef21ed40ae10281f92055507610881f7040640c22a5c54b2839562e2448493164956263aa8562ab0f047416e558588723afaac0c2031f2d55fe1a394ecaafb124c6ba549d8dba1d3ca4e53a78eaa19b49d35579821613d29d3c54328c60d1c9d3468f86ca1a3a9ead3d50ac155de29c8d34aacb1d5456d521d8422080c90e54419a16487690e87c32199344668890b71f220a8c8284dc59b8a51023e1c2a3056e4162084c7c30211558670e82a11ca9557e2a183451a7d55569ac8162aaa342341018e8aa9af535c10882051c2d535e85982031d5d503e2a0940ea85b1d74a07d40f1b2548766858f969a1f343ca6b51c5a43a50b278fce17210a0fc48594f1781be068a789d1c51e3e3c4c2188f16aa973b2475284391bc155161a08d3eaa87032c25a42db823a0b6a678ccf10f613436398940490f334343da400790e621e498087bb000e4b629a7d34f0f61550628685630f231e4406041098b760422a96c83108c149761f1925caa43037ca0348a58faa2292a88c3451135543e701829f1cad3a76a878ebf1d3a0f54746550faa1e48841f19244aa1f0f641f792669b8b3714702829f1cb153e6a7c8e00a6674ccc20a5507908e3672a7ec03f25b153ee336946327961b02a7cc29f1ca93c3e1508f0ea9eb0eac28154ed8a86518c9ad81628f431d3c3d05367a7c64d9c12a5483879602ac12a4d23a8fa01843138d229597520c56554e180ba07a2a6dd0d71cce07e471250d7842207dc86b54d7a13a3e34151904ca96b4d4416e54a3a11e3bec21990a8a9170534198508ba11642a4847842f218d520e23f8ac4a8fb01840f3546d9c0e07e470e53b380ba4ecaa2dd0bf0c6643023dec2110b661b4c3de85d6a883371471041c78cda071c2b1542d9d7a4b7c743541b9d3e3b2c1eb8e8ea80f0c7414653ed8c6648e29f5c2711aa14f6e94f863325414ee6398873d0da140d63a5866d0d8540b685f81f92059408e77880b91c2d3e0685b829720a1223e81a8f810546408a40cc431111d1efe3df81ce8f871f0c40c8776a7670b440f45375a76618dc9ba53b3a19618ec85a53a9808a04929b9d373275238441ea8e12a7530f8c1f79080a7371f9ca7853758c6642ca9b9ce1921120f6484b481d903a158a9b7c807260e0efa9b6c0331c214d5e1a6828ca69f4c044434d3fa7b634fc6c953458eba51b46c9533b8c4e129a998c7310e7a1b2a990c50d095f12bc2b1531d83a60552362c6930d89422e98e908b086a420a98ec431088e4292982d3cb0ac54bbe3368c3e9ddf3bbc84184391dd53bbe22584311ddd493e927929508663dfa972c0db051547d62329324a3bf0a8c9f550ef81be0a2a051c0a30739104e028880710124bdc97d8412827b04f40724e0983664cc2643c5a3190d37be01d934e9af700ec6bd4b8587162e126f4d51f2915371e9ce9510875f167c1d74dc38b2e4c723e3c2b50f8d02362cb808c9b7f0814aa04dbd8a6e535a6ddc03f2a85215624488548f430cf43d04cb18a7232c262dc59d18b536be01d92d898bf00f462f484d85462132607c597181d36ae1b395549b470294a3e4d9f869e516a6cec13b288136262d48d889a331da41c1411982323462290c0350a41055608881548447186c11147d780861f5a6ccc33f29f921ae1a89482870f0e1c4354887835e221a6c9c75d06e936362a892ee9b13010c1ce4d85a25a091c87b4d818902027c44d8793018135e600d801d27a1083ea708201041e38726bac489157d01b60368d6d8bce089a6b1c5a52a8d358628e84229abb1aaca514d55834e53d2698c5491a61354634982c69a970d3c69dc22b076534de03d807704b134d62b0882f08c134c625c8d289a5b1d642ff93a7296934a60a1852c9a4b06949d94d238b7a0f2a68dc05b034534660ec82da9a2f0834a704d079a0e02fc05e8dde9a0f3aac05c8f5a9a0b34147dc82991f293416158829b20a90f4e68b83d31a0e0f9468243d39a2e0f4c74283dd1d15345e68c8d071a2e341268cc3d31d01345e68383f72435345685983df2131341668292369a0f0fac6834d138b66073a688cd11053e0adc8c54d11a0160a847da4d0f9a1e0a8414f8ffa9a1f3ec415b91729a17342c8d182b71f79342e150829f203d341e1f883d924b934161fb83df243d0f4e1e98eaf07ae3a4a1e9c3e907a63a6a681c3f107b243ba67dd479051933be29c855e991b14246464cdd99ba111c21891f499bb479421a91de99b309c415e4ccf8c3e164a660c09f0916183c2304cbf810a148c2114cbb8e621ce438b4cb38ebe1b2a13fc76704fd32c609b816099431224a7c4c8d8eaa5352645c2b70546333a619c5530aa2150429c8c32949f154c2a88a3f0a6a293a641c65b098d31e632e8da698bb19743444c35807e4c840df4c158eaa536a5dcd50f096921360648651260a320a405c1ab109a4dcc44347f9845653ea33ac67502ff154c2aa817e8ceb) (ReplayFast.packedGroup 6 0x19844ff95c72cde2cf2915d67d04d6598a618c5470e2d2fd6b2b82fd286209bca108312970b016405681552ba20a2a599c721114f0d441214893acce150c2b98319026a1fd442b87a528c602f40b047a99ee610e49454779a72a48ac453844d089248ba36cc33d17611b160488541281119be39082428cd7224c81a45e9966609845fa400d8712150c1a3946310a2220c9d186d90dae1c9c9d3866d10a622343a795c7191a53ec28685b10b2e31dc43493070f5e00341df43b18eaa574c427882b08c2214c44688550d261b1443086c30b6217a4335866f0f5e1ea44348c7707620f94aa0808f0122022c3bc946b02064c9a3e2c4930f5b122461841d18bca16c42cb87ad170a1f14126805503a12e5e297962508092bee5cb826115f55a2e1309681167a34c4a965677868659dab44c22104795a1e03d823cad0b0cec19e8a32ad071e7443847a7868e1e9a903d623240d0b4610f82d104315a06336874b05de54ac44994d4acff0ac4805567dacc609845a051cba3961ad48e6558da38e5634951567b96ca0b945cb4bb38db62ecab3cc49309122c941308be2aceb12ec5fe55ff84c24d14aff89f32abe2bca5c8cb8b15ea2e346d18b9097ff11f43204721acea069404b87450e8657ec10c8023021e01643908124966312ac94f4b11966212745884b3199fe183439e960316622ed4a5c868f17fd2cc61308b309623183439e826b04ca599c586809f1a6a52e45885677867a2ed2b2fc8830dfd595eb2f826b2cad56863aa96672b42598ab3ac8132bf530be2498489185d503e3ae940e965b2fac1308b2cace728c41308a008f231e442b056719686098460344af8eaa1a4428484aeacdf1424a23952cacdb0f046ae566b84c22b8617782e915c159a61308af985c22be2b2fd65f1725599e517966584ca27dab31cc0504ca2c5ab30c49d09262fa2b2fc26515e959763a78d34acb70d5c9bf53218eaa1264990565991fe09844b4565784c22bda67fccff04d659561328ae493631ce439889b0aca7124c24e9651965609845f4564d848e202ab04d64d2c1155de58585ff162d54b6b28826504c22fe2667c60d0e7a14243aa952d04ca098404e8a2f12f62fe4667939329022fcc25c83ab091255dc5ff552d8c1a1cf4b28939329020eac1e086290bde08f41998b3116262c344fb849d013e12e469a8b118a722c42598c26b1b262cc4400809f091254b2b28cb0f04d62cdab27d3b12c9e1434b04564f84d609942868b08a7634ec46018261167d4ec613593b0999f1cf46678622ac9b09ac1328b08804f036426e401b8036009c04c564b81723c727a0cf4107ca3dba409c01510255926670828cac132c7c1308bdcab831ce439895c0891b58244c6848d1341501e1eb8c769e2f1d143a1873d05ba068c78b9406ac8f0cec5d74f178e8a1d0c06d8f16ac8b405c862829f2335590e1a78240903b020cb1043fb903a0feab20c75706e958fe29c8be6ac7b462c14c90b6ac7741cc8ab82a1240558e679191f32c6f10cc8f156358b7a0f3ab19d2010c6647fab18c4331fd936f62ff8dbca75717fc9d5561b9f320a8c82d4b6396c6586cb104eb1ac6218ec3198eb0ac633abc31b8ec8ac5f19741455603ac062d845da833b145d58b61508fbeac5728a42ff8a32ac531ce411c832d2c4156de2d8808ca4b3580cadb4e97a4b258a41fb83dd1d2d58a675e83df24c94966755925907ca4a7a9edd3db0c7618dc95f5627a4823aec1ec9262ac4b153c2648530ac47588c1f683f91cd9588e8f383ef1cf5481e90391e307e239dab10c5ef046d587e755923307e24a7ab0ec0172845586e012828c878f16f41e3560b8af2582aadbcc05145e0cfc5da54ddab6e5372490c921130219b44c44a25866a0d041a18a24ac3306d411f499b9336585e2868509131d58561778b9aac271d5c3ad8c22a72f4e5c2de840494a3141c528499b9386141c4cd561184820cb411b560f8a1a14245ec560d8a0e2feab05c57b0c515826241847f1315581e1a08af12ba958164f9834515e5580eb008a0f066e2d42b00c341066a2882affc3410686280aafdc7450e721d0c39895faabdb1d1439c87430e6257b2afec5ed084157ee10f821905fa57b2afcc969117e0d0449155f780f201dc0d155f581be0c7414355f380b60f2aaf8c271292557be2838ad0abdb4ed40f555eb8c36128aaf4c5371621579e14682dcabcb1434ae355e38bda4c92af0c395071e1372aefc96d08fe25c2aeec3f11bbd576e1d58504a9df53bc18947a78db614f409b87a696df14fc29b8b6ea64f14e409b9326abb315040ae55d785be0852a5bc1b5036606dca5b5595838a53c21d6c483075a158c417943ca1fb43f41089594abab0d041ba55d38912158aaa2c2ef2a8957462c2858b0c51573e44193a28f4f057c3d393a2ab9b151c25f55cb8cda3232ae4c18d0701571e3a595a0ab8b13249c955c3832e4c42ae0c67f0e2d56fe0d981b705ad56861a395a0ab634d4499455a18a8619b4ad0855ea963366419f81352961333e1e095b08c47188c66755bd8cd2138aaddc1d500c556e628084fd02360f2aadbc395072213f2adac11d05ba4ca40db83950cca164a90ed21d1b8956ce15a90c2ab1f0a8c82a50fdab1e5652816d02d040a07bc87e44bb89764e4aad8c4bb09f956be1d58d34ab5b164c25d9328841f))))) (q (q (q (ReplayFast.packedGroup 6 0x4cfc1cc45178a2e30ea5fecbfd085a10fc9174bfd9e72109c7aa4bf79572124455a4b63810a149c0a74acb8b52010c6354abf9596124455f4a9d826e04d454e4b3596c62cd410581f322012fd62df81e497e3474c1088e6297df2a9455d82e9151524f649e8aae97af2b1c55382e915192afe2438abe972311142158f4e83fb07f488390cb03e63b220fec1fd1c3e07d471841fd841607f25c7d1c71cc60fdc8e94b8d87e20f649384b639c5a386c0fa8ec2966b43140ff902e96675074ac8946c945b42ac443904483731dcc0dc4a1190ce16a40218a1083fb40cc0ff90ca83f7032c9c041f183f607c470e8e0703fa38320f8ca2d041207c47174a2d945a399a0fdd0d7042607ec1039030964b16842cd90ca95f716742d185a924952bae2df81e6956f42d4218909e945b07d47124a2b8c9e194472746778ca219da50ac64f0ced261e4c38e7b1c1e07d47134987930e41ec0ff9024930f07cc10590de93071504a08493d953e0cdc4f649399576142455b48a78a1a57ba449cfeb07d638023fbc03f1be51f462d0812c8f8b20bca3d472198460ba45cc46bf8e7a16f4adc83c68cdf04dc29c815e8c5316a4a9145e98d260b120adc7a502b513ce34884f289eb0e441c78404865f08ac0a0834f065d1196115835104790ed6a31935306310ec6a5c854e83a32d5c1308ae683070cbc877832a801b003431487210c2e08fc11b801f2bf5003659987210e62501444987f70e421cf45fa85e9112618a430d8731280a1c840e89679076a1d5430d8731280a183439e83b109ea00341728af5171a02740c18c011429003639894050c3613d43aa862b03da183439e8465013e060c00694b90a0628b41d585372cb900363aa854300191196336861b2c321cc4a02873d12e22e3434981c70a1a12eca5c8bd727a22fc41d18641293e34942328a2889eb1d54306873d16b6027c0c18c01140d0ec61da84e90eaa186c31596190e6250140f6860d0e7a2becb3d8b651312260c4c38b1717ee0d9404e818314660ec4286967517c24f44a5c83a30c822fb4232c54f08ca1de21dac61b04c259acac587550c36183439e83b509ea54ac40088571062140c2b083ab0a7e2c9404f846089eb1d54306873d15d6027c0c189f30a06150cad743b58eaa186c5798b35013e060c501940f165d060e39c860d0e7a06941a7818302820cb429987872bb634d20e8c5e9112618a430d87210e62501433787c509ea59e43aa861b0c561cc4a0281ed0c1a07445c78b0f17de0b9404e8d2517ca28ac29f800c838f1d540e341d18cda1d54186861b0c2e1cc4a0281ed0e72183428486911622158c16f82e510a6213c4288af5171a24e449e888d0fa220ac4418367013a215435f846110c2102c36b821d17222e2c0e895ed029a14c429f83b5003e1e1c199961089eb1d5430d87390c1a2d745a28b5b114e1424348810b06ca027c20595d316b2214c427840d10821e045af84f5025e567a3e2c6290c361cc4a0296790bd259ac13087210c52224c33787550f8a19b4a958b111002215c593853f0ac11f16b35826115da1424aff834f048519be30d862b0e6250140f6860d15f61f141b2866f2cf62d945fe8983130e2c5c5fb8509013a0ec46928a328cdf186c3e282612cd62cec284824306664d122f4c6290c361cc4a02860d0e7a30bcb3885e929361d3c5b1866f069e59cc600c54329ea34d25b1cb830c52186c39894052ce230bc449930517f6514c39894050c52186c617949b162a0d9c5ca810b264e17a439c8c01065a0d3cb39946316c6214a993c12f02821e0cb39885b28c530065ca874f04de1e1ca4987e910ae32842b08c010a665402982d6690686364c400885728c63494b3947f784860d740d287f697eb0bf4a04400d801a34d25b1c7e7288a53c2588c7550a124c1464648a796b62d7428488549127043cafd44658bda119420e47f7903a08fa314c731280a4ec439087390eaa33fc31487f7112606941ad87190e3a0904b2986690a6620742b081130222214ca969657111a0b9464648938e421cc4a0293b10c521fdc67f8755121e1cf444996670ae604d419d88a705fa50c408c823f04de586411085ef062658743fa8b6310ae570429996530ac1229e3148731280a4ec467f87211126595c2b99667067604d411f8cff04e24ec417286930eaa1cf411083130fe61f9ca498d512a5a040428183ab16225224234964f1a0d224e398940519fe1cf4130826b05de580458189ff1b2604d43ff87fb0fce1fbc5fa827129263544a54952d020252e459e47f78e62501467f87550c1a1cf49158893114e15cc19e86dd0fee1fac9719656903b1d143a185ef046e207403f81a28fd70d8c34982e50fd51fde1b182df05fa595c34987eb84e221fc3f587f7199f35445c2c185062d229e33687390e7a098413582ef0cc22cf4b37968a912748ac67f835d264e09042b996850442224a314c731280a243c3909619170a229c3144b858e721d0c39e81a502820d3ca65817d065a08c407d80f728aa4bc45c294cc8c531c8439e8ccf0c525026a189395847e0c6c12146298e7a1cc4a0293b119fe48ac99387392cae0b94ad085092c9e54b49e0939329124e1c3c386290bde0cc2667c73d0e6250149d88cff24564c9c48782df2b421424b27952d27825224b058ccea64f19b4130826b05de) (ReplayFast.packedGroup 6 0x6ac15b956d1bde26643d844c1874616ac2ca8579007210e422684c11b6645e48bb904f22fa52368c0864f0d6a0adc9a94db38042030c0738423084214443168455022e0f343ee948d232646648d1917307c216c42758db28fbb416482a904d20a61f741f085b109d60ee61dc8836a91b0adcab687b10f6e1ecc41a887b25f612dc8c8918d22d61ad41f085b11e71130626484c1084645eaa3fc2b71af535868c08d61233d50a682b8d61209d4dfe22290511eee46228bac0391eee413482984eb2a7e032c40d915f8f3a0244076510787fa45ba81ad18722ea35848c14fad88aa553a7bbc0390a42082c3dc93830f120244034800b01d90ee640a83b89e7355bc33c4dbd85420acc15b8fac9b2f365c14f82b122bd365e7ee82991f8135960ce81911ab703fc0924d538d42441a6a0c3032a091c1e1a3866d0e0d349e09a833f02c134763b3953499eb588c8e24cd984d233561358ab294374ae431992ba940b281451296851435334612386d2992b0d5c1c043158aa651fa161c35728e906161388853109e1f9c3f78317062a061411082c30386095a5a9c40d0dbe04ec5a94c89826a0c4a643c1a72b2114ae0a384c10a55125e3ac84972b4931ce2488dbc96a715845a9851a98231c9c18b4b918de250dc0a6942892d71da41be46d18912518a362c6e726fd18d624986c48b730d5ca4645b5867a040a221c96d12d600b221fc44308823ce2216c59d03750d7e21e843e861f0c3c5c8927508723d6a187d2a11ee210b494442db8af20f3212ec1b504b90b066ae8bef05b5098e17783430cda0af2112c76505fe1b42039d3d10c7d01c60c98c7303ee01446088cd11a4e32546b282631a3a179c644836b06be0da466a952f047a168c003803502ea336496c813906ba01cc03887b10b7216d4379930125ee180c11281cb0c6a0c3c160938884c7098c64a8c11817231ca304c5a318fe30ea131cd6506de0dac6c78d530bca08e403d8d4119aa54bc0228cf51822064c0f78cd11a4e0a646b285a303761ed499c836b06d2321c30482630de61bf46ad81772c560cfc5d84cf5832633540f782391a82334469382991aca168c0dd87b526720dbc1b58d8f1aa617946cb8cf50c11365e6b2952f008a01ec1b7836b1b1e354c608c4351822356a678c5b30bad33ae231842099b334740c98c8903de159a644c193048e347221fc397115210fc21d8f76909733ac42585591b2d212e0018c890b3a212c1fb849d19b115663f9855899b302842eb88710f7614846444ccf89d654fa623c3f1000522262d38c4714291fce3a187330c7d1f767c2905d2646414a25bc64f096d1efe02380988f2f16a41f795228c5b051c07245678c5a159c2b287bf044d18b696c81390f6215ac9808226827333c496c410385ca09c434986dd0e9619b466787dd1112226466c82bb0d821c0c380803f0b2e040c3f98d99062e0c5409c85e70fd618b40768797267214fc30241038cda1b743a5827105ca333c44c87010e061a4c44486c10b2e1f7466c9035057600fc3f382c51aa207d42d981030fd618b42a1850d01da5a0c2eb55b18ed218fa667c7e30fde333aad7cbef015e5082ad0c5432941567e342867d0b2537966e88de50542373aa7dc14b29f5100623e8400ab230d54a3a558b81021082ab5c11327e1523ea478702a77f1c0c9df964088331bb42c984190a5d34aea8b803f1a554ef69de9378aa8f1b9438e5541829a1bc41965535860e0df2a7dc1470059533625d8592a9971b942985437829a50da376c6e90dda164a5d4cba9077553163b0864299f3011c67c54c3832e1402a5ac07700fa4c2aa4dc69f272533f60228cfca91b1d8c1be44158bca1052672c5a919c951f63dd8520a8db1be42cf8602a8d7124c2448c08a89f0db43508746a88b021cab5542180c2508288dd11b22420f9471b543d9dee0a8478554218b8a0f2aa0ec6a70a0550261ca84bd27c14e5ea3c8288a70304d418c948d2a294d4e2d395349fdb40647f6842f20054c76305931d084130d615b8c34a64f1da49fb531d814e0962452c8a504d9196632c86570e8d4c16a6283148d3b1a7434d8592a45f1874a8e51f584d22f12713c6ab1c4d441e18091cea1df1a8498e50df8d0632ca2b1c7590ac5435e3af87169dcf0f04a644563893a158a767cecf05463b9a855c67b1965409634f8502898b13142984a6da04a29b41308aaea08b17043a34793aa4e1e4a812c26b078f0994530413f84fa096c31383c681f703ec07b836f27c2068c09f94549eab2ac41358ada84bb06cc12e4c8389ce320c26f4bbf8dba513c691479397c20cd45df40c181821e4c1ba4f4b8b0a57ca5c2c7ff0ff61f9c3f78b85058d3cb62a6871e9c630d5ca2f4e2f8e721cb431f4e2dab62207a713c11d1aba4ca45f794b481eb1cb439b86ca81df044416e400581ea00140774e25a5820f949344e0793c62acc19f8a949ac700ccaa347c78b3e1f1a592c5a91649348e30a943c98d700dc6b14c5b806a316a61dc5a31b5d152e372854a89771a8c25d42db8d560b6a5f7c5c528f92f5e2f691f486a70d4ca614ba181961e6a5cdc4f5272d0b9e5eb82e717362faa173c2e705e62e825cdc2eb171524e65f78b9b05d60bcc5c445bf8b7e348a453c8a712712e6e5cd82e717bd30be7a58bfd97fa10f4222842b1e5930063aa855e8733)) (q (ReplayFast.packedGroup 6 0x25d2a9fc6272a7d555e4a886db286e25e2a9fc391072602bc23d553587220e4c30d847aaa470e441ca8d70a9ff186c23954cd8286525a969c0af25a5528e2bc858500e533be09a87550a1233bc429884f10a222343f7935910ee057c14a82a329a95236180940c9ddf3bbca515429ab5e09625aac345140928965028a2516a94fbe2498bd4a7db06a43b493a185f20e0a9bfca2717c20ed45d753058dba4c12883d10715892fde24c8bf6a42f3f6c83e82b7242d3e167c282b31b2d3e169bf8f9b053a3e129bfc29b056a41729a9c43323ed4d061159350a61f099c12f8b0aa5af2a941308a62a31f0d3c9f7518d93ce557c564518385f24f3a8bdc9e50f422a5a4efc9e113e216d44ef5179952e16d455e51778a724f521fdc50d0ba20fea191c5f3064608da691ca611a462aa28bac0a50c2a565a8b7caa704c229928b5c8db04c223328afc5a91f65441e315826b17710f0e1e190f38d5656d2729d0f31ca62d827dcd0151f2a0a847dc50f384d609a453b508384ce301282bc72f0705413e35094fe884f413c84784272151413e21e842b21052c96a4a95fd16492ee65dc8aa684f315ec13c50359056348a814c26113fd409e0719328964b182c12b45f585de2a0a08bc1170be9106e054841a95f72bec592908f0b2e42327ddc35527413ece02193408c6f18dc31d93ec8c6f48dc31b924a8d6f42fc35b90c29eef12743d04f39817a523a729c267150538d671a8f549c97069407d81269c6b09a41338c02976f0d1c5db4defa5ae58ca689c26514dd002612385e71a2600241134dc9887a10ac9164db98a9e14742714db39f2e0a6c82c4d7b9af6409c0fc908c9af708140f790e89ad335a410281ef21e535a685381f920510e9e2c583a69ac30e441e195ac933309a412f899899d70e441e194cc977309a45f44ba98a122f924ccc2671625217627484b490b3419c35a906a903718740064153ad0e090a079c153018e03ca40bc0c518a9106e20d930a8fbb186cb1a45f58d3e14022e9c5390ac115d61758b4489831aacac3449783525032210c5cb092d0ee611986ef06610e9e117909087130bf4aa64275880a118c2534039889600e405c8e46835f118ca10408ba88a4de420f4039889a09d41c4844d007209d41d3808b1f0a3ee41f18203035d0e9e6f6838989ae466a13ac08b007211341c4827509ae0f848ca43898b2e3eec26a84c91f823ee47db83e1002109d62cb84db09ae13448cf91950022463a0d7c03b1b9230ea008c4eb0b620e2435a864f035e004400583bf102e4c1c40a887b10d221742e98670811700e42228439089a022c1d383fd04e90e9e222844d00720e9a045c08b04ea015c1d3d18709ae3ed213acfb109ae45ba045d17b09ae3eca02bcd6908c60ea400a80172aae0f2a01cc4450872015c00b808b007209d41d49171231235a48be4275a3120ff48b84039889a10e42228057002e022c1d384ad00720f4413a83fd1c9245d48b6427580720f44222937f1c9900e62268439088a015c00b808b074e00e407383a90b56108413a8d69231646148288d11077109d613a916d209a343c1dc4421807245e4a46904e87731ad43279352874f0e9c1d483b9099245ac8c18d6922ed0ee66f79186874f0e9c2649107230d0e9e8b583fd2305022e0458420835f193c2d8859f09d61ad425a8837106a4bec4409570811706bc04584c903560adcab683a70f621edc43d83b9112e46421dcc3890b620f841dc918c8843022c264905320aa004c70543a7835e022c264838903560adcab687b10f6e1ecc41a887b25f60e9c8c880cb0c9e26641dc83b709690e9e2cf83890b620ee41d3918c8773167c3278ca7142906be04584c909aa46648c980131cb1022e02b8017088a11348c381af233e16ac26783a91ca64654045918e874f1ad479c41af889a0e9a02bc0b900ad004e065838d0072014c1f180128117032c1c6803907a20ff413a8053002713ac0d785750ada0efc40d879d0026022c0764275a2de13548b941af819600e427584b522be20fa02bc4451c9a113413a8e53099213542ef84391c9e392c72c8e51071a032c02b85f50b3e193c9878e351c9206bc72a84eb0b622ee213ac44d04ea02e472984c91c9d0e9e82b82b72ada1ee40489383000909d62228439089a032c13a917b230e108c210851108aa118c729916f232a014c1f184eb074d09d606584450872135413a83d1098239341fe8e591ca2392c72a8e490c9e10842d884eb08aa0ee425a44c189aa2164222843909821f74828485984ea0f4426a8f77112e468a13ac4d50196039c222827520a234446bd427589aa09d41d48057098210e43ee8897230233ac8b947dda09e33ac82644c1819610e402987dd1332413c26090548fbb014c8c091990983108c21084eb07c6144422a83a7975212ca13ac38f088a10e422685810b560e9c1d184c1005a013413a91812316468c6b08423084235a48c9851108aa45cc8cc80cb07c213ac6dc4275871e0e9c2c084c1005a01341d18445087211343ee90351b6655b43d8930710b213248bd919b232a37bc21083e104e921661d19177232210846b4845522d646341f088589bdf45ec6b4916e9b6750a482947dd871e0e9c2c084c1005a01341d185ab01ce111421c84ad1332413c8288423084235a428884550fb92666065838d0072) (ReplayFast.packedGroup 6 0x99c12f810311fd228e75184331bbd206627a858d13151ea62258f4e86fb1d9c1be47838bca10c430244f189e24b622c6c391071e47122aec4e30e2a137a112c6a10449110e2d0881887073a1c75184311d7d0dee181944c863358dc79142778e6e1c6209dc103121e00ac0118029003a110c13b8989063204ec299837b070625c4a9a86d1093e06644b489750aba21449ac858d12f2153445e8091026e0584361c333048516361c9839529950e0e1bd813b0a660c6413b89890ec2040c47e838312f2368cacd882b12a2213c37383510ac21c643aa868313010e0e08180290b1a0e4c1ca9437284504ee09d831984ee26243b08029003a02641ad854d0e3a1b9c4a8837b04ee26242a683930a9625e408188fd0a6a566c3c1897084ef0c6445e83830a9225e41bd86c30e9e040c47e802b004600a400e8561109e20ac13b89711b46110a37fc17909c509de1bd86c3020623f413b86f304ca25f430d951d12410e0e1bd83830d870c6445e85330a6e2d4a1bdc47d093a12244be86d112e109de13b8319117a0e0c4b685ff12fa15244bc874f06f6040c47e83910726158442788511056220c6d1870312e20ccca9a861b08e606640c8849f12d225d4361817d09b21ea2361c319117a0e0c2a4897912da040c47e874f0ac2213c4158da312e209dc2ff897d0c360e4c1c88473093e25a44ba9535033a214c44681772a3a4d1c4c082df185e1b0a1c1c74f063222f408188fd071e0e44a66897904ca15844be884f105625b437f8da312e2127c4b489752c4d09de13b897d070611f436895de8f0754d40cc819103011bfe1c986d129ee25c2368c391072653fa1c1c96d063222f420180fd0705100e29f9460870714fc3a7837b071e0e5442888832b7a1bfa1bdc393072a1b74aab43198e9e25b42a281510de600a41c7801d07260e5404c84930ef215842a78851286e4d646c6895084ef040c96e418585f20c6418d837a82770e3c1c9877912d9040e201813b020609dc9938383030a24bc368826911a11b460c2892f034e14cc1ac94e5126a2e0c349874d2a7e249c3079413123254a4427937a830b14cc1c983950da2504c1aa8fbb06b2355416f872d0e621d9cab181851a8223ca0c2c1850b6a350446b418593a625845e7937b067a0612368c023057e161c0f681e916650e166de8d9687070afc0118587070607a459988b487070c0c99388c72a7e230c24588b90a660e0c2dc88ca87070e540d4838329ca0dec39788c906660b94ad185092726231213bc103080604ec2998277070a3eec1aa86d08f030b4c0f446d1834e163c015941307020a343688767190e1e0417c89488f034dec428888305f2253449b894b0dba0cf49d146d18632245a1c2c58f005622eca09828d063109de3b18359117606a49d04103880604ec46094132a7e040c04f89bd12ae09fc13b89270b6a26ea081d4130a66040c13bc5330b1e00ac13f828d04ee0c644a5894d122e24dc3a5866d0dba0cfca47809112810c660d482f90222415c16c427780560e4c1ca812f026e04d44ad89370a620be408894ac820754fca098393072a0d94081812f026e04d44ad896312ae14c413f86d50e5a24644b083470e961a4c9d1889910c2183c9fb895e8207504ca9f878310b609fc13b810102160c64475827f067e0e1408186d1124d0e1636889ba86330e441ca84ff12b109de2c7857f0d120d943c0818b0f3e1fa43fa827712c624641a3815f01ce4f1a13bc277126a276417293ea84ef228c1b2953f048a0e1436e833f1a4e0c646cc827104ee249c5c1874b0d2654649a1887f0c224bf23c1c36528261e0c080810b11d609fc473892912b216d44e148ebaa462712473c391072a13fa471c1510a9d2306718840290cb1d9c6aa413b880623041ac813b034e539493b413b990e5334a9f8391072a3554a0987490e5e1d9c4d688e311d623cc47388d711de027c3078ca10db60d8c09d884f10ae21943c086910202141447249ada99a0e4c2538269139226e4a7b89aca4ef163c2bf838f072a1a2426e4f65886249da460c4030052007404c88c09e8750f47bc49a187260e54aba495581220e441c983950a8218d47a88f651e8650443aa874f081a13ac4ec89cd138a1a7ca6748c1aa7e0e3c1c987791342230499389ad0916504caaf8955267a26ca34bd4630f421a5aaafc3570485541e3b1834d2b924eba99ec7a1124936360488d26985f0e44aaf4403880625e46178d8d0e9e541a6c6d53f12e225b42408c2f0a664cf420189790ac221449ac8d8d2a0f151c4c44d8d872a0e4ca1b89510a66349c6c6533d92da30bc2018979012236362a488bc880754fc4b8896d185e14cc2408403013e3634a838561267a213aa83c74927ed4cf6a9f8971081a20ac423845f1b3a1ca44a8933d0456590c45e4d8daa7e25c44b68481080600a400e8d8d013130bea9f897112da12042018029003a30bc04c94cd12f236369fb85352a7e25c43a4872d0ac20cbc427950712a130be1c783930ef12d4ea66897892eb0e5428685071302526c4ba440392fa54fc4b8860f0916027c1c78391072625b425387592ae22d4c4c485ff0a7e5974617923901121e441ec840312d12d4ea9f8971072a3634435897912a214d45a9557192da00a41c7801d072602646175519867e5462ab7c6832bc1557e34586912902))) (q (q (ReplayFast.packedGroup 6 0xe4c1ca87150a9a151c27188c5137e269c073813717fa4f543ae83570275029605289c308fe27143aa815c88ff029423f88c5004609bc4d386f31386163c2bf838f072624a434483470cda3ba48f582b9886647ea0aec47f118a05744d340a588fe231401185330d5e347409d851b138a151c4df80a50571146e13789290a364f744a1451b8ea20d141c9839504e20b844ac9511286e20043fe89bf0f4a220c36d881905461c0a28cd4370a9d11fe01185330a9a15244e289a7137e1464494851b07260d0c13989b508fe1034a16829320e114662c7857f0a31146e09d876727d1146607e845c89db0e441c98395250213ac92a445d8d124f1a0aec547137e04dc299838f072618d4048849302ba24a41588eee8047008c121445ba44e13ac90c42b9936a09cea9f8261120907161a2875d026e4f542b080e710a24f1c44186690b19029609b838f07220e5405289a7135e141c3418d1d1316138c09d80e70eba24941a0840127a9029609b847f038a04ec1398d1d014a270a0e2c47f081a04dc3ae8561109e211c15c882b03890ae63ae838f072a270c34184e301ce4f541a088c284e7040c09d8d1d1225071628d85190e5213ac22e40a5881a0d9c6d18615014a20b422d884909da146202ac40d26f9008ea91858f0afe07143578023278e1c543444023838a05e401185091189008e350802b09b207142c780230b0e09cc1b88103135607ac145805506060ae4473905d21a607bc47242b98d420714336850905710e6e1018dc085730d5c4e240558b1e00ac145838f07220e4c1ca82b90d7243448a28f012292451c8a6904700aa16ec1ea85eb09d64dba15cc58f00560a2c8a988e705ca250a139c0e7066614cc09d82ef0eae0dd440087a50a12232a0e2c6a1066614cc1c9839504e60b7c1cd80e702f2071409d82b9060223246c988010f4a4f6440c8961286e272a15cc179038a04ec07382df066614cc2c780230b0e4bac402830903d21dec47288c511961e8c3f088c70571232e1c9839527b220644ac9437137d1dee011858703d2232c3bd9493118e234a3bdc13b06661dea463c20303de388a40cc13702bd20164e188c91296524c3f487e30f4a1fec9ec952b12c20d444ec41c58b1e008c2c3837106060be4183810311de07a4975894b1386244c46581c50406388a1cdc27305be163c2bf93c70e2a1a241cd93dd100a0c1c199813b074226fc40c8944900b1a8413993c70cd21c542c7857f0d120e6c9ee82df06660c1c09d88050cc2271440cc77b29252016330894c8ef71f8c3fd8d928b1b1b6c3a8870287430e4c1ca94370a920d721cdd3c70b1e15fc38a868900561632139c6a10b1e00ac1c9839511ae2064145828d286e09cc4e1904f0a9d09ce2c7802b051a0c6c1868391074213643bd839b100a231c46882731e2a0aac76b48d187220e4c7f882ab2375231e88a82ab1f4120161c7839123560aac7ef45eb8b52317a1cdc38f07220e4c7c69081212640dc776804100de10cc2f582290f9a203c9b9839a8ef70e3c1c9839509d61dec46890871f264284779903d07aa10cc463880491a30e3c1c9839505563b747f28ffd04e63e9a1d0c58f00560a3418d830d071e0e4c1ca88d1074213ac9418f6b217644cc139923e87430e3c1c8839324ae3d24911909d224a09ce0378433007616a42f58273074123461c78391072623cc47585a7055a46ec78a911511a246aa139c273100d23ae1c7839107264204849903711d63bb2479c38f07260e54275877b055a421c8508ef3207a23ae2d288d198be231e403930127151dee1c78393072a46fc8318f1b222e46c403784330bd608a41ea877b1b1120663508391072a206446388cb09b2239c15688d091cf0e441ca919309d645ca40cc8d70d420e3c1c989c3103213644d38f131dde0ab48c08f11086645a240cd3c70e2a206246bc6a1066614cc2c7857f02f205cc2a4854d278e1a2433488d7118e27144df874f291a1b6c4a1870311321fbca548959069604ec170866091af163c015948d0515231e1c88395118e232c15588d1a28e13ac8a648cb87220e5482984eb2099231e1c883951f6e13ac7d846a18d42230ea9189288d43141c27a892285af1a8416b414182820ca2460c1ab0b461794a7581c0907b16a441e48bd81fa137a45dc2b30562405245ccd1d027522d65aa8a248abf53442af922908723cca451c27f027520661c983950a9e50dc13f835c8f534cbc294458d86020a2a2afc4310f51152e01a85a318fe4b6218cc029003a026211dc38f072247141c7823b1d0e13d4014801d017e02e49198f330132128ca9f88ff2cb209946438996847713d42c6823b020604ec47f88b504ca237ca1c89968477163427a898b0b1a13d42a588bf06320cdc11d895286332064014838f003a0e4c18c423b8b1a13d42a5881906e200a400e8099047659622a5c8a306e2163427a83930a9626443ae85350abe213c42388b912a621acb2c48b99b3a2634a9f96589147163427a899d103222e40f688a30686248a451d15f20ed0c668f98099063120662c684f51316163427a8819117e0e4c45188bb214610cc77a48bb8b52163445c81ed1f65228e1c7839502ea05ec26f4819805200741c981511176206404c88a29177054445c81ed0b1a00a400e80990172457c77a48b98b1a13d413388de916b) (ReplayFast.packedGroup 6 0x6dc0d982d785fe0b5a1bec1430a92505a1b0c143034a0602182c30506f90c460db81b323050a560899024842f06cc59941419f320a5482d4103842e040c0a0857f094d085e0818217093a12242c04217836a115c1b0851b020606dc0d981b52a3e0954398873903320644198821711aa236c1c088cf1aaa0d5c45987a111e1085e08183612a3e1cf4a5b8731042e501449d42178206547c0d981b526d20d842c7897b036e1ce412a81990662253c3ac8217123a09c488782df06ca067404d860d0e7a0c244bf86930fd61a3c1888977298252e44b9458f9a1a547a1b0c51b020609ac0da85810afe23a41b08457866608f21b0c09f036606d4a8f82550e7a183439c8199033a52dc4a395d70eba0d846c9942d100214cc418846108be0eac20585030a5e27044e386990216115a2c0c141036606d49b489b68aff06cc0da93688a37040c0d981b526d2040c0a0851b093a12244db451b836640aa12ec6dd0a761034a124141815e189c12e41038206006e00d96188207040c299851b0282240429f8535122a241c3b095468283040c1ad85811229040e0a088f90a360d64199835b122a23d42c786dd020623ec2bf87fd11064e8c4888765285a11f424493171205163e08188fb03660bbc17089111aa623da2c6c53d0b19160629f89008aff040c47d8343036e06cc44d82df05c24f3c47b4141836e06d41a781408a37242c081826b11f50dfe1ab8359836a08f2081c1b70366040c8c188f6820709fc1ac810311f206dc488837f11ea09c42da82e522860d5c48a437f922206a408188f9060623d42da891506fe0b0c485437f820623e448885b5122a09c44668359036e17341ab915a86b3040c47c88f506760cf448a8359116d0cae60882c6820706dc0da810306924f4c194832b031a1cb41bf89150a3622dc47a83470b2216040d98d1d06061a2446690e120fe07cc73f451b91ea19b4183891089eb189cafe40e981d203aca5d44df80fa06f2246c5b30b3a07d42ec448389322f5223fc1bd27f511761a18a4688b74ea404c4401945639643298eb887b70f6c1f183f524b50f6e75683db1d310eb619f8b648743150424980910f210e564cc8a6c87272ee413391068723007433e86851b8d0e3eac98d0307ca438a1a9c7650d950d2e1f8912286331b9c1a893c285c7493c7ab923108723cea16accdd23f247a4217920e852f17441759320847706a416142258c3618fa10dc81b0c7d057e19d853919dd04ee1778b1082070d2c0a040a586860bbc6c9402b8c2a0eb2014c33f27ad007600e823a8047597c428401daa460a5c10d80230b1e15fc1c783950a1200744cd88c909ba137c0738b830d1226844e5845b026e0e3c1c8866f00521d74200917680531e8c3f3813b0ec6501409d81a90206244c2c7802b11de4f7c014894b02220be416a9357275900a61719594803b0a5c283821b003a13d445f401d803a0ccc1d08d1d02760d041128934803b0a5c2838023071e0e54052822509ba137c33480e7063226740528023072a0e3c26e866909be039c18c8539026e057c9ac8851044a086c014801d07224dec4eb83ff08fa127c04c89b312aa26f218cc5390e9e5662112c0232add029611280a50eba228a112c0232bc1029634182970a0e008c1c7839509be039c05283190a8613d44ce40a5852e141c4c889cd044a53b404480a513510c66073866907260e54a1b94970a52225409786d527ba057c3cf87a50fde2284381893512c6529c4a642978436008c1c78393072a231426e84df0cd2039c49482970d0627142a1874f068e56644df943712b22254a5893dd04e2250a14bc21b118a0e54011838f09be24a407384dd0b1e15fc4e1868913361d544d089bf026e14e4112845b27a909ce3b18c94844b0e3c1c884008437008c1c7839511790716184821a80470714a9184f51336008c283827f02760894139847d0da21232112c9230a360bb411288de84e714cc09d875d0ac2216c4018923285a54acafc854d13390716a9184f52c2e008c2838297132d008e0e2831900450716011817b038a04ec68e8272838b008c044853312521d740e289c305de09cc46285bb2c0e11fc4e242738b1e15fc0bb854d08b9071649480230a66163c01581c504e60a2c4a185eb066a0d044ac8353118909ce180904e838b24a4299858f00560e4c1ca89c5068609cc4da85eb12864f741469437137e1a8446284f5038a120c4c746a182ee05c4a4645eb84e626d427a82e1131e120ca1645bb868619b4177875707260e54b0393bf025e04dc36a8531137d161e0d293bb02f9146e49182e1127d13b626c812888ff04dc2a389be88b70d04718813a82bb0c240944023804602940ae43a186660d1445c429784d60994081813b04fe244a0aec0230a0e13d44c540a5871e0e441ca815d014a0a5c21c83a11e6105761c8839502ba13b42198f6909d63d1a1d0c4eb1e550a5e1c7839107260e5422d40a5889610c4052415d871e0e441ca923d09d64882052c39107260e5479e84eb1e99008ea91858f0afe0294199815d0046270c14b88c502f2117214bc9c50e960e4c1ca88e3286e25644d381350c69008e01180a502ba09fc09d89c5066609bc1c7839512520e844df847f0cd20a5c15184e32a5605e440088c50f4a19ba23fc9bf138a19849ee82e1128505761998533071e)) (q (ReplayFast.packedGroup 6 0x3704105800291c31f2c6da82b719cd1a661f6869891bb4dac31e47f3889618a239dd47d10e1033e0d08195024a1fcc049884b019e33dc6a682b1198636d4649873b0fb6135c6b547db87de457a39dc0cf040633da067c0cf1a92033c66982b7195e024c425873b09ae350a39dc0cf18e20fbc63588110f16334c01a85530aaa18f468093e30736351231ec03500a207cc03440cf8566237439d8cd7094224046328c6b101a210c408878b100e20d498383ef006e18f4066cc590c9e024c0bf87db00a6143c25a83bb0d660334067809f09124e3c2b0473b85660ad439d8ca891bb12846718da90566351a250c093109612b426584cd0941104e1f88413070d1f2e049884b09b21f2a2b7c56f0f951cee04984d7109518f60e1805103ef07dc034456f8126212c26c826f0c7a0a846da80931096136400180a11b961cec1fc856e90ef51bc046463d8126212c26681b119c6194c67380931096136467b800311c23194108809310961334671838d01421ad41fc85d910d21ebc31e8cf28fe7024c26c884a8fb7338c275817e8f9f0b7c3e747ad806a081c4444777848608fc119835c8e87080c2a546df8dbe32141ec8d588e77324c1508c6e8dbf0f8c1ea8c748d3335641fc8c748ab314dc4f544b789d61dda0fbc1f718ca07bc63441f783ee080c66344a18aa2154c25084790ab232d220ac415001e12da33bc5a7054219da335c50d0a12307231ec5e50bce337c6148cca890f172c2e789ee885308140ff8c6483371424b4040938a661cec39984290e3a10a40498533032a066c2a8818111ed10a604985510852121c1a7835506b623f43ed88f30c7a30f45e19525173a06840ca80fd0602049a31ec4870342065431e82df269118f629b848706b6024c199855106aa23f43ed88f30eba0d3c5e486df0c7a2e8c21483750ff61fbc43b826f27b918f634c82e104e22e141ba4487885214cc39d8733120a23e2214c3330126154433588f906ae240c28b87f311ba10a404987430e66154428482ef268a11f431e84868cd70ccc04985510aaa0d541ad88fd0fb623cc47f85090d220bbc33587ad268924163418716920758fc51449019a92339c1598db491ff538c62148fd97ce14dc5f648fb959214dc56148f98126154447bc8f7148e14dc52048f78a72150c61e48f381261544475cb6f16e91fce049855118c515666d482b719c512862508cc319520a8465644a1991634f414f8cf6890f121c5218539187110a604985510aaa30ac29c8a3c8127024c2ac842f086a1fcc299873b0e6615542148d6709420ff46d88d7d191e1c5c4758cab1b49024e2a88555012610722acc7f30aaa156425084288ab315643f98c7d1b06000c2a98555080e0eac9f1867503fe086455f48f19ae60ff46ac48eb8aa6154428984eb0a7e313a470c5990b3a33da214c429088210d46c144299b2210a46cd40938af6160c2a88555188a4d8420f88e1002e007c1d4937107a223ac049844d1932329464d859f0006004464e40938a66328c04980e709c123ae64788e191c2359c2268c9691c3111c2248ca291bb30cc52748d58e7a5472467c6992af122ce19c8d3e8c8b586c15b962c8c8714fca16437f97de3572188c0a9015a22da10bc787286d006e10b88f3119e006c1ac81b30622186c47988f911d6190c3228b3308fa237447688e111ee1434ac4885106fe0d541a4935911e222cc1c088d48c870c4400d849f0c36190c475c8f306221da447548f991e609fc47548f791e623aa47ac61b093e191222bc69f0d990c4647a810308ae0994188894691eb23d41ac810308ae09944e88357069227542da895c91eb09fc22b48f383660862210c2e5084123be0d2941701fa4eea00dc01b092612244cf43818a8a36320e2c4b909fd006e00d8359020606cc477826111d625bc30a834f06b6253c4c2891d0dba1d3c1c0893b0b6a07144bf438182060d9c0db81b309820e044b9897f0a121a449c8958891df0d541ac48eb8206091412f916a91d30f547a248e7a8ae0152472c2ad1705238e3d2812491bf017c68d48db84c229a246bc2d30d590a8e83f82a32091234e056802c86c315241b045dd897252e42a395c28003000400580f08bb74c94a1b45658bba15942ed48d1806601a22dec5bd208919ae177866b2a55007600e8e4a919b0074a5148cb803a52621d3c01d074d232600e959e8833007420c46ed803a1bb2039c01d00e5231e00e94fa8d3b007434e40fb803a03ea462c01d287d230e00e8b728c47007431148bf803a37a245ec01d1b8d22e600e9454916f0074a5e48b5803a4e72451c01d2921212600e93d0905b00748484819803a3822402c01d26bd1b8600e86e0822b007408a47a5803a4bc23d1c01d25e500b600e802c8b2700742c9432b8ffe1fec3f387ef06551dee7678efc8ecf1bdc30346d184a208fa2c6cd151c3914ee1a2858c80ab14ec02a42978d260a5a350c37111691a3e1a893f88d0b0ccc7c24185835206121afc47d06bd19f63728c308cdf010c672461f893251aa2f5c0ab2b75149603d9628898b1da4292449785f2125a0a3c147098916ee34d90aa8837187c20d405787fa015a2c8c01d048a040c9f0402b8a0e00aa003c5a3000d163e29f8d2c86cb0d94a604581866a5a122bfd37926cd115e081826108ad146e8b380391e09115e132897a8703) (q (ReplayFast.packedGroup 6 0x25b655e854313c925a683c8e79041648324b1c5350a8227aa4b0c01f079d1bfe37f854e92bf4634553495d86d605622aad2e70aa9256e02f8113079d037606980dd09c5256604192fe87bf0fdc70943dd87ba0f7c70e45a98b52230a2bac3c50059084e85f82131c3115562aa8b8305e615d24abc309043d25560d48d1892a7248c98a4921814e228a3e8c755279a53ca2d4c045025116962d285a90fa2433a375c3310dd624824a8c42f25111b3639e87310d99207e813881e929f1bac198494d87de0fd48d7469d8d3a1b2a4a5c6f12915252600183ce928f2f844a2cb570cda2f7a4a1c66d14f5250671693e28c8f191c0f1493f9afe0a2a48cc70d123124d61b7825704b2016449a48e9a92a129a353c6a711d2471249dd3451549244e83489131f9110a63af8428926f279c1da8a98926b0e6c0f446a79e563cdc1f28dd6862b0c5435385929263150c505492f830e0e820e3c69305ca071a399cfb90e66563c86148e987da23a2494c48917c5249e7a08dde924b1014204849f27c5248e0ce8191025524863778592923b0f0420240fb81f6049248cc7130329245eb1890028d533b5477184311db10f663548feb1c020f647fb46a98d520fc41eb8df48d5337cc1f28fde8d4b1aa43528592922b091408186250c42232499845f18be20652489c29f22a1244636386c90329243e3c38d709217386485f83f12111241e1fc83e11bb1028e10880a2920b2e241728bde8e6b1cd43a2863e920738fc89b83f122390d2e88d8903069638e2481c3d707b23902480cf6f2bba3cca3c0c5c30f0123fe9f1840491fb1d7c38c48f99e3e23e470883f7211923e61f483eb1c3923de5588509155505c60b8816902b123c69bc84a68907124c24148e1855654da46fc0cb186923760d292fe918f46a415b8fc290131024a1046e398d61ad437188088e8f1d1c901488b840a080c73d485f88f6129a051c59b01452156165954c90970abc83f4845873607aa421c0d7005920ee09b86db291d20e63d2934690470ba45c1445988b2545a410c61510a92066463852c901b043407248078bca31b237ec14f02b11bee37e86fb255d1d9e12f826715c90c8611f8321048511be2d3803f08dd041608287668fe7168c2d390208fbf54046c747cf84c22f62049c09317051f2e2f293328f8b42bc95182a123091e2e13f83948e8f0adc7e9473f856e482a209c413051515de376852e8a27097c1338b0e882b167c2f2838b0a26193c42f8577104220ec20a40938a1a024a399cfb9056e0a7c8cc41458292051401646e3a5f6159236fc7c528c51a661b6811102b1052e012814b265e14c234ac2ff28ed0fee3aa806707f50a8e1c282a31f1108d611a814928b119d610182051d95199618d93508cb3118c9f1464780ba01640ac40e381c619946d3461f8b324bd2309c5bf28522fba2dec2e11b25088e05782228b6f020c0ac456f8dba0cfcad04555a5ce29cc5c182e914ed000e00188de8aa7000c2de455180064e5a00ec0030039143e0018cfa81f7000c07d44a1800657da23cc0030cb110a6001944e8827000ca3c40dd80060372208c0030dc50e6e00193b48347000c40c41a18006191a069c00301a50656001874682b3000c0d140cf94aa23da05dc34528590286082934c812714245b340038126000c64280bf1b29000e0508613190a339c00180bb1b62080c3f98acb193a10c441c8d86800702ec2aa88f10006129c1058c5b0b3a18ac066c7b325f631da050c8230aaa187c6ca40938822319405d80931096104c2d38195014231d402194e7101a21ec06784cd190228540d08d250199033e3348195014231d463084e3095a0e6c06740a198ca169c05d80931096135c2648c61190200fc32780cb02b212d42758bbd0006028435a84291261056605d80931096154441f88350f3a2204996815914290656049884b0342065423c869518e911e61cb86748827024c4258c9309b213546308c750cea31942d480931096324c2658c81017607ea208c413082202ec049884b0342065409284d909ae33dc5088d6a882302ec23c8411170511e6399873f0f961b2a209c3f900050e6e2d291de82ff07e420940cf8aa615446378479190103360498a49109502ee47084a10f96024c42581a1032a049426b80bb0dbe033c67b8ce319ae31942d28037073e201c4069307106a210c25b80cc819f06840ca81250126212c26b86df019e31d46ab80350736143c0bf884487371f2c2088d6a819f06840ca81250126212c26b86df01ce1f2c06783330ade1f3c02185a9073e201c406930710860e6c6d482bd192613ac667850f0fbe014c3aa888b077e16dc360439b8b52010c0d08195024a024c42584d70dbe0e7c40688430736320428784118d6a000a1cdc5a900860e7c408817f8f160e6a05dc1a1032a0494049884b09ae23843e5817f0cea02ec6b58c9311ba104233ac699000502ee2d381a1032a0494049884b09ae19d463a80bb11e700d40f989ce8ceb169c021839f10124bec47988dd0cea000a479cbbd00061ad424641f7840601a20bfc1a1032a0494049884b09ae23843e585530aaa33dc66b8cdb18ca05fc01b93e318d60fbc02888110f1607da470cce711c232dc64280931096135c6ac88f3134a311c46ec03511ba539a479c0931096135c6ac8c85006a1b7ca7388110f16) (ReplayFast.packedGroup 6 0x6ca408061116d250663889cc91bb1e4c4ba486f87721024202849f17de4bb430e8923285625021dcd50902ae25548e785550772248c98a8955139a31c488c46ff90de175a1dcd509239e25540ab855529b61904491931512aa04a49c395090e6a38bc1dc80fd13ae10141e88c7d09be06f44098c6f02a62e6c26684d9123214c437f43b9880a248ca8491cf02524e1c39a939311ba1e1ca849393078a2554717801b116e1334269876f02a616b41ae83b919d531f67899549047d31d633f86870b2531c663891b707f23972638c3ed07de399a637d08b22be46e48da8435235902c625080988103020405849cd939a4b5a46dc8db155531b630e8a5498d32a1c4ee83b514e9279e53d8a9913ce1e845644c67956209845374929892624a2100c201041a385a632c94b0a9d2aee30e88ca85e70bcc5528a7905de2aea049c5550582024c45382f105da583417941058b46041496c4c61a5423d6c226929c90f321e496c4629a36618a48324c5f8d9e316e26d8128883b12e427c841c98b32a941358ab8987b30f48a54c4f87f23a02461c1a91185312e92d84eb253129b62498a6c988b0f140314a7f94fe14245c142f385e62f7c1788b568427587c1098ebd07d23a1a109c3f707d6490a104cbf1042608246224c47a57e4e7c75f46799c320f9484b4673832a154c3564325864a053a2b4c6790ad219ca622c2071d7930f68e682a120c1170e13e84fda6524bb427e84ff0b8653820f2c2c103c62fbc0f2811b2839231e463905e9873188c23946d98db22fb261ac33506862f2251dca3b17c20d1c5134c3198623f9a619c29f22a930c6844829f22c530be8ca900f053e42f25dfd501177d17365ef85cd17b92dae55e8aa506722a5a51dc343068228ea3c9d5270f262daa615cee1053e3c32505d157053e3f4a454c2b32cfd1d1e3a39072887f4d44151435f91520d7c21f9249088a3cd2342cf7f1e1e3bea22ec45d16b2282c1a28b7485471a14151445d88ba2fb41a38a2888bb0d0422e4c29949a41ea60ed0592a7642e2608c6272c6905f60cb817c90cf0ac44334bfd8af24ff24d4c0db13512fd639b8d3096cf476c150914e95172a2c8bc8aba911f510410281f9111d17be2f788c88b9f173c5b349179f8e419c14f914e8d531aa448b843908963f825ecc59d28e24b625cec23f173a090a5e7c20522bd10762f6841c978f50549a8495dac5e197406f80db12ba0a225e1c54f19051bf61b4837706921bf25dfcd2906b92ef615091888be30d246c745ed8bda17c25dcc49d15052ede24e848918592ea614e82b320a11236246859d2ad12e76115835c95df2bbc541826514b92bbe12f826915dd17ce9ca828c8bdf17cc2f78910970b12745b84b73888a10ac7a845cf8ba2173c6014b678b9e2aba592cb2515952d561928c67051d293e1178a4e95975114aa08d8e890f121c52b85d113d92a265658a8896a709a412f8b40967727bc56f83b515412b2e134825f167d2a266898ada94e722d412d4a6d893a2b12534c25f04d22caa52ad4bf117d173e2e785cb1561293e0ef8592944b2fbc2e2857e873314243368b3a831f063c5128a4f0bca0e62527d2bf03f243fa526ca4d05620a647de4a4da2b60a7c7ec4a49a0963e2c14d906c94831df43ca4a3da45a429c50890a722fa0a7c8004a33910e4be4a9c4a2b8b3a08144524a25a1ca07e4921418fa1e207e4943417d831e05f2371c3ed0dc51eb615687ac93b30444af3439180360e42008c3e100210fee24c83fa9197547c46543a78af60e9a45ec54513b120b600d88bc8cc7006c416431f8cc60c7a11ac0a70469288e02194e68dd3122ca0545eb821e17aa0a3c6e9028d27ae00d85928737070c1cd40118b3200421e1c3c31ab91c1e3a5870693b30cfc9c049d7a61e45ba4eac2b105663f2a4e9ca7b03362b024e8cba917d5273e922923308824902263c4e309ce152426349cd84be099c58449cb84ce2f524a1cac712862b22445c88b1c1e084483d49c38d42270a4e4cb0f095e2c524e3cbed0a8628a24e2c7550e9e301a08ac2d92b7e04524e1d52717c114be29884c90a5d270611f9395046d26fe4a38bdb144e527c5f049bd9cc2080c83049bba0c2457c8d749b98e964efa462d5bf118915de29884c90aed26de1a893510ab9241648282e12c2926d65ad947b15c926ce17782e5171526be1188330935b4d1455349a981be05624b6c96d285a2a924d3cbeb0cda2fb24d2c937159126864f28abd068a2a924cfcab115122a5455985b514ed26760899348933739742258e68871f091c1c78e28933334147ea9077053e45624cbcef50872428a4c8c74b0cda1b024c7d621003e57b21d6c3ad169516062c08bb680ab2d645b2805516bd263651a85091471262eaa682188f3f1e8c280416182c2280452d8a4d14460d9c30a874f177d05860b094ed0f3e312c81a8b429313291462187a1178d10ce2198ddb0862378a219c44b08663a9a4c2ca0916ae0d145b549818d42381a4bfc203218925f629f85411465008e3a780230ac10c5618a8194919b1d94466497b8226071238ec7610e39028621880a092f318745fa431f863e0a22179c2ed05e62e0a4bbc7390e3925d68d3905f0416396a4b9ce7b07c239ba1ccc5a1073218124b8c1c303ca0e6e0c9839a91830e2c460437f86fe13024b7c3e51c2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c47ff479f9d1a3a0c21c8dd6897b009425e879e921f35744874d1983a6525265bcef11ec60adc76d4413996e104a3a2c95b1a4a0ec2238c745059a548478b800308e258d2234c405024a154c234895a98cb31941ae4ceb880a33ac59449bd9d8239441508e18840308044de4c378e7a0962497c92f0c692a8e31a8091026a53b45514bc184be2c52414d4af1052310a576ca7f04be2e0c2848aec947f507ca01497f92fe3b0a4c4c9890a122f0451f87a1186d301e75980b91ec52df61cd81ea96df17142024b29924a08620bfc59b02fd23ae4758b6f0a6a2df252dc261165128c629f854113e1061e1d081872bb1227ea1688f6905352bc2a08a5a8e0b3aec05c8f6c88a7114c3828829113d171e0ca85c70dd90ae668a82b9285a274215cc3ad057250b45188c07012253b268ace7723c6436cb1c95029a2750b45ac47678ece54c2574cb5904c22ba2686c0f70345341610282111bcd340e6f88fd904163e2266fc789001601a220ac28319bd07e621a8414801307e40044b73a98e0a925aac08316a929ce2208b72919b006c53945898b1223321d3c01b074d34062998778908706dc42140e9871a03a22bbc6ed0aed20ee29e883a82ff16cc0bf47d18a1a1f42051c03701452d3ea098a8893ab54bc4a4d38d080a4fec4a440df85160a2406f93a4918f0bf4a06417d82fa4fc2425c8b504b10aa6a5f81dd0e7a23120d1c1c30326068a153cb7516b20ce45a742a5918e0a94153884b1f110a9e15482a71f35231e46389d520d60ad47c3499b8e5e266a502ca0515460cec4f84cfbab1a472c35c86bd2559294e2a0853514a50a9615582a5055a3f7267bc09113ed33ce26b8128917726a4143473f8e7e22ecad98f9498c7026403c8077034128365068c628e7f3f5439f907696db14245b64a0d8a6a15045064cef97da09ac62045198a320d720ebc1d70431339e135966490bf217c2554ce5a5521ad4952447593de14244f4447385fa11dc1c48472815b11dc5f780ac88e711cc23a80592bd9338ea208d1107ee371266fd2db0059336666c908315b93376a0f825899b709ac51448d380360ff446984a699af38947604c9b83aa326a669c1d5117d217e1fe885e999f22fc0f54ccb863a0d72663cda70b0a4e62573cb6904ca2b9a661cfcd056e47aa65bc36b050d32d61168c9c995f0de43b54b6b86822daa656cbb72a990f5e1eb83f907de48b21ebce911d4a0f5c7414b5396a629c41328adc99574ec467f866d24552ede9bc8bb6827f04fc05580af079132a61d69206994b3f8c80483f11bf12ede5db94210af2520a651c01b11c5085e10b8288804f009c273406380c600b2505ca0b05620a647da49df93be27ba650d17b157932762c882549937094445f4c9784d2325a64cc211040a386a4c5cb7104ca2ba217bc2f71315325e4ff825f13d9325604b88e2857358e415c86b51e4a4d4c8f34c93a83e095262cc211040a384215cc2b923d52fc65f88c58991f4de4a2292d2991700dc0208de6990b2dc41358b589903025404b802c98e3025404b8c7098ff2da41358b5698fb0b2c6d64b4d8b8a01845a64c71834a22e44714b4d944a15fcad54a09969a2d5c19b8a0895d723c41ca49c784fa4ca4aa64389871208624bec97d138d278619a89e0937f26fc5ab40ad88ea11cc0568aea98df02e477e4bf184d2099c5ee4981a4b209a44c04bb7a6f250843318f4b04a92ea62498bb6971b074c10c4b858386064a3a0c6751c42084486646a1922a0f9e2c88258862b4e4c3a083148427084c1f386a107da0fe474246a187ce48dc1f78eae8b0316043504a05868e2e12350c2b31d9607cc88445818566082c0fa8e3285370a6c7c843ad875a28143508580875b1a841d68a04970b0cf44f04b6b868e2aca50ed2ed1ac24f8a469c47b015302a446949a1866a2872233cbd504d63032077c0ef06150fd665f8466828f051c14342b985723ca21f9c9a12c750f9e1fa83e707e63a2a5b1c2b105663fba09cc5b302712d1e0109398964b25a483c915f23c928eea4d932906150c5608985010e5e1cdc39e831481c303845b149cf9f2e0ad486649b389c61e1c15149a1975258f24cdc7370e7a1d0418a48a989262e123a3c747115242dc15a8f90930b044400e439d873a18124baca7513ba0cdc53b4225844a19024b6d41b171a488c1f2924c844b089425146ff80a216cc37f49618122278a4a0c9a112d916a65b28a0716b61b7c572407f8006056403f802c842b02542d440638f4a018a049c21501251a9635291ce85d32414174493b97d626cc5ac45b780fe16da174cb83168e0ba45ab46018c021ed2480c901127637841f68dd692770fbc1fc8f368837106c4b048dd97aa098458c40a387e2028a233c46702b121be4c082d4810f021c59247bd848e1ef2410ca3b13091f764cd8dd28877273c21d843d25750e7699f839c8ab3000c3ee43b994ee2a5419e8ab285e72e0c53e8a5d0eaa20820abc5430ab1024e4aa89230252024ca8481570c8211f443783b912764fdca018761045a23744ba827d238a0bca49dcbef238a273246ecbf123a6398c8d983f112760ccca2e8b6a81272554491812911ba54240ab886f0772024ca01822d12ea083c45348dd92aa248c0948c712a12055c43783b912824fdc30e940328561d841168975114e03f41ae88dc92eb) (ReplayFast.packedGroup 6 0x1e6459448798b4621e242ccfed1a363fa421a8fe08f1b00ec3c68dae8d7b216435e86b921992d265c28218968f15f42bc8b471b4d270e4e1942d26fd2ca698c944896375424a5c4aed8eb2559255ec5e704512aee11f815304620d72224c44925992ade91c9225086a48d24bbc4471ec91d96398897688931124ace92448d974d8c95045898eca18fc30b85892a12006c46486ca95470eac5cb44498892111c7b84a53a652140461b954c94a306541678550949b30342458c08946b27ec1308a2887ab4b7c1f783d48f9f1f3c58d4a13956a2a5c4f288bd15790f561ea8e9a9417363c23d4a0994120f841fc8e9e93130ae44c48e1c941349c41f18eca908b0d5412142d3832a0b4c42243eb87d639348c483f122c127569d795410a9d270621a922885b70b6c1d449b1998641b249fc5790afa24fa4d4cce525391ce639c852e9343160c64f4013a56a004c80e498987c642624bfd4410c6616924b9c69f196525663198ec28d5b483490283f91cf1197e6e880391cad13e627c85c10cbe1ab24a8c8b9283d24c639887390e3123fe18d88ba8d831c9c360469d8b5a1a7247ec5a3283230ea44fc553079920f61f783ed1c391b6650486d9068226823cfcab7210910ce219879e90471c4c6574745a48e18cc92446fd8dce23f2322c0e10c6659122d2c645234a433c14f9020825b169409646e38366018401645c789de3f12298c5310e72171a282c99b0a09037e32e80de8db3591c5134699856254da33ccc3320d911c633c853f08e119e64988b748ce3111c41e45cd85c20bbc5d543eb87d639541f48e4687d70fdc1f591648ab7208c5a445599d66385c1508e4c8a47111c4a84519949a36cc614418f956a063c8e244699c220fe4846436d8df23a72093c8b7024d020e1b686991352020a1e2c46907890a6e2cc829a8a2f32644bf44ef8b3a16642cb90ce88e31504509441f883e384a234c469098e0f8c23843c599ae13bc1e290be89df0ae41508e5107ca45b2192d2cb05424682041c083064913762be83a8898f55847654471a13249c4150917088d30f841fc82b9083f39241508e9e883b4b041e2c2a1232d0e6686292c70542466a1b5d39519222702171c5cf0b990ae633c83f907c2384a14dc6b50ce108ee0ac89a916a9063e563850b158105e65059051053641ca0b0c97307f20f8c8f6414f82c21434284814e82c30584277853914a1058661085071899053e51a8539182d03868639019053e467206eca530a2d020654f826514bd009e04080270ec219f406e83531c5e1c6438b84cd024203e40708cc9029e0bf4a84863f080a57d49c98558829f3324090817914760c2c1678919059610145cd8471003e000c142814e81c3009c3b083530436037401387610102047c1a984c70615020611d802781ba03fc01380fd19920384040835d0242047c0589394804f1904040835301c2037400d849f02c2137401380fd023e048407f835d06d602c40c785ad080a0e2411f822f19d5063e07f8121023e11a41854161899a05e4632860b0a310206320830301ba047c070837706d203fc07e80b105f203e424f847d0ed20d4c31584051c5e56c49768553010213740b084b9083a033c3bc8349166a279a0b0c40506ee0da41e7801f0006016cafe87790dfa05340c7408186d2037420287691c5e154c1d593f72a12047c070837701fe03f405882f9093e11f41a9833301ce18ac29984cd0a9e1d1404094370a6204bc0b0818f93ce1b6420292ed07a2063a0b0c55f05c62bb415c825f08ea2a8c04887250d66058215cc39916862c143d08a0081c3038420440818036148c0d0800306220202070c0dd01fa047c09080ff01c233242ad40e181ba227c202830903da519415c84dd01f203fc090811f01fa127c23e862b00361cd471780b101c212e41e280cf005a107c22e83ad1ade1de220fd20523ca484473c86e3241903867178735080a07b41e888ff15760384aa0832d019e052420f877908ba43748f28e7902fe4832070c0e1075a1de468a86d993121b62070c0e113a9227ea3280dd01fe048408f80fd113d11a61b6840508d2131c1bf83c50e6250241f3895900590ae606e80f901fe048408f80fd093e11f42a7954128ca26c4184840503da153c29980e705be0f4439a950901620ec447f8abb0572148c4eac1a10006020215cc3ad057126c608f812128ca227e1a9830b06da156e0588242898f11a49fb837e81bb03743204469aa12249416e40dd81ba11a41a984e306324d443b0950927ee18fc40d830b01de389c49240dd893e1cd406e84c706a611a427184e70a66153c25c89b10ab62ca423e82df124a2ccc23a8a7f16d6227a4d8d5090c3a249410c80ef2682095a2adc5331652204c24f847d05be10144928b9b075618fc3a4902d2a62156c39f884f066620ac69f8d22898f1cd424f89b101bb0694ab5941f13aa03742c284c693630d4c23484e309ce14cc23e82df0a9e36e4a6984b913622ca41858b6d18da3594492931496db275c35482e316da0ad444f8d2d04ce097c35a8b1496db2e0c53f86b51a5926c623e862b05be0f442af845d165226b4492818e88d311a428fc9b12b6111a627384e3190e153c28f876906d206a423495b08db32db45c14527986a1b621a9d50906a5107e293841e9a5b097c13389c898b33164aa84d1b888e)) (q (ReplayFast.packedGroup 6 0x43407b434d869a1b1217bc251131d05260a489ae83c707a42c281b30af2212c0f142c985ee087a153c1b3143901fe0da807e850b07b464b4283836a293a125c527054d074624a84811825055634190d682030a1414184832c12273440d81d111ba2dec5f0810102aa289c048957f01ce4b42080c28527de0a141418b890496042c3e781010de6582458d8d25137d092e1428283164207445c489050d261bcc4a396090e9e2c241b3848316221f3c08988dd0a7e1584429884f0fce0b2412588610db62c6c5ed428583a22734b04828310362c84177960904c20a1459194c5027a11f44fc940f16310a1613082ef0cda066c33087cf163a12e4a85960885072734b04821b91aa56a20aac6f3128a0a0c199821b02aa1e4a141c2830dba2ebc1a7815504350a0e4e68b21071e528429f8bd482ab4b841418285003605541b484148437582410d89cc871f583c0d282fd133905564e681d90e5e05521b4c0970be508963b08224869703f441c42f386121b3a039c67f00e5063e4b793ed287256c44bc861b1c5e1da49fb827f103a4e340c78b33069629fc1b4840b05e50d2e40e938d0352049408695b1031e4fb4a1c897916660d2c1c7864112de11f4717876927ee5194199827f1c620d24643823f13be279c11085f108262cec29783d7153a260a1c7c641287225bcad8861b1c5e1da49fb895505be09fca3293ed17ae0da471883492b6218341c78a9315be2b44a4e8aa0871f19041a495b117ae186400d83d7074615dc1c743d78a122a3c56985b515350e3e1d1838f18ba13546178c87019d0e3e3998349050d0da653f852f0ae90d2ead8861b0587128c320418fab62186430d81a9103a04944ad896f27da50e44bc827f28ca0da44a48b332b62321c1a482c312f219043b493f706e218ac2c691c51d3a0f640c788770696104c3538bd713122bec1eb803f114a10c41c744138122277c2094877847217c448080b908651636161858c903b51944aa81a9023e56c43b493f706d20d2440e8877047d25bead8861b0c8254244aa81a927264fec26884d3004e128a23fc113094211fa47ec60b047d21de0228175016116361a483df951629e21eec58d10ee0f741ef487792de42523e5ca8115662a1c1a089f08b83248c23d45018a0213fc2e083ca87d338041f48df28f1b12745ee475b8f1a1d6c3a88c408f1b2fa43a68bec8a7b2c7c12f8ab8897f38147cd84bf032631c47f744bfa02a064c7f783ef1c09106625f84188327064c702406f887201bc61d87cb0bca10e43c6853d11f918261fb86088327407c8108633017e402c0c983fd1ff603347cd4193817e402c2558e05032602e4772419383263e6a3f9c4310145064e0c98c952009064e6488fef008e381410187f3006a4b643da9339204218ac9a6842b086a402c80d901f2a12033443b8ffb03260ff4ae282da992b32447f78e050c56407c32080cd00ae3fea648ce0519220fbc80a4c919c0a31c6101915e98c7016c0b88812989b09144e34c3784165562304c59d0c62111406a860890ef3e7c810887707f2405243bc1ff0b6600d443b8514842f0a4c04341478f0e085ca1b8146986b497c75a83e52561064e0e181931026016402e817098672cbc1308bec98530dbc0228c62984304840584b49aab6594239ad52d0a124ec21b7c36916920dbc39a83948d4b557411b41db83b61a92606c01b18e12f3e0d2948d02ba268c5e7941f181a305e48a825a981b05740948c09860e0e525e7d2ed2892135420249a3834a226600d80951929218e0d2801b278a32540be48078a6a23ea3d5c0fd0f074fc408781a5003631c48c746d3827e5322346c1452749104e0488c8713b90b3e39782cf082519bea43889c8cab1eaca8a43bd8f1e1ad46df41ef8b4e00d41568207037d021e72c8087017e462a050c3e118ed021e043878321a6468c05087b125ee1b4c72c40a18cde468a043d05d234a168c3c190d303de021c788803918761ed499c80a1100e4602050d05d234a1e0c86981ef010e3c4461d87b1260e091c88995490c1645cc22a83bd18123962043c78321a6091c88980a1230208e404340a1a34a468c319878321a616cc125905d0b4607bc0d58d390716179405091690cde1ec43da87b30f5e4ce497d89a30c06175421a86d70e961a348cf886310c2135c32a88991f82032c34c87028cdf41742908e588143168c050866e8f07468c3c1863323491e0e8d2905d23461e0c8b980cd1cb11e0e3c1905d234608142ce85c500c230348c085e5179e462c1fe83cd09d23964290854b0f621ecc8cc8435106a4bec1fc919f0bae135c264856d1f82550c8c94c0d80ae462c5e7c0bf1cb11e0e82e91a3040a16748b48d4f0f6a1ecc99c92fb0f06501c8c09173179e468c1e883e9035e462a604c3e323312e5e10185a319710dce11c8cac85eb0dcc17a40cd8b3a082c29083e501992e162ce80cd29f91dc62ce839d84161dc2051c03707e218cc2cb80a30ad60e72433c86716eb4c7c002427b987618243d9856b04f52db699a954e96d70e2410f4a8195020d1c1a28a76950327741a189e294fb10142318408926324c45bd457585e62a0453d840d14f904f609e9566897b537425e8574827b0d6c1ac8095012e1e9469240f781ee04f213bc72f04ed2d8e1ad854d1e5a136c5aad3b71a492ca65b189b08f33) (ReplayFast.packedGroup 6 0x640228feb00e207043db87ed0f624c04745865d181658bc18682bf2716448418d91e7018646dc10382f481870004114843100be00bc15785a3001e00640228feb00e207043d89301061a4e2c89082bf25ee3a2c6d390e903e601440e58245043206143b340718b460adc158829f055649348f39165236e302c18d80c280bf08a42188001001e0abc2d1805f249a01c426c8feb007e0ac414f82ab23ce45948db82390187448432e817b19c2302c6d3830d1af613c2038c2290862000402f924d001e01c426c8fea80e30abc11484310002017c926800f0b463a2c01a81c10f724e0c62a80cb099648ea02fc2290862000400782af00be3fac15b8e8b00e205440bd91e716ea4d2a038c2290862000402f82af001e10ac91b8feb1d1655b43d89301013201ac03d9121157a202c3da93390f724e0c98482b70b46179440b88b1000a031c064916500e2105c288854f136e08f2038c4551b56129c3fa862b1b32180a02fc2290862000400782af0bca168c0388177099a48ec32781ab07163a2c01a8c5925b21ec43db93010f5e21ec2d788ad23ce08e48908075044e091412390e9102607ac0f382d11842087a000c2290856003c26a8001255a0abc26b84c92012225c94d404d807e11bca9b8cdf0f71000600782af0b4608a4026800109aa135c0c984c9256e135476580cb00be4c641e883fd24e213ac029877d0f0a19d4468405f8afa032c25680e709aa011c02f95370d32342c90a817b19c20264146814b06a2153a02fc4d50ce9000602680f1055e003c02f80c30b4607dc00083e3051f13249304001856e55b43dc93830002149a0fbc4c91d6d06fe0a980988187225c157405f81e20abc023800f07fa4c642bc84c901860f3400f805b00be225c6d081be8187003c1fe84c9263215f40788047055e08a499488971d6e0adcab687b10f724c049c188b1000a030c064815123220264147807b061a4e2c89840f1855e168c00784d701e20ff498c857d0992403470081f709d24ca4076864f0f6220d4a9d84b51f7a030c14541f787fa4c642bc8cbd008e0f3400f805b00be06fe0b8809881e3003c26b8e01055e168c007804d09ae3fdc114805307c61324806864f09d60eec3d880ed806a080c96c404d801e013426b9010809b003c26a92c1009a1324958404d855e08a4240840f0c9e032c15b803f03560e2cab688c10f6216bc41a876d096a013427483b724ca0ff41e6400f845210d495c8229086a3b0c11484350862491c00782af08564a9421c8f750b4607dc078926b09a203b495940f191e6440426d92c707fa171426892b301e2193c0df41f7806a136c96380470b460f441f1931924d615e42be84d101e24acc96c864f0f621edc980883510f622b490681750472338404c8813227601ac1e68abd09d24ca4186953b051e466a0dfc03525b232e43d8800b009a20d442e83cc81e307b42e18b3481db08a421a8431248e003c26d92c70c9e0abc01a805307c613ac1dd878503ed003e1578229086a405c01f84391eea10c4923842b254a003c9639513099e0f441fe92b31d8649ac06584eb0826014c3be964505561e143ca865d23b223440768b3502a233846d3400f845210d480b8229086a0abc21c8f751d86003c2189247008e080c2d182b7007e17940df87b9270600140a8809900f644ec43c82651015003e15782b7007e08a421c84351eea1be437a956d0f724e0c40b80f1001e031c064956d0f624c049068db7047244ec4058abd04920c5c0c587f4855f08a421a82af21890eee98388350776103425842af845210c48468229085642cc70e84d704523e5c21c8ef909aa0efc2be90cd19da0abc84c84c92172032c25b87c311621e5420a883509d2307225bc4d5219a132485c864f019633b4019841509d24ca425a883f0f3a03b40a884b399c20a2a20ac3fd008e0b6c02f8c62822f045caa942af89aa0efc15784c921710abe85f83e3219a00cc065864f082651041579067075642fc4c484eb0efa12d43c288371b8220540f684b7168e40c21dfc03308723be426a931909920f441fe90bf2172433484c84eb0826032c32780530efa12d4a2082b5055e1e1441b907b20ce370440a817b03da12dc1df8813206216bc9cc4413819600cc2758a4101e108a61148f5301723a92114c229245a111c946922d0826400494390a7082a338440984b307de3a92259d0a7200248b4508915f147a0aac0f691c3198e35a220ac15102f647dc158886688274d747529287214e01e403b8d8b0fb6068410391c28453362c114900109b6135c2689293251a49fc37b90a701fa06f4752807900ee1eb40d091c28453429c2099279045210549468151007e14d49499513099e4a1c1fe927f0966494a29ac2b716ea55b220ac4d5099205ec949927f082a47da114c229214d12ce06584eb01da14d4ac184b284533a9420992790aea544c94982b7008e0264035807b2ada225c89487b10f7249fc2f39301270608a4458830d01924d448be45758b460f441fe925300a6149e1018cb888273724220928d09ae104c80044819aee4c8a209c42b0826429a20ac0cb056a1f1c442938311623a92209c03f08563724220928d09aa4a4c15b859f03820f64264927e87b31ee401f82b717410d661ac868c80df168c037438f887a25da1b4c37102010b3e39e82ce81ef))) (q (q (ReplayFast.packedGroup 6 0x1ba404f8be908be187423e94c4858f35441638beb0e4a5752326c2e7061203ea318c5f101f618c4621830905cd18c65f6833b026a1d5c17783750ffe1fec3f387ef0c622e8c325c0fb05fa0b9a318c4fd04e2546c18981c304424da46774609942e291450f85b5148d17c607d830305cd17665c5826b173d16363748be28aeb074ca3b822d118914d60e28c8e895b336c52143c3976228a41da8bec874f009465a4393a5de2dc2173c21f01f50a5e1a08335148621ac5e2422399a6232a08ec01b116d03ee27e80fb023a0e4c7dd94130b72088c53689e68447083c08ec0fb0726047407d853509fa0be4a098e3104460a5c17385b523e90b9e1348c40852f09a45b8422384d22e7a08ec0fb0a6a13f41c98e3105f2504c5648a8d153216d453d40fb831e152c27e85350d5e1cbc07d811d05ce088c2848ac129024bb41858952823b13f407d876115922a9c29a811d0aea0e9a08ec76115922a9c35782df044629ec4a185090cc22b04a398ac281f7099c29a86af052e0c2c397876117da14d435780fb0a1a27444e59473023a52245f38b59125234944d3949f145103ee3b08bed078614d407d8a292b8e2d6207dc4fd0c3a52fc00d8111034a03ea1e1c2df052d088e3b08ac9154e1cb44af832f15320ce445989ad2c8214cc47d84991aea1ffc6948d31156a088c42084ad15820eac27943a789fa14d4636881f13a50a5e29a82670b1a2e2c14b89cb0a961cbc29a86af09fa0e9c4e8948112464bb498a43a78a6a1abc17380b71cc60e9c05f83c28b1b099c10485350d5e13f44e8881f0aef31b42bac0ff025102ee2a180ba8787070c2a587610e5e14d497683c30d5e099c5c5948117ca2744a7894df2b110f0e56494811582142458889ad0df247521d3c54b0ec213f430e801b262a095ca4a819d0156088411583a716662b246ba801d126d0e9e16f84fd0c3a095c11583a7292a152c3b085350d5e0c2c1e18b33154e2b0454c8ac91aea142419c89ac8a974fdc27e453589fa14d4563826904ce30fc9938bea8a6b14d429ed22f09f914d613f839289fb13f40c784fd0a6a29a4562853d1882262c2a5837b1485152e2a5827f187d152e2a1874f068e19b46a08349178a1b7409a8f390f4114f671884fc8a6b13f413285351c622cba29ac26504d2299427e898b0a6a0dec4fd45359eee2c04293c3491a8113f65a489d709fa00345bd8c3315d2149c29e82ef0cda066c3308a5b2a12511c29a453d95d22ffc2a58761186614f451a80fd034a149c27e89d72ad6231c4e881c71715152e4eb84fd001a18fa29ec52713ae13f40068b7b186614f40808b5928a6579229ec151161602744eb84fd001a2ba4717864116f6269c23e849f186625f45f1949f0f42185436f8be717625974205814d154514d61308b268a4f2cb427ecb490436275a278d5811c0113aeb028ae489d30ca41d644b78456348225ac641175112c63b3818f15dd11160f682690a7910be2da8a56882b063c185440faa9a4ca49f1438f871e49ec21792a6881b3f647c4840f1f9a3f6c6f88d03082a3f5c2588fd3096a3b4c61d806f0f6211147e8930700ae10345b68fce896b12c47e984151fae3e246f880351a063f6c2d1840f1f9a14543d887b5088a4c1c99c93192a2615ec25f86f726263f4402b93251f5a3f3a258cf891be214846818fdb1be23e2420a8fd7088218c43d992fb1b8615ac2a544818c1251bc61d44159fb618cc20a44458f721e247c48df1006a340c2078fcd07fa31ec7e744159a0637c47c4840f1f9a13547ea84bf07f21ad439d8564881b37c47c4840f1f9a015c206440f881e37c2209d30125ee0022207cf8904061f6c7ea440d819a3f3a194c22b0652066433743f78d7a1adc83243e98002432a1dfc36f008e02c21ddc61d26750edeaf584aa85eb005400f88e285a300d40f983f90919013615b804c851f193c06584eb051d0abe0498394851f2f34a9e42498e121c3c1cd4229903656c2103c3f911a107de27e8a248397118c99241c18a1230020c9c439269906162518027094d05ee06789c282972c5c12f8ab281e332944498ca507ee0fa2063c7230d81030e2d883e10bb101c602f844d00e2030c26a926a8187003c02f844500e2113402b84d5254901c602f8445089a003c06380c300e203c402b80f389ae4a92078c00f089a111406380c300e2135c93540c38186113400780f100ae0a3c93540f1888a113495284c92535031e956805724e1030e065947f088a003c06180572131030e065947f216501c680480571fed017e77c80711ebe11047ba805f00e23d7c2208f750186031c44b8ee0818f01c47af844109ae3dd2038cf6f001e015c7a28de107c6014c5cb400f845210c421c80011e6e003c157807109ae3b82038c071018713547be4071aada0f6402fc4c91ecd000602f802f055e08a4218800f000200640228feb00e2030c92680c723ce490c2d181c10f6a4ce42f2946d0df21edc43d87b92706205c07988ad0ad2193432586b31d16357c31780b52711031e02f802f055e168c1148431001e000400c80451fd601c40e087b92706030c9268e8b1abe10d419982392242202c12488b1000a205c0638654818708a421882af001e000402f8019005e01147f580710b4607043dc9383018645940648c548187017c01782af0b4608a4218800f0002) (ReplayFast.packedGroup 6 0x8f4aa4816b04322dbc9f18389045624cc99383ad12b6193416a80fa82d701ec9c6809507fa059411e95491c5e204c24f816b16662dbc9f1939917de4ecc99389330c9a50bc06784e912d105ae04a83fd02ca08f4aa482211c5e204c24f858908fa05ac2c283cf03464c9c499822b285e153c43789a4834715f42c5858517de43cc20a416b831e0ff40b2809502a60264013823d2a9238bc409849f0b12006c0b58579079e15ec2bc83d118ea1f2ca1780cf0a9e2c920b5cd7916f61a220b2c12900f7127c1fe816501264f8c03d81a32a1501ee9f1807700f6500c10f81e482cb30a40b5816500061b1408f84108f2b1e541f783ed1d911e5692583f91d1911a641e84688f0b241c7a283e31bc118062d1846f0dee18023bec4d709b61c5a1d4c1010a0e14341d4826116711de607e8c288eb71bdc43c4757806a1fda3a6c09700950e3e1c78ab683b301640ec473b98ce099c5e0472d86661c9c31182692c051c9e18983948e2308ac67f462392ea188c4f1833b1529188e1a089e0851b0a341a88895136d0a3638883510e160a342a582c68753583c5fd428d8b5619741a8828d003206dc31183a905124d4499480212c6a101c2d5865d0e4e06dc31184a68e4f19741a888950b561c4438581b71092152c094472586a2197409e964887370e6c0f34103848a040c45a47238e221c2c0ca44b588fa12d237ac1791ca51b7e845885905620b52362c01b1171045642181148d8317bc20281008d7b509c40c46b78a7e03ea359cf5f0c663d821e4c50107911a9e0de941e8d330b2c4b8468d87e2457a33ac1a927f5068e06c81a3037907ce01a81f325b119ce22680fa8b370fb42cd839e8cdf111c07d4655886203ea291c52313824912326c9332a120ec211dc6dd1765076602e81d90475192e00792aa8c8f0c2c0888d248c630d542f6462d9d8e43243b8926c8c23069400d93c511c5182607e88628be333a411f4095834a006c6068095012e000c0b288e28bdf47141eac3d50bde0f8c1f08e8a8bdf313c90f45eda7ea4fc22ecc9591d8917563bc80fa8b9f112c07d45b78e9a4fca2c6c29f1a55154e809901c88ff0a7c043431f85960c7a1b7c36f08fd15461b785b68a970dbc528453d86de227a169c36f05a514c61b785308a1f0dbc47f44fd86de17ba27ac36f117508ee1b7823a81630dbc05843f586de0fd20b8c36f02e101fe1b7807e89870dbc33944ad86de17b2250c36f123111e61b7891088cf0dbc323400386de000a22ec36f0aa5116e1b7855088430dbc287441186de12821e1c36f08f10e9e1b7880483430dbc0d040d386de034a0cac36f032905661b7815887270fe492e437586de006c3b7841118e90db62a1946326b6349a173c29305563ef2171c36f0b6e08da163c89502510b164b6836d19e9098eab485d4839f0b8c2e78aa481f719342f880fb0c962e2c0e7813d17da2fac27e832b176216d45ac424b802e009411140fb839e04f417384fd039e098c07d801b052e4c54055895081f713f413193f709fa006c0e780fb03aa092c97488b904c60b7c60694490a66190423e942c849713f413181cf0be2092c717832e852f005c1d3426389fa03ec2f8864d05ce0b7c0f682450c96321414b83750ffe1f843f3888d072633bc16385d904d60b1461f8d5104c617a415d8693020e00fc4c881398b3a04e21c9c13d039d0a5e27e85f106860a5c677437585ce0b7c6c9432b869e0c4e115823c852f09ac14b42c5839e13f41378271058a0d3c1944257898618b20e7c5f1062612b412b86f3039e321212bc5f1062612b417380fb19de192c64285d906560c245f585b504ae2ec2195c2e701f60c242f88313095a33bc135864b0bb2321461f85b504ae2f12189c4fd0c3a192c2a5872f0e5a0c4c115942b26f24da40cc8191033a0cc43c38641094608fc9c983bf12490c4e2a585f10ec20d74b44853d05ce192c2a585f10ec2117416f864108fa0f0c18984711a250c4e18980bb0c110c4e0e78a4684af13f40e786f304ae18942f8822b26f20c4c253801b0656084c20484668657136c2d5938d18ba1baa189c5f1039e0b1c27e86f304564de412b83130eb60d1c122823f011220ec1ba8ba906550dd647884fc865744bc519927c8627188427a932515750b1e37989a704d60e4a12bc4fd045650ac0c8819d014e116c11f41cf89fa095c23282570be2073c27e8bb104d624cc5e242578be2193412b81cf08ba2fb45e48c432c821ffc3f38cef09fa08ac07d93692806070c0e98199174617a413783310e5a4fda162c26b1789073e31881cf0be213f432589330bb1095e16f82e6839f17c415f864d039e0b8449d41cf826a0cec2f8865504e213f412281cf10021fec19588310fde062418994a9062e088451987270e524de416281c326d2095c135858c84af30b45d4845e839f09c409a833b0be21954163810704ae1fd441883750b7a17c407d81ed09fa09145f5951b038652545f181cf0fd61d4c4998be8839f183c308826d0f82073a1bac271292617c427e87230e4e0dd41628beb126613f40e1949517c603ec0f6824517d23304210810884af09c4a49833b026a13f418994a9062e0884391872706ea0b145f38be50386095c39e94468cab09c42f884fd048a1fa43f287e310621fc43fd831329520c5c1108a330e461ca49bc837517c6)) (q (ReplayFast.packedGroup 6 0x4f429f8180832f03f42f64181827614cc3e08807032d050e0d381430301065e2498cd515ba2acc00d837d06c20ccc1308a710c3a065c9a282df1a6e025c1a54197902a2b4c28481558b12049a09dca310a66258c2a086e504ea1dbc38e89dd0cd2124c0aa8127032e12e44f4813b06ae278a13ac53312c6150424981550dca121c4f28197097211d429684cf087609d429144878a8214cc4b1849302aa049c1e8850d090e2cc20cbc6e5032e14b638b876f0ec627b413589e2832f1b94296818d032e04ac16f8155024e19a458889e9272628ec1ab8a8482ab1b940aa483f85962cca0b5c1ed02d520f607e815c906f03f40be481f81fa2d522a2c5452a220d14578481d8422081470f4817824e2afc67d441b8b06106a292d2d30a4a11ea3efc7df28891d5eb3b875683831424a6a93cb03810bd600d82f4902b050c22f480786aa18220bac23d02ea08fa3e7c55501151e16a5591ce8c5b18b4963475796c20ce45a8452b8eba27120c3c493030d0aa600a82a888e70f94adb411b823631120e8c48f03a102b623980ac89ff1a0c3e744fd851a3172021c0430ead076e17e81da88d3234c25541f594a613fa0c3c091030d04e60fa8138867f1e14493433d9412335a153c2a728410cde234890a836b06d427e4127867a27bc0938aa1026a0cdc56f833f0e9e14aa093c12714de099456d818f0e75049e19b8adf067a27bc476941304562ac47aa937928062b340c8819d0156029c24480bb05be049a19bc337100e2d3c71a480795422b1c19b833d13de04d4576863506762e0a19bc33d13de063c558875d066e063c558875d067a27bc37383510e3a2e0c2a3834115ae2b1c402c1370c690cde5508337026a14ae31a8ac6867b14ac71a8a89170614ac56d8807027a2b7ca098aa10dba0cf456386438a7e4eaa295c807027a2b7c4768805190e2ac4563873b0c3a14ac3218555297e2612295cab10a562b7a403c493158d2016643813d15be1d3c56384930a7e158442d880305be2ac4a958b828fef03dca1a45cd88c6128a2dbc5ff0b6d156e2ad85cc8fe31fc45708af917051fc657a8ae505ca2c522e6cb9316c20b94601455b8b9a156a3f6ca9504d62a7a3f5c03d19651f8e5f786c08fb718745bd8b9c8fa730941328b228f535534360425583c60952365c1af0bdd00de10b8c3c806300dc3eb8e1100623baa054c0a9005a1ea4985443b88761b2a3d4c08502b1126e9768a5517dd0d7e1af80fa890b293424d848518591aa65fa94468c53190c07d452b86862e0a07bc01b01fe22dc07c80f68a3b387c8af8e8c862f1b74138833d062d110e1fc855e855b222465387b084f7168c13d42098a561ea20ffc3f9009907be2d382ad0d7254cc0f7416d82224b9205bcc2304d62f7a051c6a901f5022e73191d303fe475499b87d3043e07fc05b91d502da43548d98405014610c42238bef2382474403e9549011614740fb41ffa3aa471c05b840902da435483284810a423c743da9339181e470467c8d0d025102de8ea80b703fe471c5c79065006a12042908f1d0f72203c9bb9319236507fe05b81ff07e218a48d941ffa3aa05b486a9065041214843dc880f0fb646cca42844303fd1f6e05b8629a632592a0ffd1bd035e47020f9c07b080905b60f9816d23a907ce05f91c10b66471c0ff91d50b2e023443887bb03e641920ffc3e507e246f402b91b282db1f6c0ff862902da471a314c5b303fe370c43a8c0e82db05b43e986288fb710ac21891c723661f4e8e9816d1cc6419429087b325f61f4c1fe95b723791f4e05b9319266d05b6731964b1cc61f4c0b691b28fa70f4405b931882db0fc48e9416782ce05b40ac400180024072394c04319151c0e020803f26d9104e20987b088bf044ca334215842a2e0418486cf124616ec340882c842b085422f8a0e842b22a4184821488bf1f4c8778309125a24ac454845f28a22d4222fcb61068a150c3a89463109e2144388882b11064de45bb809f08be1c0c33486cd124650aa22fc7290db6117c5bc840b17211f4e0d494e4842b069400d82151f762d8409e8b810f562d4419c86dd0eba069400d87db10a2220c3e987030cd21b3412588a28fb71d3c2b087d38a6623ba3e7c75f0cf91f1e457846e879311ac1e447c387362cca325c64b01f514a62948d2919f11f064038ac30a7e2b623d6c00f258907f60fe8ecd219e4b2c8a0910b006a014412381388f3b0ac415984be8df314448eb437385960dca10bc2ad042d1b1622e84048c9b011c0df43e78dee47f20a2c6e50846175207bc55107cd039600c80e501ee05141ae461983222482131c2050b3a098a2bdc633001d158e2a78e2f0a5d14de3e9887e887b10f407d41db803615e42c181da8903082c24044f1826a13a631a80fa807b1b1c391867b0d0222d201bc03d006e010c6e744119a0a13c21e7c53715590e2695386f925510656384870f03290dd6057942a839714242b141a381ae55ea026c599041601320c2c6331df505ae0f18b3282cb1b44006407b831e0ff40b2816b00f6061438a8026830b2dec04ac6191c5e54241ba407b8b120ff424f8165012a204ca84816b034601ec11c8a3f07122fbc5998afb07a2061413c835d0396505406780fb10b2422ca7e915f0f62491c87392490826447a0d1c54f030a511c5fe83ce82d70ff40b28095093e) (q (ReplayFast.packedGroup 6 0x4a7c2cb93db01da1ecc97d85d70aca15ac3ad84d7135100b60248037005a136c07c814f0366101c67d806127c6047c09080ad08da02a20a7c4d709a2136c07e81b3009235c4089939300c21cbc39b86bd13521df4067402d806e1abc26d8cfb09a2012407c802d1ae24e4c99480610b8a1cf4667402d81f206cc02488a70606190439a81d51936164411f802d00f2068201bc03707a2136c024814f024e067c17e8b8309ba4bac2ac83f921662ef4956419f81e6053e26d86cf006e0c2418092ed09ae121c1ed4105833216442334037806e047c268804901f2041409383030c8202dc9d88c9b080e16440fa8b4c820b135c26d80fd05be0c24082830706022dfc4a04105a792437a06ec6ed103100de07e84d109ae136c08280dd265200da06ec0f900921b8c2e2806109b61b3c26b938701fa06cc1e693e308360e8c20c859301ba19249548ead239207bc8584105a70e35c436784071472306c625814f0a864c4461340f3843e049a03ac4db0d9d01462cc9533085900eea6b80530076014487b807521f1014602884db09de16cc0d684d101e61ad408290ad216a0e3432781b10c3e067c436887b053617ec07d41b1820a01441fc8e16820b014407986b505a2190410c8eb1068903ce02884db255e01d6320863304320d12028d2ab09b64ab4859805104723d7c61d87b10f6e20d443d84d12536193c03a80f323120a84a9d850b03723aba079d0b3255a4aac7af8c3b0f6e21ec268929b0c9e01d43da93390f624bdc06b939509ae0a1c67282bf00de22ac93c856b039a363a03ac3af01e50146859823f225a05d46c28eaf00a200d42b3807519f249e201dc0530076136c951403b80a6535c31b810503621344334929f21ea461485792a10f8a16642d984d7252e0e34328929d0dee07e433b888924ea220401d88350f5e3d6c68f85df0df1041694f90f5215e1f042d981ad0b324a84268929701fa3aac01a84d7253a07e493a8cf918c223cc2e581048f83035c16780fd0432049c26b90df253a28c407d46378cd21b3c67d808b11ca42ba2d1c05301fa1c8a157c0ff108501a65f782ae80a7190402987c11e5d014e029823923c242142d1822b246e18dc03481ed2472165c1228e85006a03b445287b325f620bc10985d6905f0dc40f6856b0eae21e2029c0530b4610245db45a38b462dac02945a380a62fbc5998637068901a61a282111d09014e842921b2472168c74280350406014c07687b90f120f4c03447c181723a12374c6e9105e4dea2dbd0a5218e10e477b4185830a3be22b9c5b70ae50aae51b826b144d05060a0906885270aac1498fbe8edf08ac4a54037897604a407c828b006d15460168551193900de3678cfb006e2e0a391c64d048518f631e84bf0566379a31ec2b1056a38820dcc035037218f228dd15f0a351c6e9d88b112a591c5e3818f8a8dfb37cc14f8e46871f2ea4992838e869b182c253834c8dd70d5c72946cda6a203ba359c0e702b91aa624a80fa8a0f141ca7946258516252a2a2c0910a891886391835c8beb014409c41b1835606c4828447788ee121461c85c510aa1baa242cf03129d07460e884848ab3385c75982b70ab24bac6fc458781fa161a2a6c351113907ce0f984088767153440f434d975214b21a2c6a90d660d1409386250a1a2ae42848acf022617d41a68add0c420be45488a830b6a19b454f83b315aa29b4a4f43b3829a071437883b3285e0f0430546b3868a049c2fa834d15ba1aa417c8a91150616d41a48a9e8d5317d41a281270c4a06a42849355159d18962fa834d15ba18841a281270352189416f8a830cda15bca598a9e8c4b0d3456e8621068a049cae38a828beb18941a281270a1a2ae42848acf155e18841a68add072a1aa42fa80ba8d5311f47738abe8c4b18841a68add155e150c1a281272a8a2a0a310c9ed068a049c1a68add100e2abc541866d05de066c3308acf0d522b5230cc5bd0c3250aa2dec6210d9a18944644345958a0d3456e8a6d080621449ac85bd13da0e0454f8345155e0d2468e434581220d1405d944329d916f61a68add158a29b4201885b1006219455780fd034a1eaca468a9f15220ce42de8a82869b1bf4557875d069a0ccc1ad83510f8227b21a6c6fd155e1d74359834d0e361b94373813d15aa24f4562880513d91bf61ab8d1d06991ace1a686830a9a27b42a38ad5026e1acc1ab8d1c8d6727b45628aaf0eba18d419986fd12790d3609e89ed15da2a0c3598717069a2b1453681810122158442893590c6a32c40b1812f026a2b540739311153e125c3c39506869b0cec1a68a9e8e2f1acc09e89ed15da151c5628ad5026e18d4199945e8d6704f44f68aaf06821c5c359853314da50b2359caaf027a27b41a087171b26200442b87ff111a21243b7813d13da049c38f8a850cd232345678113288e4e1456a8abf0d65212609e89ed06822bb41a887c1953e04d431a8ac48edf2b14541876f05be1c5c2dc8aae8edf2a0c5fb813d13da503c7188aae8e3b2e741ca471785be0bbc1708127209e2a42359c5391a651a6e75880b90d65199e34d86668bf3599c67390288b6f09ac2fc452d871e03ea291c0fd179d0f5e09383d714fd121e0c080fa88eb017c7bd443b9c0202e4770436199762dea01bcc3d006e3e021a5c0910b6d09d640d8b7a834f003c95a41818276) (ReplayFast.packedGroup 6 0x135c35780d900ae129c22a8e5328821ccc6878dc509de553c9838869243a030a06cc0b309ae02bc05bd41f10bd02ce6798309060e0e5c05980b71ca6344405483f2816f02cc67983010612135c53688a9080e4bb444740b389ae33cc18483071ca64b5468840af89aa4cc2055c36b047e08c4666409b8612302200ec09b031e0074304809b02f6040411e822b0442187436c8b7b1116284a00ec101013648bc00e817b0c8e040404d861d16f6026c080861d173a0d7469b86a72855007604d810102f6006c057931526d206740558221045602cc599801d142502ce0808933013502be00d80af004a008445b8128815f040404d922f02f602cc05b8939011602bc13388a6815f4bb405740b78aee026a059c64108fa18745bd922f0c56006c552896512ce2f7c5f080b3171231b4a5f80ff130a50d4513942b0d2e2eba059c2bf05d64bb4045960f015f5424a40409b813603643c680eb01be0ba463f80af016e2e24080808b2c1e12ec0598baf05120b441388be1229604f425482ab0db204d40fc40b38136036407580b7015e037c174808b2c1e044c3c68bf10202006c11580b3176e17ac0e2801d137d02be05780d901d602dc3a9809b01be2e245f8810118fe05e45f089470b6a2ebc1159401065608fc1558821011220ec5ed876f0f0e176c2c584b281d703645f8821f01b20c245f840df81b22fc45c6810081b302bc0f780d904ca298c06f80eb024e1d4c1328a632826201c53c8a9713ca041e09a833b09d103aea09886505f629e42dc8bf71941037e13f81ef01b202bc1328a63282638c41ef40d984d202be04d8993132a2f740f78ab904fe1114a098bbb015e036461280df1f764b5434b8a3681bf308c5b485b505f22e6206cc357047902be04d8bdd015e38c461240af81362f740f78ab9088a504c5dd8221100e28dc45e80fa813703ac1b88c7f17e20da4135809b01b2075c06f822121de0dc45f88b99020e02bc612410784e20b8419a93052a55037e1b88c7f01b2075c13580eb17e20da45db93790d2a304c5cc809f05c2037c51b813d184a549408340df973209c409a813881b309ac075837118fe2fc41b4822b01be1a5406c40eb86e20da45f88b8d04d60dc463f80b705de2fc40f68369048a2e640ad81d7066a09c42da9641184a1ffc3fd813d02f21f9c3f782ab2a3657c464480eb021208845db914682b709ac1b88c7f06d2037c06cc0b306863092059c7f906a21b9c0c68199065251744ae8718815f05e4094409b81fe0dc463f8bf106d2026c06b859104461cf405794a501be367c1a082aa815f0bfc2ba409b86e22fc41b4809b03a60b5a04dc37106d231fc05980df03ae2e64138809b026a02ba059c333066a0ca45dd409b86e22fc4184837118fe2e641709143013602be07e8a3681370dc406f81d718fe2e6417080e717e20da40a8835d013602bc60c95f106ca1fa4059815a815f1d7c1c88456813703fc1b88c7f027a0aac1a080df03ae09c409a82e106d2026c0ce80af015616441b280d90a023062075c26f04d61c845cc961306e202dc1b4801b18fe1e1c1a095d501be1ffc0eb8289050e1f9c09a95f10b0a162c2be802101b607e460c83cb0a09037e1b880eb0556037c5f8836900360c2430c413986ca041e14a8c1881d709ac1b4940118260d3c1978d4b046a1bbc2128c1f01f612940e891f081bf09ac5b4961306e202dc1b4822b176e2fc413582ef2baa1ffc3fe87e7110603aca3b8b99020e309434786e706a21cc42a680df0e31041e177866d0a76307c3b7826f121e524c60c40ebac260dc405b82ef2baa1ffc44687e70fc205445f8826b04c20da42328c25173a19b4044883b183e1dbc13782bd057603ac17e8b990d2635442f48991020e04e20fcd49526f2070c11094ef0bd105e6184817883af2ebc1358bba82f304f40f7821f02f6040423286d903ae30a467082fd050e0b7425592d503f24de411c8def02f22da20fcd2d52a2604f46148c7f03f208e438a852d2bc6337216ec17b095604f467081ef02f6040423282fd050e04f461492d51a2231fa0ebc1ef02f6040411f822f003612ac16e81d718e90b760f7810102f608fc116822f01f602dc00d92d5180e08640ea8165116e4e3416e931d288a1b4c2a3845e85bb192c35a830e82f707bc080864102f63464251417b83de040430e8b7b245e5424717864108fa0ba40bd832f05ba20841c483af017626349a243af96ae2e245ef960f038d05ee0f782e902021e4c0bd83890c520b445d7438997c2309c335934482f70ba4a2383890442569c0bd4389976e520216ed42b045606640ce8bb728650b465ab8b890b6a2f7a0c5c13503150a6e5c2840c83df50e40f741f9895630a40bc41efa80a1d8c1818d4125aa3eec1a481ef0fa62b9c0fc87a1146e09944fc41f99776099457f41ef860606a40e6c01b25d2228a0dcc3d929f9059e0ac816719960b720d9c3d10b9a17ba0d8c0ff009506b628881570a7227c2037d28b257a3dcc03790c2833f2074a74414f8572262485f40d581fa1932056c59701aa21e201bc0ad00a600b40a784db006e0f9c901414fa402136c01b40ad89ae014a01dc02d0b4500de37d8388805b014ca6b803b015200b426d8eab215e134401b8e97138e2edc11c8d068153014ca6b803b005a0f448578eab09b600de95180352542))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c864803f006e03348828bef24d907e631985d9143607e486381ff2031098e1038c2909cd081e09d82390a2e30a41038afb04c60cdc86390c5003a18cc0f9834484c7010c96c87b9101e098c1379017248e358c95c426f84de0d140f9801d07f20fc4920426f8c661d1450d8d632031098e75d8ec31d120fb48af42079852145c07d881319f21efca8987ad00ee0f4410382630bb237fc1a28b850c8201ec74c42638b3a03b43d887b326024bdc97d8263251e44f480c858d110e4e2c668919d048a0c3463e910284c70f44319808d08e60d1467885af0c82500c03d81e721d9081e86390411c36165c31987bd068a40bc2c4807328062ff40f3413b81f604ec0cf8447086a316467c800f0422081470a41f9a592433c76682030275026e092897f0689006e00d809a81bb006c06e41ef803615420f0c01b0979075e00d85bc83a3006c46141c580361a7201ec01b007906de00d8c80836b006c18a41ad8036266a0c5c01b18e905ee00d883882f3006c464417780360e9a0b0c01b0dc1056e00d87a482af006c3d14147835a055c56c4141aaee2c4a09cc363031504961a28a7b150e27741a58a748213244c149814080eb1d5427440519cfa01042cb80751cda01446ea81250c66383c102878f0f6a1ecc99c92fb032639c402b8e6f021231da03ac13900a301040928e0f1cfa081407d80511cda353c21887b91ce2203c0d98a2280a301d473c8e7d008218cc70782050c9a135473b81771cfe103435a803f056e098c2b6805080eb39f402086331c1e081409281471cda03ec21a8e7100ae01d473781090535051e3378e7c827337542e78e7c824b383c0928e6d1ce610f473e41259cfa39cc07d84411cf2135c26484d5081a39d444b8e7e822f0a7c206410982c239da077d1dd05424542039c0730ec24fdc09e8219102638bc5be809985fa087a039c76127ee04f44098101027a03bc391807301de1d8411288f52afa14cc26a851f008e04f467c881319c2135c09482df0c8201ec2c48127013201e418c93f70112006c199870d082a54241cd8d5d13b21b342be8531285a278c55688f71829040671787c281df07cc11240eb85da0bbc093407380e61d945bd407381d6087c03940eb80e61d841b0870b027a204c9fb821905fa2df2039c361027a204c077835700e61c942c480ea80e704f440980ef01260d843b0801b0b5601ca077c76106c21c2c9fb839a81d7542407740e58b3a165c83e40df8f8e15c430040b7a0fa02dc00e80d9a0ee383c065c3f9008102de12183d1008e02dc1fe906f019641e407d843520e233e403a8610819701042d890771c1e135483f84d7099210341479074816f41cc05f8e0e808339ec05c8f25019602dc0208f248197484c00780fa818b481c00e4041a3ce010473d80bf23fd030e01d8128816f182467c4041872e03ec909800f00820f442e68cf4808303ec9098447241a003c03e935d081a01042d0839f10221eec73d80ed20f5013e02780c50ed900de1fc86fe805b16ac27e400b9de237747ad820300160fbc8af8ef080173d6c0058f63005a1ad47af402d9ec200b476d800b1ec6535c778846f196e1edc43d83d91eb23cbc2b486f709923d72005cef1005a3b6c01b800b016d00de7788f5f005a3b6c7ad829f05623c24790803707f2377205bc02d01963b6a01bc65d036e3bc42ce8f2f0b5600b476d80b729ae13f426786af022e54840618bd9091a23842d785b11dfe3c6446481b51e7e018441993e30d921b1c2568476805b3cbc26d8f63006e3cbca6b802d1ec2167c7908ef1056606ec3db887b142a13447ac400b816e535c0058f5b1bba3d7c3bf8773040d032ea6b84588187032c2678f58816f00cc6ee40a99d2e0e4c74983e11d5d0216202801c80eb01f4395406387a60ffc00e403b89b600bc09086ce805f02bc00d807518be00bc02480fd023e134401d80a907fa0efc05b80f52662199c25380f907460c4423481a1010a22dc03180c303c24ef2061c7df047d02de26d802e815300bc26d8c5f061201d49ee802f0076101c97680af072e03d486b80a914da2cd42ab902c815302a401b94d707e62a1a01dcc5f015e00bc26d80c30e3e134407e8309072e03d412184ab0a5202dc01d40c398be0c1c01780fd015e136c07a90d709a22efc1848397016e12ac01d40b797ee02c60678516805f00bc2558c5f06120c1c1ca80b7016200bc62f8309060e01d4057801b25aa394c11f8d11045616ac01e879906b902de058802f18be0c2418380750036011c1ca92d51ca6344411c803d099e1a84010810d01c902c60178c5f06120c1c03a84ab25aa1bd204dcb9d013600f49e4409b8fd62e72017c2f527f6507c0178c5f061201d49ee840725da026c608825a805f0bd462f8309060e01d435783fd024a04340589331005d02ce67c80b6805f0e5472988bf28823714687921d005e171a058c125021a4e3462f8309283e0ff418380750a460e540588b9d008e33e425385250d4102c636390de80eb02c403a80b2816302cc0248301023e03f405880d7272a0a1a059c0af283e5234059878709c102cea46895c815f33cc18080af01661eac143810d1a4902ce0578cf3060202cc2dd8289051633849ca40b38a9e33cc18080af01660c24183814719f21c72059c4d506a502be05784d52a3a33cc18483070166) (ReplayFast.packedGroup 6 0x1e6000945f00f204f461480c106160a54340867b283e4bb446640f180021932060c13d06de03c40c886a3018103c609e939306de196c0c880c18d0e20b205ac2991f5d026e109801c810b17bc0424079827a338460586ab185201cc00082f900f24b54a448ba880f313040e986ab00e6193411e8251032a0d34a4484ab0de901de985847b078212aa000c00101fa05bc44c406b880e02a400e404f8ae648ac67f93b10b6a595a01fc0fd031e17b2003c1c918f90006003835700e608e40048001007e013c17e87a90431013e9bc950c807f0074003835700e600040048c290472086425583d311f203c45db837319fe0a7c1f54007800e00fc0008c29047233841ae804f12962f0a027c35d001208e46708813009e153c10c831d1b4e038c2c5848526f2176a027cce100020024614821918f2038c272403f801230a411c82fd06ba00fc7179509009e1e1c9c9404fa71a0cc201fcce10472002401f835d06120bf400080fb05be013c9bc85f9245633fc9d895e5123a0072027cba9094e0e3c296858b0c4a4d8201fcc650a9e0b3ca2340378bde0072008ca1914b2283c2178a20800f0c0c004400180120c0c04d87bf00d633e407d800903da30a411c8ce10666022401b824526f2092c14b860d0386074c03b8001000e003c1f4913f2522163440591a12c5e4b2a003c00700221674a7e87b1260200fc44392891d4e07fc2c692952c5e45fa01fd1391c8607fc2c691412c5e4442008d0c11c3e410c85483f90066221c00e87cd0f1202fc6e090b507fa426a003c0fb05be001c981803f086a10ac02782272076410481f84a507fa13542649037145a004481e404f8856165c31987cd0f924c0441292fb0faa21cc136860311362004418804f013e36042398460809f292c20b81370a8900fe8518e1520720fe40198227003a1f343c48c7b017e424c1fe909e800f165c31982df007e53f451587b12602001c6b691271c7607fc2c6912b2c5e4432003c59729fa1ec401f8633071610ac2f2887911361d443ff88010fce20c40038d81018231245d2818929b1001e01f81ab019a013c05a8461189253645d2400199f2022416f800100f218cc2cb8125000e3e8c7d48deb08560fe40668fa5261a0072003c5e7000e089c30187cd0f924c0441287d50f6209b40dd80ed1bee36046248a4b0f4e105a092c5970c663e549818f831f1e379c113842b07f21f247c8801d25f60ff463b8f8c80f3380c7cc90031f564d3c2904077808e1a8201bc0090612026c3df8079001208e46708813276201dc0928cff245614cc19982df05fa1324b2b821916d635c40e180372a5a53c436a95cf0fc9049603b8009001a204c386871305a6086203bc12501364ec4004800d0bf21efc03b8cf901f6217ca5a8541096a26a2092c09b001200342fc87bf19f207b461484d50b5613f403b80fb10be52d42a08ba90f5a401c8588dbb230d026e0048589045201cc3df8079001238bc11c8077280633844098219006f0d740a484851b4d002607d809b024a0f4401b8c290472204c00485ef19f21efc26a931900ee0cf426485790b2a069c15c81ab0366311c61a8633071a193c1a285892806049c0f385c902d600fca7e82b7055906ce1fc83e11bea06e474a41a7801e3b2493783e3033d002607d809b091e30a400481a70002402402b81b2834f08e4614809b07a22edc5f7800902d6049401b881307f20fb47018df3008e0b6c26481a682d737f47ca8fa91f3a404401a82470be9002604d83d104722edc5f780fb024a00dc409800902d633e402384d505b613240cf81a703fa44e486090ff2c9a4a220d3c6332a160d120b5c3d1176e2fbc07d8afb0e060cdc109890325b217343d892f7070605ac0cfc00f257d05ae1f88cd121c900261e88bb717de03ec0b58afb0e060cdc109879525b2173400787b107f20fb498092f71c6e0024714416b87a203ec67c84d5263213242ca816b033e0fa41fc86b51c3e049c31985890689067ea7e83d9033e0fe40d3419f9c7a3a84b268e2a82d707f400783f91c8a3884719841329f9049604d83d1006e30a411c8b33082243f4309898907aa080c10284d502d63b2a04dc09b047200dc00e8c29082204943a090fd02d607dc202416b9666067c07d881319f21efc0078077042208140b582bf0596213470541f7813608e401b801d185204944098b330f024d9451281f7243a13ec13183b0824b2ccc26a8405099607da04dc01d040e07e404d8263024a09ba04dc01d040e07e4147809a83f301ec320409b840e03ec01b8c2904720d1404d83570e1a0d44389839508ba15fc24a8973061607e499493511a21026e1a2820718523384409829306ee0de41a4809b26a210841439329059a0efc5cd429381f630a411c8cd9072a17fc2d2936519250a3e00e80370472135420481f315d600dc00e84d503e60d14204847d0e2a08e40448349094e4de45a9808106da0a2e13289da824b0d24092413b880e127c09d840484df08e467087671ca6500c6b2859084c701cc3754207880e07e42028407006e1efc03c807719f204ec2a7873908f507e611c807306ae2baa09dc7bf00f233e42b184a6806f30a411c80fb0276081c1318cf90f7e01dc28b87ad09de07e41a285892806049c01b9285226a3aec80790bd257a593406690fb17de498a01bc6b5097e)) (q (ReplayFast.packedGroup 6 0x500c55f803b07a200f401580a7045a500c9bc8abf002e007c01288bf052e1b4403e80fb094e05bc8af805280c7163c07d403d8056029c116940326f2007c14b8025198e006c11e84a7005a205a01dc02b014e08b4a019379003a2edc25480a8805703d40c7806900561f8c599402b805600f407a80630102031c01d82610ece18ac0598154818f00ec07a809d04c200f43b380c70c8211f4a8482df005603a44eb8aa9030218543aa85611a6a214c1d5888d2902236cae58b11029619a449840f5807603d4132834481eb097c01d40c780361cea03ac8070c9901a6015824300cf011c0a9815b1a4a193201ec02b0486019c01e864c80cf00ec12f802b04ca0d144b580690d8100f60158608807700f4599803b007a00ac71780670ed2321ca3a896b2b6204040c686990c2e007c409961080cf00ec320847d2a122fbc01e82670036019c106821129022722033c03d04ce00ec03380e9161a027c07d801b0e761d54320847d00560e844fb813d029614fc3c880890485019e00d873b007a007403385d10a1a3af201dc39500564f9c3978aef1c622d4ca8282df0352201c00d8a89007a09a4142803b2bca571c96d801d0a122cdc0898d5b03c100f6015801b024e00f40c78345093a2bbca8288071c620b7c4ed8b5328c60d1c9d3854310ae18cc04a403d872a01d424c803c80eb01d40408a610036049c4eb840310b6200c0528a5c80eb0e54015806380e6090a01ec489003a03a4533402b896200ac12f8063069e04f401e8c870056006c29582670e76052c57e82f10cda16d457a8e2725c6144c00081c106fa57a2031c03d00560ccc00d826704be018c0c7835113ee1cec57e813500e9018e015825f04ce00f4031818f13ed018e015825f04ce00f400d8063031e2c52031c03d031e018a04ac66d1122228406393a280c700ac17882670296571c00d802b007a018c20a85090a2628ec1bf80e31665018e03181e503e1018e17885130a12022a01ec02b072a0d541ab834916a600ee00d8a890cda0bc4134825f050a2c0c2da8af704be09a400d8a890e96389c59b8543038100ae015803b072a0d141aa828a8077063c015803b027a02041a780630dba006c093866d066600f4075819b1372098433088db0a662054535403d831e006c093813d01020d3c3aa899f25c6389c16f800111b60df41e781c08077276c13089e2805700ec0c7803d00760ccc00d8127012a0074015866d044a020204ac6410036049c04a850911b60b042aa875502a211f44eb8541281e25842b0812910a2039caaa40958036022c075812901ce025455480e9893e190204ac01b024e1d540a895d313ae21442a089612aa900ae00d81270a1a051446d869101ea025400d81270d2214343aa8a6111b21f44a79802b10a62144554884126b2186c07d8b7b0a8224bc31a8081294204cc03283e5026e1b5c07484f2828b0b043e740958036049c2868691012a03d60758d2e812b006c093850d0eaa0544a79885126b203ec2a0896102c500f601e8095010200ec059c01b024e1d2c336841505be150caf281c1003a236cb3686ab288e02ccabe80ba81672ab45548489293d025600d803d00761054093835100c6389c46d850902be2dec04a85330a8e55145564081956609845384063952a098452f403d831e00ee1ca835706922d4c0408f770689006e2c4878b007a03f401e8589003609fc031803b09ce05cc059822d0e9a328a059c1750be2139a057c0fd283d018e2c4801b00c60074255821280c71624291803d84fe006c03180af01662e7436385bb007a1a04081824108f20654116822f028902ce00d80f5266202cc3af8429126a08bc0e240b3815e09fc5ce40af84fe16243968063000209fc2c480e5047900ee271802f9ca61c9c21f401b80c60c040bc80630b1209fc01d802f015e069400d80b3080e01ae96a806a81674cec059401b8036090a0bcc58900764bb4a0f8c16818726041ae80e480c7018c9bc94950d9e030c11781df02f1030e03194950b124bb40948115007600da031c9230b12018c25493b904b6030c08ac12900761012061d3e325da0184094869f0229018e9dc858900c604a4491803b1012096a031c5890186018a072c88b01c906ee1438289004255ca0dcc4f504a6116a0d9cbb918d103b6133826917f103961ca822b0fda0d14020863b0c6618e4028824301ca41f404480ed0f72203c0d983970c9a03ec09e818119b21b7422941b380a201041c391e8835718ac253840682ab278c07e8345287605520d3c181154d0556552874f2b4e2aac2838853111a29dcae58154822b03fc45f8025022906660d4830326a90626000944a815b082c290946f015905be213879e82d73c2c76f829f1ded049629e80368183001c33f86830182065412488d6818330a440980730002193411e86870cfe1a0c060830b050626840f340c1847a01e46c780fb0dbe33fa03cc24f1059010e39480430e2d01de6ff8c371fe9001e03c86e700e6000409e864d10263384232823d01820864003832d1596066409282d30e1e01dc1a64125843211943b295ed09964ca2060c079000201cc092872680f3000409e881319c2302c03c81250182054c11e94692c4208dc23c85830616079c26040c1800204f403c881305fa03020a4d4892a190496000945e8183054c11e86a50431) (ReplayFast.packedGroup 6 0x7b402f84db09aa05ac07085b70072165c6dd807680bf0014315862d09ae343c6e280cd18dd009ea1680328027087c16f8333001e162411480fb0e0a135409887331a7e00ca007c21b28720074a84821f0026009c02f800f01720cfa02fcebf0ce6377a009d4392a12004c013c3a916d65202009c21f05fa0b7ca1c801d001e02ac361870509aa0f1469f8054801f0b7c320847d0486086416483332a9a09f442a932909a2133c399934500a9001610f8309000a03a402f88fd004e03ec02f84750c8200141fe821f0246003caa5819f24de0204264801280bf1904002802707fa019c10f4027800a0f440f680272496457c865402781f60014074800f0c1608fc00280e904ea087c9928279004d001607d80d50c82001400e81ed001e015c03584d709aa13240388cf900be0cf405c8091087638740618eb680e3000c10f406b81aa0014007801d043e063c0358cf900be01c4226814681ab03ec002800f0c8200743658218800b03ec764801d000a03543ca92be81ab007495f83e30c82015c93740059d92007410f92bf0f2a0524002855309ae048c00080d482931354a898122800b432c10f81ed25960adc23787b9270600140a8809101e23dea0a3cec307c64ae2033c00100ce101209dc21f17dd04ce10781331cba316c0458e671cd61b3c35a80f2826739a40998e651c1a083c3384133826604a467e86551cbd04ce1cb87dd01f504c63bc855f061e0ff40988ea32b0a377a098c7790abe04c47b88f4f086a135c7b64131833e04c49338771218104c621c92510ee2265a091c00f08ea1eb421b9290818332fc1fa958b02b101ee11183a50361019634594f480ab019403d853300aa11540198b610c1e122c04f87591a6a0eac0d5407b82c6281c5ac805508aa00cc5b0848b094e150495386e9081618cc325405580662d8402a849516b101565ad805502c6281c0a28b6500662d840608b5880ab019402a8b5b05be2e0c0b18a0700f62d741e094891ae21cf42e08129099a134426f8b59089202442a086b909a63de203dcb83006633fc0198b610ea6072c284885310a221044138e5302c6281c1e8803316c234645a288cf09ee0eac9698b59081602442a08451089e17f40fd94012bb204d45a5405596b601945c18055292a070c09188530fce044c5ae94f102be01ea089c3c1022614d2091c163140e00cc5b087530396174c5ae8b5f078225ea03dc0331ca501965ab803302950156019965516c100ce0b18a07028e2d943a7805516ae1264a31885126b2247c48d86410a862d64048807b04860ccca768635125e04cc019813100ca4c6c3ba4055828e05a40b18a0716b215042b0885126b2213c423882b01d22d6c320807b16ca01541c08b4b029a1bc45ce8ae5136a45d420583ab0a5e0212060c2650696055203dc07b095618ac0ba407b82a22d6423e891b123e03045728cff04ca01cc074807b16ca2d6c2d4869711ce102c5a58b5f02765052060c15116b2150423e8089077634dc0de87bf02462d842538e5302e24deca4a94011a3208e442981c316962d143f3836d16ca04a416f80c129e209dc0a48b5c82470eec0a88d37037a11f448d891f0c5601cc5b28697169608aca15823d03220674000812282eb247c23e891b16c201cc5b286971696162425183b706ea2d5c0398b6502a2204c015821f04322dac00082fd03d619345fe82c482e318ac13284a726f22b920b7c0010251058e0b180fd1345058e0b18b5702d203f40d288370666512c299835b16ca5184427884706fa2d7c5ac8c7316c203a48c78b5b04ba2d2a0b4c489093a2d6c0748b6082c701aca26415f9a322d120aacb4b28022b920a5ce53029614344ab8b8282972d841e884ab27b5051e5bd81450c3a00320a2c03f0d061b3a09bc68304ee32ca093c957003504163aa81c082030644082405b833a016a07ac01b1c690036006802a818f124432140c38b4e237a02dc05b079102ce0ea81d8815f03f40bd40a7847e06e4055406b814e0bf401f83d1000604f407e956b0f06013c09f84ab00d5029e0cb803f8612006a01bc3d10c4e12a41094003814e1524ad382c30c36029c001834f006e21f405785f116d6282a01bc589007d000e05381a5006e20dc0b48003016604340db40b3806e20dc16180a702e211ac32040a980820fc4028403781fa05f401b80fd008e1842053c189103d020626c84d7004d014e2218432807b054c157403b805600f4110822b00a602040d980a7010200f40298239005608ac01d807d0152529417c80c2815300ac01e822b140a02041a280530472485c3198040810300f4015822b00a60204053cce11815020601e8221005608ac029864108fa31a411c861d0076006c03e8415059652fc98a82af283d01f61528b7301fe0aa442140538056014c03e84c5173901f61a286a90d36014e01e847d00a600ac11580c3068a08846348a05007601f404080a7092e50d40d4850e814f00ac01e822b06ee0de40dc82cb11d1020601580ff1086035ca52815b03ba0be43c2407d8082014431980b91e4d014e0159327173900f611f802b007a500c0ce819126f20efc0f982c2807b00ac9bc803b007a0f4411f87bf094e014a034c147178e0822029c02b26f22afc029834522be4dd201ec03b00564de400e8bb709520f4c3df823e807700ac053822d26f2))) (q (q (ReplayFast.packedGroup 6 0xa401180f505e20624257801d01da4c8403283fa828709a401140df8e0e00a2031c2f10051008e0d380df13c604f407d8ab300c62ab436d81ab093a03d42ff802301df19b401440638356018c199826514c234ec1dc40df81be018c0a8862281bf018c19981430479018e03181ab047a050c54a80ef00c608f406f8143835608ac1e34063835603d40a1834f06a2278c0148ab30cda018a0a1ca950356037c077c13d15661b74063c0c701f5037e54a81ab0eb213c44f1406f80de4b0a064c3f107f230c2057cdc528820fe4399408f842e03ba036c2a5005101563d0802980da05ac02a826500da00a47188af2805301b401588071a820d24036805502f609944f98ae30a8600a2036c06d011e14cc0578355027a050c47540af8a6611c450686e52cb5026e343867f1059023e0dd805480db01540dd809b00da38c402a8269150d01b604d880700aa01b413489dc80db026ca098055048a05ec014826914e900a69bd885111064d6442787ef0eb2349ca8c8029076a366404780c900da1e6c3e6409b8352501418181cc80ab05ec0b1805502f2037c0c880af01360d241aa81550d2e05620c8c16300aa05e406f8d41015e026c015941302aa1a5c403815882f3058c718805482c70dc43ae817901be04f40ac819102c613c40aa419186a206f20bcc37102f205640e08333037a067a0bcc37102f205ac0ca80af013602ec34b82df033605540c8947683830dc40ca80fd034a1adca1682df281a066a0cac371003606540b541bd832208f20ddc26b00a906e636e95290c5e1c020d9c351069206ca0dbc25904aa1cf4a184011852e08b40f140038006004201bc003006d039600180e481db000c07641b3800632aa027c003009d045600181148283000c0a041b1800615ca0d7c0030e3506ae0018344833f000c3ab419d80061fb20cdc0030ab5065600182148323000c388418f80062bb20c6c0031045062600181ce830b000cb30417f8006217a0bec003245505ee00188a881eb000c07a41798006394a0bac0032cad05c6001965282d7000c67f416980061cd20b1c0032c05058600193b082bf000c3b541598006283a0aac00316a105360018bd08297000c589414980062fca0a3c003166d04c60018bca824b000c5d34123800628ba081c003180503de0018bb481e7000c59f40e980062e1a070c0031605037e0018b8081ab000c62840cd800627fa062c00315ed030e0018baa816f000c48640b180062422057c0031255026e001892c812f000c5fc4093800612aa040c003165501f60018c0480e7000c629407180062eb2035c00317a501a60018b4080cf000c62b404d80062cf2022c77909b613642698045009a0f4410985d500b606bc23182190d7e017e12d802a809b136426d835f09b6013402284d309b201842ea8463081e1b4408f812101ed013626d8b33009a457c0018219166613641a284db090e1d12026c003166608641a28185009a147484790cb02fe40ca026c63301723872022c4db010900ce10780f2805f2d8c3df4015800e000400a4019859606ea00ac00706ae08e400a8003005603d49bc800300622ea467d4015800e08e4343867f0056040c331803304b1001e0018067012e01140238019002a04dc01786870cfe04a4003806b19061c24387807117365434362806914fa013424b805e80e300bc0338019008e0114094800700d6320c3878709002a0492035c067012e1b942a3965b00be08f2017c067008a011c00184e31c6200ba034c4051736130a033c13d037d017e001872d01c9014e204809a809b05842fb89ea8063000c25340278532021a004c35b026d000e001801b031e000c013802b00121f6a013c009000621140cb40098b1200c49c68027031e01cc001830b032e0024000804d0f960eb441f89d4809b009c0c78003032e000432681f3018900260188027031e000c0cb800900e6139c67c8053000202dc20680510082082c6dd805f0d5a0134908405f881a000c315818100d2021c15180df22b9014e67c87cb075a505405840318ef2009a004c0270ef2009c001818f0b12065c01881f3008e00240df40318b12063c001941f032e00c40398003003a544c2f7802b176e50ac11c8ca8806318742c4800c804f000c015861d1a6e009c02981f30126000c018801c80a7187469b87be806706440ce80590fed00c609485ef008a03e42df849a804f025c057400580fa0a42001c0050006003e3bc821e8007000c10f8005000218240788004800700140f98085043e000c161864108d6118c0028589043e000407d881b045201cc00782d50dbe009ca1583ac804f00142c4822900e613ac1308032801f001471780730c820b0c231821904fa54242a7942f0972530a002c21f05be014c018800f048a190423e80050c56090c11f833301f6009c074860b1a023bbca168a2a804f014c01382c280a7087c00789330c3a4c9c1258053173a03f40d283a51945014e0078933264e000c5ce4027810a190400280e908c6007402980fa801f003c009cb6b0109003e04c800f0b12206c5bd822901d2090c11f860b002614cca25835d282a033a009c00f015619041fe9509290208640e1821f05be03a411f860b04860ccc2c4881b0c7e1d24114847d01f60f440028013004e017c35a8561285a214c5ca939b17f5017e11f860b000a) (ReplayFast.packedGroup 6 0xa7c724401987a2024c1094007800a0acc0134005800e0094002820f0b723eec01d4005800e0094002802d008e00aca098019052e0be40d494a5194500b6121802d048600941bb83790692125c053402d81ae08fc9ca85f3294a162c166812101fa01ac1714025800e008603e8014800f001c10f8219005200b401b803118f2008401280050596331411e8313064e57b40f58479005e2ff201bc23d007a04840594031800a1e7439f80510082103403280bf056e1dc400e874707fa47ba016c243000f001410f8219006200b40008006805b0c7c165802d18f21b2423c8021122a2df2018c005043e086416595f50092035c0398058800f087c10c80e305964e5418f80ab047e09442a58309031a1382002c031005200140038045006e222c1588410806f00dc0028007008a19740148069006208f41898289092e067400a833501c900de003806900622e341898cc4800f00a4018800711160acc3a04007806200a4002806d010203f40968069048608f4115800700322814903803681031e744458041242e01c631981aa80db01a401881ed171a08640ea806d294a08d4157406d805201b40384005805201a40188153047a08ac163800480e300a48af8b2880d301a40154037806e0acc2c0915f00e100de028898722be00da038ce8f11e643aa034c06904322154042406d8f3a02a44d8403791e64362018c07100da00dc01895f501ae03fc039c591034101c601b8031294a0c6c036937925d615f42c580d7043e03fc64e82a70109016697585852bea07ac02c81a080db01a40188001015501a610f802a806300dc07e8069006200dc035c2cb059a035c167804501fe295464e8591024226ac39880830cfa059a018c099006e00a406b80ff00d226ac52a801503ae189c0758133011612d40188201129a26ea034c099005500de034828d0cba04a401b806b09fa2d1c599816d1a4a00ea035c01b006f01a4094865d0432038c63c82cb1066008406d831b02ba13f449f941f03ea096401b8b9b003901a60b7823f0cca138a033c03901f5015615b847e809b0b9c48b401f803e0ac433c401f816a103200bd4130011000e004802b135600a40d482730332149c13f88070006099404e801700ce01ac0398071026a09c41728364802f005c0a680d5018604d418b810b02721fd200bc5430cda005c09880e905ca041200bc66d0b6a15bc2848124800726ac13280028013002400b833301da052c3ac804d003e0d6c1a889f709e20382026c00901da01340a28b16809b00ac359800901da052c24e80170de601541a789f7005255fc67b80fa802f00ac00b8097060a013400b80090296127404486f300aa025c01580290f5627dc359957e809b005c04b8d1d001200ac184858713ee013427682f2809b005c01483470012150c3798141241d005e004801701da2c5c014814b0eb2038409e810713ed005e004804d162e0024014813701de052c24e802b002e2bd43f8869300da2c240348b0f02d206bc4e481cb021618cc42992090fce0a746a8406d8b964c8200bc23d0466005c17e81db0222062c13b82d902320abc03640698dce12ec9e08183046627ac0c583a30b59013601583050149002613580b100d21d7405b8009026e13fc0668333009a201404040b7816201a43ae80b706660d441ad80e1019a04d431a8080816f02c403480b70766033205bc0f301be02c403480290eba0bbcaea880110ae0d042b085d3268a14cc0268509150a17740a340b18de6007c05880c50de603d405b801d093202ec968802a817700a406680e72afe024404040b78162031401582fd1aa604ec08a40b180560afc05b80b1012d02de00e86f301ea033424c80bb05c200a2058c309022a553410e405581da05f407080f500aa02c405b80cd01be1a5a02ac0ed01c2031c02a89f6818f1b7419c80c681eb007c41e802a81db09fc052c0a5003f03b400f40e181ea2c1407081b081eb09fc0d8401f812e2d0a00bc017003e08c41ac40ef814a0582076c0e1012e2c5c135806881c3025c0528807140600ac2938b07026a1d541819505066618d459740a58ec650140154097814a201c04b816081bf124c0404097814a201c07080a50de6052c0b88029012e0bbc06f934481c30294015849d01c203b40d280fd0052231c0e3817481db201c05240e180560dec06fd5a702d102960528a0101be038407788511106213c066874f0056149c0cc8d4113ea27f4199869103710386066802b039606644fe40df99ce0332052c0fb0056124c048840306da214442d88831006029406f81610a4e2c1206fc5ff0a86037a052c02b01e6038401480a50a4e052a02ac49d00a9032e0d68502813f09146c7409780d20d0c0a54095a5960e74939407d84ce09ac0d5406581960142031c79d139d005600d801480470a7c728401582860614011810300c6065c091802905e2005403e854328c60d1c42b8211012900560cb812302061d5400a833306a213c407b4015802a090a031c103030a019404b85092b1221444418063024603f40d282f5013e01f460681a501fa20dca25918f06fa0ccc299823b274600a204fc0152acd018e081818500ca025c284958910a622343aa806305be323401480fb125e0ad40c340638046018c099406580ca040c3aa802b0226052404f95a702460e8407d40658906)) (q (ReplayFast.packedGroup 6 0xca006c00b0606002c7188001023e06a417c80ff01f2003459981ab0006005c029806f02360f5c020400d800203e40058e31023e06a417c80ff008a00a4073810125da06842028407025e0efc26b847d04860c84199800d031e277c24393d4801b43f43a0851710521ad400640018252000400582f9060606a417a941f0cea00ba006c027017200c2000c00b001a000403a400d874a0e8c014800b04860de41bb8349108a557c17c8303060e0bd4053800d099e13545fe8279036a07a406e80cf16660f5c00a400d9b8a02e402a400b8016003410f801a801b00fc005c00d05be00a410f800a801b007c006802305fa086409e80fd034a0bd469287ab181a043411f82f7009e01ca011c01f032e003200fc133005a00e468b821f00e10036006840901e2004e03180bf017a008a006c02105fa08640148025006a054c32693e5023a08f410c864d002600dc03e84052a9226cc03d8cc5075a146402c800d00a21fcc00f40358002009601082fd0432090c11f8165004a1014009803500d2010c07f8008808717140c5855d09ce13e425040258052008411f8219048611f417e83fd009a0d4402b84d101fe068c6b88009008601b402382710049015e010821904860bf423e83fd009a0d440b2823f283e4e3402f404d847e057c0348abb0eee0d74026807900ae01ac02e83a30195017e1d1817f013e5114ae68076805f2e6c9ff805e801300bc004407d86260022001c245000501ee04d8008802300440044079848a06ca002c005029d00ae122802a80ef01e4004404f848a013a039c07b001101be0f7800880db09140d8406b848a06ba034cb9d0011019e00283f680cb00141ee4063800a408a030cbb7001101660028a4880af09145be4055800a1dea029c591001101361228322809704fc0044049a92a0022023c24502e9010e122816880830014a2d403d800a4dd201dc25b001100e60029066806f093c0044035845e0022018c0051df100b60029068804f001470e4025800a4152011c0051b9d007e0029070802b001485e400d800a41f2005c0eb0029001e00280d90c7a018c1fc873e800b001c006800501fa248c00f881301fe06fc11c800b005500160068007041e06ac01480050045007e00f8007025208fc26d8019003a1014204954909b2175200fc00d000e083c0d58029000a00ec319808e8017003400281b6800f03ec006801f030206ac014801b005600140058045000e1914000871509aa08fc265938d0c622e740258085045a20341bb815b00fd002e07d800d003e060400d81ab005200ac00280250ef2048408f80fd047e08ac11780212abe0be44ef84950122002c3428f43018215ea012c00d003e06ac014800512fd007e01480050406081400f8045098d008e02686330211007e10182050059001e01880250c66001a009c2450f51003610f8029001a004c003c0050a3201040228006802700040118013008a003401481ed025a1f5c96c87b9101e001400f84c7004e00d43cb8c6b08963df201ac00522ca0a849264023800200a40068013008a008c013c0050649008e009804509ae00a40068005073200a401182a10ce63df2011c00500ce3c3200fc0050839004e0008029001a00b405c80051855003618181ed0026003412187790052001400f868d004d003601187790052004c002802303da00c40128385099e011c10c823d001a326c9c6880c80630a6408b4025800a45741588fbe801b00a401385210f664bec002899907f200d41c285ab0c66159405686af0de6003434482790786327c970864c8047090c009c0010026009407f8085043200bc5b54013800207b401280430a2a1ee44078029002600dc2cd80228027086401281ed0052001406480850b8a018400e8053009600e411f8013045e093c1168c9b00620a7c01e84b702e605dc32c80a2807b012c00285d52656108c0ab825680630014064851b01f50096000802509a2012402282190b3a00a40f6800500620a8401e8de508023b3475c878f0c6603443d887b50f6608fc01787d926724bec0c98ea91b1e0c3414082bf2a9a0f1463b841e807b00942ce802900620a841ce84d10092011410c81ed047e00bc02a84d7007901562ce8b6b012900f629087b325f61ed499c859d0c6600f41fc801d011a15ac30287df14e6301c1fe80b91e9100f67b9926900de120402b8c06806300a401280450062012410c802f00a900c600280871bca26f472b865f077900be11f824f193604840694025800207b401480390b56086411f802504a208ac03c865709aa512c310402583da4b3c28a87b325f61ed499c87b10fb208840148039099e08642ce8059053e00f401780231b9a00c431981930ca603446fb8d8f061a0a0415f954d0142009201ec1ed259e14543d992fb005200e426782190b3a0e740328b6b09aa16741ce8ed71ff201dc319808d089a00f2032c3d107f2271c7f9405980120d9c0f692cf0a2a1ed499c8219038600a40028055005e008c32f8d09013a36fc2f085e3049a1aec358853680ab00145b5877101723c1a01ec56b0e8500e600092cf0a2a1ed499c800500aa169425f863305423b4401c827b0cda181a01dc005042e2d9a01bc0050df900c60028dfb053e393a017c0052a1d00b600294f8804700140118dfc804f001402882b1053237b2012c0051bea) (q (ReplayFast.packedGroup 3 0xac000801d26aa000e0258002800f0024010400580020074002800b04861de40028007005100160008009001e006400284d10b862ccc0d5802b007a016c006400f80160004004802b001e0014a0f936500c21994006400f815e00a2005c127002900260048243001e002a004c0090002001400e40098432000400e800b01fe000410f801909a2313403082390011003600080490d7e00ea005c001003a00a4006821f0016004410c951300ca338c1b980068023004c006c0010125002e00080190039000e04980648003000407e800b04fe003410f800d0002002c0d48923135604ac08780ff03a2000c008401580ce) (ReplayFast.packedGroup 0 0x28007035200240158001003a002c02293fb0005002e00381a90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31723 : (runProg 6 (evenMask 217) (s31723,get4 s31723 0) p31723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h8 h24 h48 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7149 u116 116),(R u1 Z3 1)⟩,⟨(R u24 Z981 24),Z5100,(R Z7716 u118 118),(R u24 Z981 24)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5745,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2774,(R (R Z6745 u68 68) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R Z7248 u82 82),(R u65 Z233 65)⟩,⟨Z1261,(R Z5230 u90 90),(R Z7806 u118 118),Z1261⟩,⟨(R u8 Z2034 8),(R Z6008 u68 68),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z3002,(R Z6839 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z512,(R Z4334 u102 102),(R Z7392 u116 116),Z512⟩,⟨(R u76 Z1430 76),(R Z5445 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2238 u108 108),Z6252,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,Z6959,Z3199,Z3199⟩⟩,⟨⟨Z720,Z4548,Z7611,Z720⟩,⟨(R Z1656 u88 88),(R Z5585 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2529 113),Z6600,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3342,(R Z7037 u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7172 u118 118),(R u65 Z25 65)⟩,⟨Z1023,Z5135,(R Z7739 u118 118),Z1023⟩,⟨(R Z1920 u102 102),Z5781,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z6763 u68 68) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3878,(R Z7266 u82 82),(R u15 Z317 15)⟩,⟨Z1297,Z5256,(R (R Z7825 u108 108) u118 118),Z1297⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6092 u116 116),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u127 Z3051 127),(R Z6857 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4380 u90 90),(R Z7450 u116 116),(R u76 Z603 76)⟩,⟨Z1481,Z5471,Z1481,Z1481⟩,⟨Z2329,(R Z6330 u108 108),Z2329,Z2329⟩,⟨(R Z3229 u118 118),Z6985,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4592 u102 102),(R (R Z7630 u116 116) u118 118),(R u79 Z753 79)⟩,⟨(R Z1737 u42 42),(R Z5623 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2547 49),(R Z6662 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7073,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7198 u82 82),(R u1 Z44 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5160 u102 102),(R Z7759 u108 108),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1938,(R Z5815 u102 102),Z1938,Z1938⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z6790 u68 68) u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4156 u102 102),(R (R (R Z7285 u82 82) u108 108) u118 118),(R (R u8 Z375 8) u16 16)⟩,⟨Z1355,(R Z5279 u102 102),(R (R Z7847 u108 108) u116 116),Z1355⟩,⟨(R u106 Z2116 106),(R Z6164 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3093,(R (R Z6877 u68 68) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u102 102),(R Z7488 u118 118),(R u79 Z647 79)⟩,⟨Z1512,Z5507,Z1512,Z1512⟩,⟨(R u48 Z2363 48),Z6494,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3259 127),(R Z7004 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4682,(R Z7662 u108 108),(R Z889 u22 22)⟩,⟨Z1796,(R Z5674 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2634 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,Z7106,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R Z7231 u82 82),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1190 8) 24),Z5211,(R Z7784 u116 116),(R u24 (R u8 Z1190 8) 24)⟩,⟨(R Z2002 u47 47),(R Z5960 u68 68),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2953 113),(R Z6822 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4218 u102 102),Z7352,(R u65 Z450 65)⟩,⟨Z1395,(R Z5418 u90 90),Z1395,Z1395⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6210 u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3151 127),(R Z6898 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4508,Z7590,(R Z695 u16 16)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R (R Z2478 u16 16) u47 47) 48),(R Z6558 u116 116),(R u48 (R (R Z2478 u16 16) u47 47) 48),(R u48 (R (R Z2478 u16 16) u47 47) 48)⟩,⟨(R u127 Z3292 127),(R Z7020 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z962,Z5061,Z7690,Z962⟩,⟨Z1826,Z5716,Z1826,Z1826⟩,⟨(R u49 Z2701 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,Z7129,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7155 u116 116),(R u1 Z8 1)⟩,⟨Z985,(R Z5105 u90 90),(R (R Z7725 u108 108) u118 118),Z985⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z5753 u102 102),(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R Z2778 u22 22),(R (R Z6749 u68 68) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,Z3858,(R (R Z7252 u82 82) u108 108),Z247⟩,⟨(R Z1283 u90 90),Z5236,(R (R Z7810 u108 108) u118 118),(R Z1283 u90 90)⟩,⟨(R u48 (R u8 Z2039 8) 48),(R Z6016 u68 68),(R u48 (R u8 Z2039 8) 48),(R u48 (R u8 Z2039 8) 48)⟩,⟨(R Z3013 u90 90),(R Z6844 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z530 15),Z4357,(R Z7396 u116 116),(R u15 Z530 15)⟩,⟨(R u76 Z1440 76),Z5454,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u48 Z2248 48),(R Z6274 u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3209,Z6964,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z735 15),Z4552,(R Z7615 u116 116),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5598,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6616,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z7042 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7180 u82 82),(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),(R Z5139 u102 102),(R Z7743 u108 108),(R Z1048 u22 22)⟩,⟨Z1926,(R Z5790 u102 102),Z1926,Z1926⟩,⟨Z2855,(R Z6769 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R (R Z7270 u82 82) u118 118),(R u79 Z341 79)⟩,⟨Z1301,Z5260,Z7829,Z1301⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z6104 u82 82),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u127 Z3062 127),(R Z6862 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4400 u90 90),(R Z7465 u116 116),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1494,(R Z5476 u102 102),Z1494,Z1494⟩,⟨Z2342,Z6412,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z6991,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4604 u102 102),Z7642,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1761 u102 102),Z5641,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),Z6672,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7077 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7216 u82 82),(R u65 Z70 65)⟩,⟨(R u24 Z1132 24),Z5166,(R Z7764 u118 118),(R u24 Z1132 24)⟩,⟨Z1942,Z5835,Z1942,Z1942⟩,⟨Z2912,(R Z6809 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R Z7289 u82 82),(R u1 Z414 1)⟩,⟨Z1366,(R Z5284 u102 102),(R Z7851 u118 118),Z1366⟩,⟨(R u106 Z2167 106),(R Z6174 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3110,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z658 79),Z4460,Z7570,(R u79 Z658 79)⟩,⟨(R u86 Z1528 86),(R Z5518 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u106 Z2381 106),(R Z6516 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3264,Z7008,Z3264,Z3264⟩⟩,⟨⟨Z936,Z4700,Z7669,Z936⟩,⟨Z1813,(R Z5679 u102 102),Z1813,Z1813⟩,⟨Z2655,(R Z6710 u118 118),Z2655,Z2655⟩,⟨Z3519,(R Z7116 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3793,(R (R Z7236 u82 82) u118 118),(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1201 8) 24),Z5216,(R Z7790 u108 108),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2009,(R Z5968 u68 68),Z2009,Z2009⟩,⟨Z2965,(R (R Z6827 u68 68) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z465,Z4242,(R Z7359 u116 116),Z465⟩,⟨Z1401,(R (R Z5422 u90 90) u102 102),Z1401,Z1401⟩,⟨Z2189,(R Z6218 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z6906 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4516,Z7596,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5548 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6566,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R Z7025 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z967,Z5067,(R Z7695 u118 118),Z967⟩,⟨Z1830,(R Z5722 u102 102),Z1830,Z1830⟩,⟨(R u49 Z2717 49),(R Z6732 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,Z7133,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7164 u108 108) u116 116),(R u1 Z15 1)⟩,⟨(R u24 Z989 24),(R Z5113 u90 90),Z7729,(R u24 Z989 24)⟩,⟨Z1885,(R Z5760 u102 102),Z1885,Z1885⟩,⟨(R u63 Z2823 63),(R (R Z6754 u68 68) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u8 Z262 8),Z3863,(R Z7256 u82 82),(R u8 Z262 8)⟩,⟨Z1289,Z5244,(R (R Z7815 u116 116) u118 118),Z1289⟩,⟨(R u48 Z2044 48),(R Z6026 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u63 Z3024 63),(R Z6848 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4362,(R Z7421 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1467,Z5459,Z1467,Z1467⟩,⟨Z2295,(R Z6282 u116 116),Z2295,Z2295⟩,⟨Z3216,Z6970,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),Z4572,(R Z7620 u116 116),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5603,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6624 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z7046 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R Z7185 u82 82) u116 116),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),Z5146,Z7747,(R u86 Z1057 86)⟩,⟨Z1930,(R Z5795 u102 102),Z1930,Z1930⟩,⟨Z2871,(R (R Z6777 u68 68) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z349 u72 72),Z3886,(R Z7274 u82 82),(R Z349 u72 72)⟩,⟨Z1305,Z5266,(R (R Z7834 u108 108) u116 116),Z1305⟩,⟨(R Z2104 u42 42),Z6132,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3079,(R (R Z6867 u68 68) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z619 15),(R Z4413 u90 90),(R Z7476 u116 116),(R u15 Z619 15)⟩,⟨Z1499,Z5485,Z1499,Z1499⟩,⟨Z2347,Z6436,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z6995,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4619 u102 102),Z7646,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1772,(R Z5654 u102 102),Z1772,Z1772⟩,⟨(R u49 Z2597 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7098,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7220 u82 82),(R u1 Z91 1)⟩,⟨Z1168,Z5181,(R Z7771 u108 108),Z1168⟩,⟨Z1948,Z5860,Z1948,Z1948⟩,⟨(R u49 Z2921 49),(R (R Z6813 u68 68) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4200 u90 90),Z7320,(R u1 Z426 1)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨(R u106 Z2171 106),(R Z6186 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6888,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z671,Z4472,(R Z7576 u118 118),Z671⟩,⟨(R u86 Z1535 86),(R Z5529 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6536,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z941,Z4722,(R Z7678 u108 108),Z941⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2667,(R Z6718 u68 68),Z2667,Z2667⟩,⟨Z3536,Z7120,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3800,(R Z7240 u82 82),(R u1 Z206 1)⟩,⟨Z1236,Z5221,(R Z7795 u116 116),Z1236⟩,⟨Z2022,(R Z5988 u68 68),Z2022,Z2022⟩,⟨(R Z2986 u42 42),(R Z6831 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4250,(R Z7372 u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨Z1409,(R Z5429 u90 90),Z1409,Z1409⟩,⟨Z2198,(R (R Z6226 u82 82) u118 118),Z2198,Z2198⟩,⟨(R u127 Z3166 127),(R Z6910 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,Z4524,(R Z7602 u116 116),Z712⟩,⟨Z1606,(R (R Z5556 u90 90) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R Z6582 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R (R Z7029 u108 108) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z972,Z5072,Z7705,Z972⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R Z6737 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z7137,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7168 u118 118),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5124,Z7733,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1911,Z5776,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3873,(R (R Z7262 u82 82) u116 116),(R (R Z295 u72 72) u102 102)⟩,⟨Z1293,(R Z5249 u102 102),Z7819,Z1293⟩,⟨(R u48 (R u8 Z2048 8) 48),Z6068,(R u48 (R u8 Z2048 8) 48),(R u48 (R u8 Z2048 8) 48)⟩,⟨(R u63 Z3037 63),(R Z6852 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4376 u90 90),(R Z7429 u108 108),(R u79 Z555 79)⟩,⟨Z1471,(R Z5464 u102 102),Z1471,Z1471⟩,⟨(R Z2317 u47 47),Z6290,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3225 u118 118),Z6975,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4581,(R Z7626 u108 108),(R u79 Z748 79)⟩,⟨(R Z1733 u42 42),Z5614,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2543 49),(R Z6644 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R (R Z7051 u82 82) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7194 u82 82),(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),Z5155,(R Z7752 u118 118),(R u86 Z1110 86)⟩,⟨Z1934,(R Z5808 u102 102),Z1934,Z1934⟩,⟨(R u24 Z2877 24),(R Z6784 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4136 u90 90),(R (R Z7280 u82 82) u116 116),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1309,Z5274,(R (R Z7843 u108 108) u116 116),Z1309⟩,⟨(R u106 Z2110 106),Z6154,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,(R Z6873 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z630 15),Z4425,(R (R Z7481 u108 108) u118 118),(R u15 Z630 15)⟩,⟨Z1504,Z5497,Z1504,Z1504⟩,⟨(R u48 Z2352 48),Z6445,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),(R Z6999 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4640,(R Z7650 u118 118),(R Z885 u22 22)⟩,⟨Z1786,(R Z5663 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2609 49),(R Z6690 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R Z7102 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R (R Z7224 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z5191,(R Z7777 u108 108),(R Z1179 u88 88)⟩,⟨Z1989,(R Z5886 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R Z6817 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4209,Z7343,(R u65 Z441 65)⟩,⟨Z1390,Z5306,Z1390,Z1390⟩,⟨(R u106 Z2181 106),(R Z6198 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3126 63),Z6893,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z690,Z4492,(R Z7583 u108 108),Z690⟩,⟨Z1542,(R (R Z5533 u90 90) u102 102),Z1542,Z1542⟩,⟨(R u48 Z2466 48),(R Z6552 u108 108),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7016,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z951,Z4732,(R Z7682 u116 116),Z951⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨Z2671,(R Z6722 u68 68),Z2671,Z2671⟩,⟨Z3553,(R Z7125 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3817,(R Z7244 u82 82),(R u65 Z225 65)⟩,⟨Z1251,(R Z5225 u90 90),(R Z7800 u116 116),Z1251⟩,⟨Z2028,(R Z5996 u68 68),Z2028,Z2028⟩,⟨(R Z2991 u42 42),(R Z6835 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4322,(R Z7381 u118 118),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u76 Z1426 76),Z5441,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨Z3195,(R (R Z6914 u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z716,Z4536,(R Z7607 u108 108),Z716⟩,⟨Z1645,(R Z5578 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2525 113),(R Z6592 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7033,Z3325,Z3325⟩⟩,⟨⟨(R u24 Z977 24),Z5092,(R Z7710 u118 118),(R u24 Z977 24)⟩,⟨Z1838,Z5740,Z1838,Z1838⟩,⟨Z2755,(R Z6741 u68 68),Z2755,Z2755⟩,⟨Z3613,(R Z7143 u118 118),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7150 u118 118),(R u1 Z4 1)⟩,⟨(R u24 Z982 24),Z5101,Z7717,(R u24 Z982 24)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5750,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R Z2775 u22 22),(R (R Z6746 u68 68) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7249 u82 82),(R u65 Z237 65)⟩,⟨Z1273,(R Z5232 u90 90),Z7807,Z1273⟩,⟨(R u48 Z2035 48),(R (R Z6010 u68 68) u108 108),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u106 Z3003 106),(R Z6840 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4338,(R Z7393 u118 118),(R u15 Z524 15)⟩,⟨(R u76 Z1437 76),Z5451,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2240 u108 108),Z6254,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,Z6960,Z3200,Z3200⟩⟩,⟨⟨Z721,Z4549,Z7612,Z721⟩,⟨(R Z1657 u88 88),(R Z5586 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),Z6604,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3345,(R Z7038 u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7175 u82 82),(R u65 Z27 65)⟩,⟨(R Z1044 u22 22),Z5136,Z7740,(R Z1044 u22 22)⟩,⟨(R Z1922 u102 102),Z5786,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6766 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R (R Z7267 u82 82) u108 108),(R u15 Z318 15)⟩,⟨Z1298,Z5257,(R Z7826 u108 108),Z1298⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z6096 u118 118),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z3056 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4384 u90 90),(R Z7458 u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1482,Z5472,Z1482,Z1482⟩,⟨Z2330,(R Z6340 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R Z6987 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4597 u102 102),(R Z7631 u116 116),(R u79 Z757 79)⟩,⟨(R u106 Z1752 106),(R Z5624 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2548 49),(R Z6664 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3454,Z7074,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R (R Z7200 u82 82) u118 118),(R u1 Z45 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5162 u102 102),(R (R Z7760 u108 108) u116 116),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1939,(R Z5816 u102 102),Z1939,Z1939⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6791 u68 68) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z406,Z4160,(R (R Z7286 u82 82) u108 108),Z406⟩,⟨Z1362,(R Z5280 u102 102),(R (R Z7848 u108 108) u118 118),Z1362⟩,⟨Z2122,Z6168,Z2122,Z2122⟩,⟨Z3094,(R (R Z6878 u68 68) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4448,Z7567,(R u79 Z648 79)⟩,⟨Z1513,Z5508,Z1513,Z1513⟩,⟨(R u48 Z2364 48),Z6496,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3260 127),Z7005,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z917,Z4688,(R Z7664 u116 116),Z917⟩,⟨Z1799,(R Z5675 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2635 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3771,(R Z7232 u82 82),(R Z139 u68 68)⟩,⟨(R u24 Z1191 24),Z5212,(R Z7787 u108 108),(R u24 Z1191 24)⟩,⟨Z2004,(R (R Z5962 u68 68) u82 82),Z2004,Z2004⟩,⟨(R u113 Z2956 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4224,Z7353,(R u65 Z452 65)⟩,⟨Z1396,(R Z5419 u90 90),Z1396,Z1396⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6212 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3152 127),(R Z6899 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z697 u16 16),Z4512,(R Z7592 u108 108),(R Z697 u16 16)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R (R Z2479 u16 16) u47 47) 48),(R Z6560 u116 116),(R u48 (R (R Z2479 u16 16) u47 47) 48),(R u48 (R (R Z2479 u16 16) u47 47) 48)⟩,⟨(R u127 Z3294 127),Z7021,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z964,Z5062,(R Z7692 u108 108),Z964⟩,⟨Z1827,(R Z5717 u102 102),Z1827,Z1827⟩,⟨(R u49 Z2705 49),(R (R Z6729 u68 68) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,Z7130,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7157,(R u1 Z9 1)⟩,⟨Z986,(R (R Z5106 u90 90) u102 102),(R Z7726 u108 108),Z986⟩,⟨Z1871,(R Z5755 u102 102),Z1871,Z1871⟩,⟨(R Z2779 u22 22),(R (R Z6751 u68 68) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u8 Z249 8),Z3859,(R Z7253 u82 82),(R u8 Z249 8)⟩,⟨(R Z1285 u90 90),Z5237,(R Z7811 u108 108),(R Z1285 u90 90)⟩,⟨(R u8 Z2040 8),(R (R Z6018 u68 68) u116 116),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z3018,(R (R Z6845 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4358,(R Z7397 u118 118),(R u15 Z531 15)⟩,⟨(R Z1442 u90 90),(R Z5455 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2250,(R Z6276 u108 108),Z2250,Z2250⟩,⟨Z3210,Z6967,Z3210,Z3210⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z4556 u102 102),Z7617,(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6618 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z7043 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7181 u82 82),(R u65 Z32 65)⟩,⟨(R u86 Z1051 86),Z5142,Z7744,(R u86 Z1051 86)⟩,⟨Z1927,(R Z5791 u102 102),Z1927,Z1927⟩,⟨Z2859,(R Z6773 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R Z7271 u82 82),(R u79 Z343 79)⟩,⟨Z1302,Z5262,(R (R Z7830 u116 116) u118 118),Z1302⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6106,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z3063 127),(R (R Z6864 u68 68) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4409 u90 90),Z7467,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1495,(R Z5478 u102 102),Z1495,Z1495⟩,⟨Z2343,Z6414,Z2343,Z2343⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6992,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4611 u102 102),Z7643,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5650,Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R Z6676 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,(R Z7080 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3739,(R Z7217 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u24 Z1136 24),Z5169,(R (R Z7766 u116 116) u118 118),(R u24 Z1136 24)⟩,⟨Z1943,Z5837,Z1943,Z1943⟩,⟨(R u49 Z2914 49),(R Z6810 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u1 Z415 1)⟩,⟨Z1369,Z5289,(R (R Z7852 u116 116) u118 118),Z1369⟩,⟨(R u106 Z2168 106),(R Z6176 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6882 u68 68) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z659 79),Z4464,Z7571,(R u79 Z659 79)⟩,⟨Z1529,(R Z5521 u90 90),Z1529,Z1529⟩,⟨Z2384,(R Z6524 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3265 63),Z7009,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z938,Z4704,(R Z7670 u116 116),Z938⟩,⟨Z1814,Z5695,Z1814,Z1814⟩,⟨Z2664,(R Z6712 u118 118),Z2664,Z2664⟩,⟨Z3521,Z7117,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3794,(R Z7237 u82 82),Z194⟩,⟨(R u24 (R u8 Z1202 8) 24),Z5217,(R Z7791 u116 116),(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2010,(R Z5970 u68 68),Z2010,Z2010⟩,⟨Z2969,(R Z6828 u68 68),Z2969,Z2969⟩⟩,⟨⟨Z476,Z4244,Z7361,Z476⟩,⟨Z1403,(R Z5423 u90 90),Z1403,Z1403⟩,⟨Z2191,(R Z6220 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z6907 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R Z4518 u102 102),Z7599,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5550 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6568,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u112 112),Z7026,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z969,Z5068,Z7696,Z969⟩,⟨Z1831,(R Z5723 u102 102),Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R Z6733 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R Z7134 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7165 u108 108) u118 118),(R u1 Z18 1)⟩,⟨Z990,(R Z5114 u90 90),(R (R Z7730 u116 116) u118 118),Z990⟩,⟨Z1894,Z5765,Z1894,Z1894⟩,⟨(R u63 Z2824 63),(R (R Z6755 u68 68) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3864,(R Z7257 u82 82),(R Z272 u22 22)⟩,⟨Z1290,Z5245,(R Z7816 u116 116),Z1290⟩,⟨(R u48 (R u8 Z2045 8) 48),(R Z6028 u68 68),(R u48 (R u8 Z2045 8) 48),(R u48 (R u8 Z2045 8) 48)⟩,⟨(R u63 Z3025 63),(R Z6849 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4364,Z7422,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1468,Z5461,Z1468,Z1468⟩,⟨Z2300,(R Z6284 u116 116),Z2300,Z2300⟩,⟨Z3219,Z6972,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z745 79),Z4577,Z7622,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5605,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6628,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7047 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R (R Z7186 u82 82) u118 118),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),Z5147,(R Z7749 u108 108),(R u86 Z1058 86)⟩,⟨Z1931,(R Z5802 u102 102),Z1931,Z1931⟩,⟨(R u24 Z2872 24),(R Z6778 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4122,(R (R Z7275 u82 82) u116 116),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1306,Z5267,(R Z7837 u116 116),Z1306⟩,⟨(R Z2105 u42 42),Z6140,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3083,(R Z6868 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z620 15),(R Z4415 u90 90),Z7478,(R u15 Z620 15)⟩,⟨Z1500,Z5486,Z1500,Z1500⟩,⟨Z2348,(R Z6438 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z6996 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4620 u102 102),(R Z7647 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,Z5658,Z1773,Z1773⟩,⟨(R u49 Z2598 49),(R Z6686 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7099,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7221 u82 82),(R u1 Z92 1)⟩,⟨Z1171,Z5185,(R Z7773 u116 116),Z1171⟩,⟨Z1950,Z5861,Z1950,Z1950⟩,⟨(R u49 Z2932 49),(R Z6814 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4204,Z7331,(R u65 Z434 65)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨(R u106 Z2172 106),(R Z6192 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6890,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z677,Z4476,Z7577,Z677⟩,⟨Z1536,(R Z5530 u90 90),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6538,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7013 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z948,Z4724,(R (R Z7679 u108 108) u116 116),Z948⟩,⟨Z1819,Z5706,Z1819,Z1819⟩,⟨Z2668,(R Z6719 u68 68),Z2668,Z2668⟩,⟨Z3543,Z7121,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3810,(R Z7241 u82 82),(R u1 Z211 1)⟩,⟨Z1239,(R Z5222 u90 90),(R Z7796 u118 118),Z1239⟩,⟨Z2024,(R Z5990 u68 68),Z2024,Z2024⟩,⟨(R Z2988 u42 42),(R Z6832 u68 68),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z4252,(R Z7374 u116 116),(R Z484 u42 42)⟩,⟨Z1412,(R Z5430 u90 90),Z1412,Z1412⟩,⟨(R Z2210 u47 47),(R (R Z6228 u82 82) u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3177,(R Z6911 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z713,Z4530,Z7604,Z713⟩,⟨(R u24 Z1617 24),(R (R Z5557 u90 90) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2519 49),(R Z6584 u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3322,(R Z7030 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z973,(R Z5088 u90 90),(R Z7707 u108 108),Z973⟩,⟨Z1835,Z5729,Z1835,Z1835⟩,⟨(R u113 Z2744 113),(R Z6738 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R Z7140 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7169,(R u65 Z22 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5127,Z7734,(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z1913,Z5777,Z1913,Z1913⟩,⟨(R u127 Z2840 127),(R (R Z6760 u68 68) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3874,(R (R Z7263 u82 82) u118 118),Z300⟩,⟨Z1294,Z5252,(R Z7820 u116 116),Z1294⟩,⟨(R u8 Z2049 8),Z6080,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u127 Z3045 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4377 u90 90),Z7444,(R u79 Z556 79)⟩,⟨Z1478,Z5467,Z1478,Z1478⟩,⟨(R Z2319 u47 47),Z6292,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3226,Z6976,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4584,(R Z7627 u116 116),(R u79 Z750 79)⟩,⟨(R Z1734 u42 42),Z5615,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2544 49),(R Z6648 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7052 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z7195 u82 82),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5156,(R Z7756 u116 116),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1935,(R Z5809 u102 102),Z1935,Z1935⟩,⟨(R u24 Z2878 24),(R Z6785 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u8 Z366 8),Z4140,(R Z7282 u82 82),(R u8 Z366 8)⟩,⟨Z1310,Z5275,(R (R Z7844 u108 108) u118 118),Z1310⟩,⟨(R u106 Z2112 106),Z6156,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3088,(R (R Z6874 u68 68) u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R Z7483 u116 116),(R u15 Z634 15)⟩,⟨Z1506,Z5498,Z1506,Z1506⟩,⟨Z2356,Z6446,Z2356,Z2356⟩,⟨(R u127 Z3255 127),Z7000,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4644,Z7652,(R Z886 u22 22)⟩,⟨Z1787,Z5669,Z1787,Z1787⟩,⟨(R u49 Z2610 49),(R Z6692 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7103,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R Z7225 u82 82) u118 118),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5192,Z7778,(R Z1180 u88 88)⟩,⟨Z1990,Z5914,Z1990,Z1990⟩,⟨(R u113 Z2946 113),(R Z6818 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R Z7348 u108 108),(R u65 Z446 65)⟩,⟨Z1392,Z5310,Z1392,Z1392⟩,⟨(R u106 Z2182 106),(R Z6200 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3127 63),Z6894,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4496,(R Z7585 u116 116),(R Z692 u16 16)⟩,⟨(R u86 Z1546 86),(R Z5534 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6554,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 Z3273 63),(R Z7017 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z952,Z5058,(R Z7686 u116 116),Z952⟩,⟨Z1823,Z5712,Z1823,Z1823⟩,⟨Z2672,(R Z6723 u68 68),Z2672,Z2672⟩,⟨Z3561,(R Z7126 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3823,(R (R Z7245 u82 82) u116 116),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z5226 u90 90) u102 102),(R Z7801 u118 118),Z1254⟩,⟨Z2029,(R Z5998 u68 68),Z2029,Z2029⟩,⟨Z2992,(R (R Z6836 u68 68) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z496 76),Z4326,(R Z7388 u108 108),(R u76 Z496 76)⟩,⟨Z1427,Z5442,Z1427,Z1427⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨Z3196,(R (R Z6915 u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z717,Z4542,Z7608,Z717⟩,⟨(R Z1653 u88 88),(R Z5579 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2526 113),(R Z6594 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R (R Z7034 u116 116) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z978,(R Z5093 u102 102),Z7711,Z978⟩,⟨Z1843,Z5741,Z1843,Z1843⟩,⟨Z2761,(R Z6742 u68 68),Z2761,Z2761⟩,⟨Z3614,Z7144,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7151,(R u1 Z5 1)⟩,⟨(R u24 Z983 24),(R Z5103 u90 90),(R Z7723 u108 108),(R u24 Z983 24)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5751,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2776 u22 22),(R Z6747 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z7250 u82 82),(R u65 Z238 65)⟩,⟨Z1274,(R Z5233 u90 90),(R Z7808 u108 108),Z1274⟩,⟨(R u8 Z2037 8),(R (R Z6012 u68 68) u108 108),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u106 Z3005 106),(R Z6841 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4348,Z7394,(R u15 Z525 15)⟩,⟨Z1438,Z5452,Z1438,Z1438⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z3201,Z6961,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),Z4550,(R Z7613 u108 108),(R u15 Z731 15)⟩,⟨Z1659,(R Z5589 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6608,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z7040 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7177 u82 82),(R u65 Z28 65)⟩,⟨(R Z1045 u22 22),Z5137,Z7741,(R Z1045 u22 22)⟩,⟨Z1923,Z5787,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6767 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7268 u82 82),(R u15 Z320 15)⟩,⟨Z1299,Z5258,(R Z7827 u116 116),Z1299⟩,⟨(R (R Z2079 u72 72) u102 102),Z6100,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3057 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z4388 u90 90) u102 102),Z7460,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1490,(R Z5473 u102 102),Z1490,Z1490⟩,⟨Z2338,Z6346,Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z6989 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4599 u102 102),(R Z7632 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u106 Z1753 106),Z5629,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2549 49),(R Z6668 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7075,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R Z7201 u82 82),(R u65 Z66 65)⟩,⟨Z1129,(R Z5163 u102 102),(R (R Z7761 u108 108) u118 118),Z1129⟩,⟨Z1940,Z5823,Z1940,Z1940⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6792 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z4168,(R (R Z7287 u82 82) u116 116),(R u1 Z408 1)⟩,⟨Z1363,(R Z5282 u102 102),(R (R Z7849 u116 116) u118 118),Z1363⟩,⟨Z2128,(R Z6170 u82 82),Z2128,Z2128⟩,⟨Z3096,(R (R Z6879 u68 68) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),Z4452,Z7568,(R u79 Z656 79)⟩,⟨Z1516,(R Z5510 u90 90),Z1516,Z1516⟩,⟨Z2368,Z6500,Z2368,Z2368⟩,⟨(R u127 Z3261 127),(R Z7006 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z922,Z4692,(R Z7665 u118 118),Z922⟩,⟨Z1800,(R Z5677 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2636 113),(R Z6706 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z7113 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3773,(R (R Z7233 u82 82) u108 108),(R u8 Z148 8)⟩,⟨(R u24 (R u8 Z1192 8) 24),(R Z5213 u102 102),(R (R Z7788 u108 108) u116 116),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2006,(R (R Z5964 u68 68) u82 82),Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R Z6825 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4232,(R Z7357 u108 108),Z455⟩,⟨Z1398,(R Z5420 u90 90),Z1398,Z1398⟩,⟨(R u106 Z2187 106),(R (R Z6214 u82 82) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3153 127),Z6900,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,Z4513,(R Z7594 u116 116),Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5541 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6562 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7023,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z965,Z5063,Z7693,Z965⟩,⟨Z1828,(R Z5719 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z6730 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,Z7131,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R Z7160 u116 116),(R u1 Z10 1)⟩,⟨(R u24 Z987 24),(R Z5110 u90 90),(R Z7727 u116 116),(R u24 Z987 24)⟩,⟨Z1873,(R Z5758 u102 102),Z1873,Z1873⟩,⟨Z2806,(R (R Z6752 u68 68) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z256,Z3860,(R (R Z7254 u82 82) u116 116),Z256⟩,⟨(R Z1286 u90 90),(R Z5238 u102 102),(R Z7812 u116 116),(R Z1286 u90 90)⟩,⟨(R u48 Z2041 48),(R (R Z6020 u68 68) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u63 Z3019 63),(R (R Z6846 u68 68) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4359,Z7415,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,Z5456,Z1447,Z1447⟩,⟨(R u48 Z2259 48),Z6278,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3213,(R Z6968 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z742 79),Z4560,(R Z7618 u108 108),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5600,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6620 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7044 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R (R Z7183 u82 82) u108 108),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),Z5143,(R Z7745 u116 116),(R u86 Z1052 86)⟩,⟨Z1928,(R Z5793 u102 102),Z1928,Z1928⟩,⟨Z2860,(R Z6775 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3884,(R Z7272 u82 82),(R u79 Z344 79)⟩,⟨Z1303,Z5263,(R Z7831 u116 116),Z1303⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z3068,(R Z6865 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4411 u90 90),(R Z7471 u116 116),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1496,(R Z5479 u102 102),Z1496,Z1496⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z6993,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4612 u102 102),Z7644,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,Z5651,Z1770,Z1770⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z6678 u108 108) u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3465,Z7096,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7218 u82 82),Z88⟩,⟨Z1155,Z5170,(R Z7767 u116 116),Z1155⟩,⟨Z1944,Z5855,Z1944,Z1944⟩,⟨(R u49 Z2917 49),(R Z6811 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4194,(R (R Z7291 u82 82) u116 116),(R u1 Z421 1)⟩,⟨Z1370,Z5290,Z1370,Z1370⟩,⟨(R u106 Z2169 106),(R Z6182 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3120 u108 108),(R (R Z6883 u68 68) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4468,Z7572,(R u79 Z660 79)⟩,⟨Z1530,(R Z5522 u90 90),Z1530,Z1530⟩,⟨(R u106 Z2393 106),Z6532,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3266 63),Z7010,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z939,Z4708,Z7672,Z939⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨Z2665,(R Z6713 u68 68),Z2665,Z2665⟩,⟨Z3524,Z7118,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3797,(R Z7238 u82 82),(R u1 Z200 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5219,Z7793,(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2015,(R Z5978 u68 68),Z2015,Z2015⟩,⟨Z2978,(R Z6829 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4246,Z7366,(R (R Z481 u12 12) u42 42)⟩,⟨Z1405,(R Z5425 u90 90),Z1405,Z1405⟩,⟨Z2193,(R (R Z6222 u82 82) u116 116),Z2193,Z2193⟩,⟨(R u127 Z3164 127),(R Z6908 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,(R Z4520 u102 102),(R Z7600 u108 108),Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5553 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6572,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7027 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z970,Z5070,(R Z7702 u116 116),Z970⟩,⟨Z1832,(R Z5724 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2738 113),(R Z6735 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R Z7135 u118 118),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7166 u108 108),(R u65 Z19 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5116,(R Z7731 u116 116),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1896,Z5766,Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R (R Z6756 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3866,(R Z7258 u82 82),(R u86 Z281 86)⟩,⟨Z1291,Z5247,(R Z7817 u118 118),Z1291⟩,⟨(R u8 Z2046 8),Z6062,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u63 Z3035 63),(R Z6850 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4366,Z7425,(R u79 Z550 79)⟩,⟨Z1469,Z5462,Z1469,Z1469⟩,⟨Z2303,(R Z6286 u118 118),Z2303,Z2303⟩,⟨Z3222,Z6973,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4579,(R Z7623 u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5606,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R Z6636 u108 108),Z2541,Z2541⟩,⟨Z3412,(R (R Z7048 u82 82) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z7187 u82 82),(R u1 Z38 1)⟩,⟨Z1063,Z5151,Z7750,Z1063⟩,⟨Z1932,(R Z5805 u102 102),Z1932,Z1932⟩,⟨(R u24 Z2874 24),(R Z6780 u68 68),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4124,(R (R Z7276 u82 82) u118 118),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1307,(R Z5268 u102 102),(R (R Z7840 u116 116) u118 118),Z1307⟩,⟨(R Z2107 u42 42),Z6148,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,(R (R Z6869 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),(R Z4420 u90 90),(R Z7479 u108 108),(R u15 Z621 15)⟩,⟨Z1501,Z5487,Z1501,Z1501⟩,⟨(R u48 Z2350 48),(R Z6440 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3252 127),Z6997,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4628,Z7648,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1784,Z5660,Z1784,Z1784⟩,⟨(R u49 Z2607 49),(R Z6688 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3491,Z7100,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7222 u82 82) u108 108),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),Z5186,(R Z7774 u118 118),(R Z1176 u88 88)⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨Z2935,(R (R Z6815 u68 68) u116 116),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R Z7338 u108 108),(R u65 Z437 65)⟩,⟨Z1388,Z5304,Z1388,Z1388⟩,⟨(R u106 Z2179 106),(R Z6194 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,Z6891,Z3124,Z3124⟩⟩,⟨⟨Z688,(R Z4480 u102 102),Z7578,Z688⟩,⟨(R u86 Z1540 86),(R Z5531 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6540,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7014 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z949,Z4726,(R (R Z7680 u108 108) u118 118),Z949⟩,⟨Z1820,(R Z5708 u102 102),Z1820,Z1820⟩,⟨Z2669,(R Z6720 u68 68),Z2669,Z2669⟩,⟨Z3546,(R Z7123 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3811,(R Z7242 u82 82),(R u1 Z213 1)⟩,⟨Z1242,(R Z5223 u90 90),(R Z7798 u108 108),Z1242⟩,⟨Z2025,(R Z5992 u68 68),Z2025,Z2025⟩,⟨(R Z2989 u42 42),(R Z6833 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4314 u90 90),(R Z7378 u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1415 u12 12),Z5432,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2212 u47 47),(R Z6230 u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3182,(R (R Z6912 u82 82) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z714,Z4532,Z7605,Z714⟩,⟨(R Z1629 u16 16),(R (R Z5558 u90 90) u102 102),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2522 49),Z6588,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,(R Z7031 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z974,Z5090,Z7708,Z974⟩,⟨Z1836,Z5730,Z1836,Z1836⟩,⟨(R u113 Z2745 113),(R Z6739 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7141,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R (R Z7170 u116 116) u118 118),(R u65 Z23 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5128,(R Z7736 u108 108),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z5778,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3875,(R Z7264 u82 82),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1295,Z5253,(R Z7823 u108 108),Z1295⟩,⟨(R u48 (R u8 Z2050 8) 48),(R Z6084 u108 108),(R u48 (R u8 Z2050 8) 48),(R u48 (R u8 Z2050 8) 48)⟩,⟨(R u127 Z3049 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4378 u90 90),(R Z7448 u108 108),(R u79 Z557 79)⟩,⟨Z1479,Z5468,Z1479,Z1479⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨(R Z3227 u118 118),(R Z6977 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4588,(R Z7628 u118 118),(R u79 Z751 79)⟩,⟨Z1735,(R Z5620 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2545 49),(R Z6656 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7063 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z7196 u82 82),(R u1 Z42 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5157 u102 102),(R Z7757 u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z1936,(R Z5810 u102 102),Z1936,Z1936⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6787 u68 68),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4148,(R (R Z7283 u82 82) u108 108),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1311,Z5276,(R Z7845 u108 108),Z1311⟩,⟨(R u106 Z2113 106),(R Z6158 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3091,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4427,(R Z7484 u118 118),(R u79 Z645 79)⟩,⟨Z1507,Z5500,Z1507,Z1507⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7001,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4648,(R Z7655 u108 108),(R Z887 u22 22)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R Z6696 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z7104 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7226 u82 82),(R u65 Z128 65)⟩,⟨Z1181,(R Z5208 u90 90),(R Z7779 u116 116),Z1181⟩,⟨(R Z1998 u47 47),(R Z5942 u116 116),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2947 113),(R Z6819 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4214,Z7349,(R u65 Z447 65)⟩,⟨Z1393,Z5311,Z1393,Z1393⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6202 u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3128 63),Z6895,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z693 u16 16),Z4502,(R Z7586 u118 118),(R Z693 u16 16)⟩,⟨(R Z1549 u90 90),(R Z5536 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u48 (R (R Z2476 u16 16) u47 47) 48),Z6556,(R u48 (R (R Z2476 u16 16) u47 47) 48),(R u48 (R (R Z2476 u16 16) u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7018,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z960,(R Z5059 u90 90),(R Z7687 u118 118),Z960⟩,⟨Z1824,Z5714,Z1824,Z1824⟩,⟨Z2673,(R Z6724 u68 68),Z2673,Z2673⟩,⟨Z3563,Z7127,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,(R (R Z7246 u82 82) u118 118),(R u65 Z227 65)⟩,⟨Z1259,(R Z5227 u90 90),Z7802,Z1259⟩,⟨Z2030,(R Z6000 u68 68),Z2030,Z2030⟩,⟨(R u106 Z2994 106),(R (R Z6837 u68 68) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4328,(R (R Z7389 u108 108) u116 116),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u76 Z1428 76),Z5443,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2236 u108 108),Z6246,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,(R Z6916 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z718,Z4544,(R Z7609 u116 116),Z718⟩,⟨(R Z1654 u88 88),(R Z5580 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2527 113),(R Z6596 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7035 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z979,Z5096,Z7714,Z979⟩,⟨Z1845,Z5742,Z1845,Z1845⟩,⟨Z2765,(R (R Z6743 u68 68) u108 108),Z2765,Z2765⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7154,(R u1 Z6 1)⟩,⟨Z984,(R Z5104 u90 90),(R (R Z7724 u108 108) u116 116),Z984⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5752,(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R Z2777 u22 22),(R (R Z6748 u68 68) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R Z7251 u82 82),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R Z5234 u90 90),(R (R Z7809 u108 108) u116 116),(R Z1282 u90 90)⟩,⟨(R u48 Z2038 48),(R Z6014 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u106 Z3008 106),(R (R Z6843 u68 68) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4350,(R (R Z7395 u116 116) u118 118),(R u15 Z529 15)⟩,⟨(R u76 Z1439 76),Z5453,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2247 48),Z6260,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,Z6962,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),Z4551,Z7614,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5595,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6612 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z7041 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R Z7178 u82 82),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),Z5138,Z7742,(R Z1046 u22 22)⟩,⟨Z1925,Z5788,Z1925,Z1925⟩,⟨(R u127 Z2852 127),(R Z6768 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R (R Z7269 u82 82) u116 116),(R u79 Z340 79)⟩,⟨Z1300,(R Z5259 u102 102),(R Z7828 u118 118),Z1300⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6102 u82 82),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z3061 127),(R (R Z6861 u68 68) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4392 u90 90),(R Z7463 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1491,(R Z5475 u102 102),Z1491,Z1491⟩,⟨Z2339,Z6410,Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z6990 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4600 u102 102),(R Z7640 u116 116),(R u79 Z787 79)⟩,⟨(R u106 Z1758 106),Z5640,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2550 49),Z6670,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7076,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7215 u82 82),(R u65 Z68 65)⟩,⟨(R u24 Z1130 24),(R Z5164 u102 102),(R Z7763 u116 116),(R u24 Z1130 24)⟩,⟨Z1941,Z5826,Z1941,Z1941⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6808 u68 68),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R (R Z7288 u82 82) u118 118),(R u1 Z411 1)⟩,⟨Z1364,(R Z5283 u102 102),(R Z7850 u116 116),Z1364⟩,⟨Z2135,(R Z6172 u82 82),Z2135,Z2135⟩,⟨Z3101,(R Z6880 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),Z4458,Z7569,(R u79 Z657 79)⟩,⟨Z1519,(R Z5511 u90 90),Z1519,Z1519⟩,⟨(R u106 Z2380 106),Z6512,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3263 127),(R Z7007 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z927,Z4698,(R Z7668 u108 108),Z927⟩,⟨Z1812,(R Z5678 u102 102),Z1812,Z1812⟩,⟨(R Z2645 u116 116),(R Z6708 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3517,(R Z7115 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3774,(R (R Z7235 u82 82) u116 116),(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1199 8) 24),Z5214,(R (R Z7789 u108 108) u118 118),(R u24 (R u8 Z1199 8) 24)⟩,⟨Z2007,(R Z5966 u68 68),Z2007,Z2007⟩,⟨Z2961,(R (R Z6826 u68 68) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z459,Z4236,Z7358,Z459⟩,⟨Z1399,(R Z5421 u90 90),Z1399,Z1399⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6216 u82 82) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3154 127),(R Z6904 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4515,(R Z7595 u118 118),Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5545 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6564 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),(R Z7024 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z966,(R Z5064 u102 102),(R Z7694 u116 116),Z966⟩,⟨Z1829,(R Z5720 u102 102),Z1829,Z1829⟩,⟨(R u49 Z2707 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z7132 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7163 u108 108),(R u1 Z12 1)⟩,⟨(R u24 Z988 24),(R Z5112 u90 90),(R Z7728 u118 118),(R u24 Z988 24)⟩,⟨Z1880,(R Z5759 u102 102),Z1880,Z1880⟩,⟨(R u63 Z2814 63),(R (R Z6753 u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u8 Z258 8),Z3861,(R (R Z7255 u82 82) u118 118),(R u8 Z258 8)⟩,⟨Z1287,Z5241,(R Z7813 u118 118),Z1287⟩,⟨(R u8 Z2043 8),(R (R Z6022 u68 68) u118 118),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z3023 63),(R Z6847 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4360,Z7416,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1465,Z5458,Z1465,Z1465⟩,⟨(R (R Z2266 u12 12) u42 42),Z6280,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3215,(R Z6969 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4568,Z7619,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5602,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6622 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7045 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7184 u82 82),Z35⟩,⟨(R u86 Z1053 86),Z5145,(R Z7746 u118 118),(R u86 Z1053 86)⟩,⟨Z1929,(R Z5794 u102 102),Z1929,Z1929⟩,⟨(R u24 Z2863 24),(R (R Z6776 u68 68) u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R (R Z7273 u82 82) u108 108),(R u79 Z346 79)⟩,⟨Z1304,Z5265,(R Z7832 u118 118),Z1304⟩,⟨Z2096,Z6128,Z2096,Z2096⟩,⟨Z3071,(R (R Z6866 u68 68) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4412 u90 90),Z7473,Z618⟩,⟨Z1497,(R Z5480 u102 102),Z1497,Z1497⟩,⟨Z2345,(R Z6430 u108 108),Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z6994,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u102 102),Z7645,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1771,Z5653,Z1771,Z1771⟩,⟨Z2594,(R (R Z6680 u108 108) u116 116),Z2594,Z2594⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7219 u82 82),(R u1 Z90 1)⟩,⟨Z1167,Z5178,(R Z7768 u118 118),Z1167⟩,⟨Z1946,Z5856,Z1946,Z1946⟩,⟨(R u49 Z2920 49),(R Z6812 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4198 u90 90),(R (R Z7292 u82 82) u118 118),(R u1 Z424 1)⟩,⟨Z1371,Z5300,Z1371,Z1371⟩,⟨(R u106 Z2170 106),(R Z6184 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6884 u82 82),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z669,Z4470,(R Z7575 u116 116),Z669⟩,⟨(R u86 Z1534 86),(R (R Z5523 u90 90) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6534,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7011 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z940,Z4721,(R Z7673 u108 108),Z940⟩,⟨Z1817,Z5700,Z1817,Z1817⟩,⟨Z2666,(R (R Z6714 u68 68) u82 82),Z2666,Z2666⟩,⟨Z3525,Z7119,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,(R Z7239 u82 82),(R u1 Z201 1)⟩,⟨Z1235,Z5220,(R (R Z7794 u116 116) u118 118),Z1235⟩,⟨Z2019,(R Z5980 u68 68),Z2019,Z2019⟩,⟨Z2980,(R Z6830 u68 68),Z2980,Z2980⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4248,(R Z7367 u116 116),(R (R Z482 u12 12) u42 42)⟩,⟨Z1407,(R Z5428 u90 90),Z1407,Z1407⟩,⟨Z2197,(R (R Z6224 u82 82) u116 116),Z2197,Z2197⟩,⟨(R u127 Z3165 127),(R Z6909 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4522,Z7601,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5554 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2516 49),Z6578,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,(R (R Z7028 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z971 24),Z5071,Z7704,(R u24 Z971 24)⟩,⟨Z1833,Z5726,Z1833,Z1833⟩,⟨(R u113 Z2739 113),(R Z6736 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z7136,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7167 u116 116),(R u65 Z20 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5118 u102 102),(R Z7732 u118 118),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1897,Z5774,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R (R Z6757 u68 68) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3868,(R (R Z7260 u82 82) u108 108),(R u86 Z290 86)⟩,⟨Z1292,Z5248,(R Z7818 u108 108),Z1292⟩,⟨(R u48 Z2047 48),Z6064,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u63 Z3036 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4372 u90 90),Z7428,(R u79 Z551 79)⟩,⟨Z1470,Z5463,Z1470,Z1470⟩,⟨Z2304,(R Z6288 u118 118),Z2304,Z2304⟩,⟨(R Z3224 u118 118),Z6974,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4580,(R (R Z7624 u108 108) u116 116),(R u79 Z747 79)⟩,⟨Z1712,Z5607,Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6640,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3415,(R (R Z7050 u82 82) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R Z7193 u82 82),(R u1 Z39 1)⟩,⟨Z1075,Z5154,(R Z7751 u116 116),Z1075⟩,⟨Z1933,(R Z5806 u102 102),Z1933,Z1933⟩,⟨(R u24 Z2875 24),(R Z6783 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u8 Z360 8),Z4130,(R Z7277 u82 82),(R u8 Z360 8)⟩,⟨Z1308,Z5271,(R Z7841 u116 116),Z1308⟩,⟨(R Z2108 u42 42),(R Z6152 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R (R Z6871 u68 68) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R (R Z7480 u108 108) u116 116),(R u15 Z622 15)⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨(R u48 Z2351 48),(R Z6444 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3253 127),(R Z6998 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4638,(R Z7649 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1785,Z5662,Z1785,Z1785⟩,⟨(R u49 Z2608 49),(R Z6689 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,Z7101,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z113,Z3762,(R Z7223 u82 82),Z113⟩,⟨(R Z1177 u88 88),Z5190,Z7775,(R Z1177 u88 88)⟩,⟨Z1978,Z5872,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R (R Z6816 u68 68) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R Z7340 u116 116),(R u65 Z440 65)⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨(R u106 Z2180 106),(R Z6196 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3125 63),Z6892,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,Z4484,Z7581,Z689⟩,⟨(R u86 Z1541 86),(R Z5532 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u48 Z2465 48),Z6548,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3271 63),Z7015,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z950,Z4728,(R Z7681 u108 108),Z950⟩,⟨Z1821,Z5709,Z1821,Z1821⟩,⟨Z2670,(R Z6721 u68 68),Z2670,Z2670⟩,⟨Z3547,Z7124,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3813,(R (R Z7243 u82 82) u108 108),(R u65 Z221 65)⟩,⟨Z1248,(R Z5224 u90 90),Z7799,Z1248⟩,⟨Z2027,(R Z5994 u68 68),Z2027,Z2027⟩,⟨(R Z2990 u42 42),(R (R Z6834 u68 68) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u76 Z486 76),Z4318,(R Z7380 u116 116),(R u76 Z486 76)⟩,⟨Z1425,Z5440,Z1425,Z1425⟩,⟨(R Z2214 u47 47),(R Z6232 u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3194,(R Z6913 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z715,Z4534,Z7606,Z715⟩,⟨Z1644,(R Z5563 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2524 49),(R Z6590 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7032 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u24 Z976 24),Z5091,(R Z7709 u116 116),(R u24 Z976 24)⟩,⟨Z1837,Z5731,Z1837,Z1837⟩,⟨(R Z2750 u118 118),(R Z6740 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3596,(R Z7142 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7171 u116 116),(R u65 Z24 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5129 u102 102),(R Z7738 u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z1919 u102 102),Z5780,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3877,(R Z7265 u82 82),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1296,Z5255,(R (R Z7824 u108 108) u116 116),Z1296⟩,⟨Z2062,(R Z6090 u116 116),Z2062,Z2062⟩,⟨(R u127 Z3050 127),(R Z6855 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4379 u90 90),Z7449,(R u76 Z594 76)⟩,⟨Z1480,Z5470,Z1480,Z1480⟩,⟨Z2327,Z6314,Z2327,Z2327⟩,⟨(R Z3228 u118 118),(R Z6980 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4590 u102 102),Z7629,(R u79 Z752 79)⟩,⟨(R Z1736 u42 42),(R Z5622 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2546 49),Z6660,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R (R Z7197 u82 82) u108 108),(R u1 Z43 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5159 u102 102),Z7758,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z1937,(R Z5814 u102 102),Z1937,Z1937⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6788 u68 68) u108 108),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4152,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1341,(R Z5277 u102 102),(R (R (R Z7846 u108 108) u116 116) u118 118),Z1341⟩,⟨(R u106 Z2115 106),(R Z6160 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3092,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4432,(R (R Z7486 u116 116) u118 118),(R u79 Z646 79)⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨(R u48 Z2362 48),(R Z6473 u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3258 127),Z7002,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z888,Z4676,Z7661,Z888⟩,⟨Z1789,Z5671,Z1789,Z1789⟩,⟨(R u113 Z2633 113),Z6700,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R Z7105 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7227 u82 82),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1188 8) 24),Z5210,(R Z7782 u108 108),(R u24 (R u8 Z1188 8) 24)⟩,⟨(R Z2001 u47 47),(R Z5957 u68 68),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2952 113),(R Z6821 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4216,(R Z7350 u116 116),(R u65 Z449 65)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6204 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3140 63),Z6897,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4504,Z7587,(R Z694 u16 16)⟩,⟨Z1553,(R Z5537 u90 90),Z1553,Z1553⟩,⟨(R u48 (R (R Z2477 u16 16) u47 47) 48),(R Z6557 u116 116),(R u48 (R (R Z2477 u16 16) u47 47) 48),(R u48 (R (R Z2477 u16 16) u47 47) 48)⟩,⟨(R u127 Z3291 127),(R Z7019 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z961,Z5060,Z7689,Z961⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨Z2700,(R (R Z6726 u68 68) u108 108),Z2700,Z2700⟩,⟨Z3564,Z7128,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3837,(R Z7247 u82 82),(R u65 Z232 65)⟩,⟨Z1260,(R Z5229 u90 90),(R Z7805 u116 116),Z1260⟩,⟨(R u48 Z2032 48),(R Z6006 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u106 Z2997 106),(R Z6838 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4332,(R (R Z7390 u108 108) u118 118),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1429,Z5444,Z1429,Z1429⟩,⟨(R Z2237 u108 108),Z6250,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3198,Z6925,Z3198,Z3198⟩⟩,⟨⟨Z719,Z4546,(R Z7610 u118 118),Z719⟩,⟨Z1655,(R Z5584 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2528 113),Z6598,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z7036 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z980,Z5099,(R Z7715 u116 116),Z980⟩,⟨(R (R Z1865 u108 108) u116 116),Z5744,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2767,(R Z6744 u68 68),Z2767,Z2767⟩,⟨Z3616,Z7148,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31723 ok31723)

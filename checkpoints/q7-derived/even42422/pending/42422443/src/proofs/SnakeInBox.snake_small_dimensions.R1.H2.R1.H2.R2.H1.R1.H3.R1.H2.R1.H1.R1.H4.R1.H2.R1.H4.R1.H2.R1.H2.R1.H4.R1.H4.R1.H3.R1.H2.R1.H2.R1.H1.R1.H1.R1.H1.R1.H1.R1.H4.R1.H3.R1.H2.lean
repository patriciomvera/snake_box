import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s19864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 7822239238048180518958) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972369477) (lf 101166478721066) (lf 48933972369477) (lf 48933972369477)) (lf 113643491687329514818043960)) (node (node (lf 11275411588) (lf 107215269593152) (lf 11275411588) (lf 11275411588)) (node (lf 92487031319406406267060242) (lf 963875880890449984) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 137453652033738) (lf 14496268376) (lf 137453652033738) (lf 137453652033738)) (lf 2105597)) (node (node (lf 1220629) (lf 954858784151683088) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 778332) (lf 33539064487979) (lf 33539064487979)) (lf 15638257863) (lf 3506487)) (node (node (lf 85837127663781805736280084) (lf 639000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 93467883945996) (lf 614467) (lf 614467)) (lf 70926084186217) (lf 3309929))) (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 127555698237576) (lf 116559910174766) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045589) (lf 16375513136) (lf 64327672045589) (lf 64327672045589)) (lf 16846250203)) (node (node (lf 13624369291) (lf 1597560) (lf 13624369291) (lf 13624369291)) (node (lf 7852236857) (lf 138552827412566) (lf 7852236857) (lf 7852236857)) (node (lf 1777825) (lf 945857082320945200) (lf 1777825) (lf 1777825)) (lf 3293449)) (node (node (lf 116558702747780) (lf 1135009369000722448) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150620029098) (lf 1062952873400983612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638249700) (lf 3227973)) (node (node (lf 221199) (lf 7822203199355556839452) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 93468420816916) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 3252619))) (node (node (node (lf 10000375941) (lf 107214061289518) (lf 10000375941) (lf 10000375941)) (node (lf 12617859212) (lf 116560447045686) (lf 12617859212) (lf 12617859212)) (node (lf 1098997070629994644) (lf 118759604551736) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 141304224719085)) (node (node (lf 5301739535) (lf 138551552344176) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 909801897895477256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 945863680062013508) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 48929945329673) (lf 1135023662652096528) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557187741) (lf 1044950569250971730) (lf 106115557187741) (lf 106115557187741)) (lf 16040943787) (lf 3408207)) (node (node (lf 2214830097) (lf 10469900316) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 801722100888240148) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8389566549) (lf 3383707))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 12483231802) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108004270018969750) (lf 134153572876356) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 115457138689183988937637950)) (node (node (lf 1204243) (lf 864776894657298448) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 972858889748545556) (lf 66524279136281) (lf 66524279136281)) (lf 15906709733) (lf 3227943)) (node (node (lf 10537361555) (lf 864786790262095896) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 107761266884616) (lf 1581121) (lf 1581121)) (lf 16980484325) (lf 3391835)) (node (node (lf 88858040197222780681601030) (lf 11274928168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 63228026183699) (lf 9002983966861419020308) (lf 63228026183699) (lf 63228026183699)) (lf 7986798647) (lf 105564055535632)))) (node (node (node (node (lf 155655) (lf 117660831105048) (lf 155655) (lf 155655)) (node (lf 31339370061833) (lf 819750797746552878) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 134151828045866) (lf 64327672045651) (lf 64327672045651)) (lf 8389615731)) (node (node (lf 2885787659) (lf 14227767331) (lf 2885787659) (lf 2885787659)) (node (lf 837769598262853778) (lf 14362001486) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126020317460381850) (lf 15838576732) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3187075)) (node (node (lf 46731190542357) (lf 1135002771930857488) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 882796792805621798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577781959) (lf 3440955)) (node (node (lf 88521223348365) (lf 983064) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 103363488743436) (lf 1663171) (lf 1663171)) (lf 13577380161132323209264) (lf 3309933))) (node (node (node (lf 1597587) (lf 954870333855924252) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 11677925422) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307530389) (lf 108863597101106) (lf 119311307530389) (lf 119311307530389)) (lf 2072701)) (node (node (lf 15944059559947) (lf 16913031292) (lf 15944059559947) (lf 15944059559947)) (node (lf 1387172460931514418) (lf 983152) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 876645) (lf 1062950674377408560) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 3691192343) (lf 105560632983568) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 107758515617860) (lf 1548349) (lf 1548349)) (lf 15638249640) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 100066027552796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 103364025614356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315731) (lf 3449251))) (node (node (node (lf 1105927) (lf 95665565229102) (lf 1105927) (lf 1105927)) (node (lf 129754989936780) (lf 138550679928886) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426780905495) (lf 134152767569976) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609606975676)) (node (node (lf 11745222795) (lf 95660598820880) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1062924286098661384) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 9002984000946279481426) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 84628054252200188107210772) (lf 138546787516432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980123837) (lf 127550328922204) (lf 16980123837) (lf 16980123837)) (lf 9224444023324234301610) (lf 3162451)) (node (node (lf 4362346513) (lf 1134992876326748188) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 945837291111579668) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1135041812513980628) (lf 3506559))) (node (node (node (lf 1122313) (lf 102265521111098) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 954865383637680186) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106603545) (lf 13288308806) (lf 48934106603545) (lf 48934106603545)) (lf 2056439)) (node (node (lf 5570453523) (lf 85769960259600) (lf 5570453523) (lf 5570453523)) (node (lf 3825541145) (lf 11140849702) (lf 3825541145) (lf 3825541145)) (lf 16443547845) (lf 3309867)) (node (node (lf 12550627475) (lf 1135002771930857496) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288176160) (lf 127552476479496) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7584211051) (lf 3277149)) (node (node (lf 96218610196615) (lf 11275206696) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 103365233573926) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247) (lf 117658683621392)))) (node (node (node (node (lf 1106053) (lf 10939727896) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 9297996778346138517550) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 13153894448) (lf 64327135158293) (lf 64327135158293)) (lf 8255332411)) (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 16912449614) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 134156257230956) (lf 68725718556701) (lf 68725718556701)) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 954863182198259728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393267) (lf 1062940778773078054) (lf 138001394393267) (lf 138001394393267)) (lf 1908841) (lf 3408193)) (node (node (lf 720662262378037388) (lf 8053981208) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459212463387459588) (lf 115458116829196) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7852679219) (lf 3457393))) (node (node (node (lf 1409359877) (lf 1135014318951071772) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 963865985285799982) (lf 15772016811) (lf 15772016811)) (node (lf 134704738771141) (lf 127555295051826) (lf 134704738771141) (lf 134704738771141)) (lf 68727329235005)) (node (node (lf 1206980094170578948) (lf 963886881576763476) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1499191) (lf 116556286296142) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 107758314094640) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 12282159251) (lf 14227767312) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 108858027245638) (lf 4094124061) (lf 4094124061)) (lf 7315742795) (lf 3293511)) (node (node (lf 1564833) (lf 837755300651417628) (lf 1564833) (lf 1564833)) (node (lf 126457193447558) (lf 115458653700116) (lf 126457193447558) (lf 126457193447558)) (lf 2007157) (lf 3219847))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 100063612108854) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415315) (lf 12617220156) (lf 135804250415315) (lf 135804250415315)) (lf 1056891)) (node (node (lf 26939175854093) (lf 196624) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 1062926485121916940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990819) (lf 3522845)) (node (node (lf 1269787) (lf 10469212184) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 81372987424776) (lf 532543) (lf 532543)) (lf 13429788193594314408036) (lf 3293523)) (node (node (lf 1335331) (lf 783718702192640040) (lf 1335331) (lf 1335331)) (node (lf 13624713357) (lf 7748515297854340235284) (lf 13624713357) (lf 13624713357)) (lf 1135041812513980628) (lf 1335363))) (node (node (node (lf 9740061023700435124228) (lf 12885426211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416572945) (lf 12885540928) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564384981) (lf 118760812511306) (lf 14564384981) (lf 14564384981)) (lf 1958079)) (node (node (lf 12013707411) (lf 11274616848) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 12348547128) (lf 66524816023577) (lf 66524816023577)) (lf 7986815079) (lf 3522863)) (node (node (lf 14698373275) (lf 100063611633688) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 972852292208689160) (lf 869299194305118368) (lf 869299194305118368)) (lf 7449960527) (lf 3162467)) (node (node (lf 100617059360903) (lf 954855487496159272) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361361107) (lf 115459861659686) (lf 133605361361107) (lf 133605361361107)) (lf 1112522164304265398) (lf 138549404860432)))) (node (node (node (node (lf 1597573) (lf 138551552344088) (lf 1597573) (lf 1597573)) (node (lf 101166412513416) (lf 864786793483468846) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933972254741) (lf 14496235568) (lf 48933972254741) (lf 48933972254741)) (lf 16980599003)) (node (node (lf 13624254603) (lf 917571) (lf 13624254603) (lf 13624254603)) (node (lf 4094058517) (lf 14228062292) (lf 4094058517) (lf 4094058517)) (node (lf 778331) (lf 97862709297200) (lf 778331) (lf 778331)) (lf 3326211)) (node (node (lf 954848892909928580) (lf 1135007169977434128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109995) (lf 6376095792) (lf 138001260109995) (lf 138001260109995)) (lf 66527500738601) (lf 3522881)) (node (node (lf 846764701413179532) (lf 7822176177757792567324) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369674949) (lf 129751768203276) (lf 15369674949) (lf 15369674949)) (lf 7718199347) (lf 3178869))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (node (lf 12684976269) (lf 102266795671606) (lf 12684976269) (lf 12684976269)) (node (lf 1098997070630109380) (lf 107764488110136) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 114852675792889672121417788)) (node (node (lf 1286285) (lf 117660831383638) (lf 1286285) (lf 1286285)) (node (lf 93696104730989123407855654) (lf 138546787582064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 1099005860212703280) (lf 1892581) (lf 1892581)) (lf 3195157)) (node (node (lf 14429905047) (lf 983056) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 111057050501194) (lf 8389140541) (lf 8389140541)) (lf 16040960235) (lf 3260747)) (node (node (lf 1237135) (lf 864776898415689756) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 129752305074196) (lf 50033081278475) (lf 50033081278475)) (lf 8389566579) (lf 3441021))) (node (node (node (lf 10134560903) (lf 107214598438966) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 12482887738) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 115461874925636) (lf 118211661586583) (lf 118211661586583)) (lf 1007727)) (node (node (lf 10035244958226898321416) (lf 138546786795536) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825655833) (lf 882786897200971796) (lf 3825655833) (lf 3825655833)) (lf 7047258181) (lf 3490079)) (node (node (lf 3959644179) (lf 92366493253656) (lf 3959644179) (lf 3959644179)) (node (lf 1581247) (lf 9127198728) (lf 1581247) (lf 1581247)) (lf 1639378441600868452) (lf 3490135)) (node (node (lf 1368227) (lf 7822284270745919422504) (lf 1368227) (lf 1368227)) (node (lf 129755929673868) (lf 7969939277134040809492) (lf 129755929673868) (lf 129755929673868)) (lf 8121147495) (lf 89620666875920))) (node (node (node (lf 9195012228) (lf 105564055650368) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 12885819456) (lf 1466419) (lf 1466419)) (node (lf 67626072694811) (lf 14093615186) (lf 67626072694811) (lf 67626072694811)) (lf 8658067521)) (node (node (lf 12013756563) (lf 1134999473395925008) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 13288333382) (lf 12886417590) (lf 12886417590)) (lf 7986798631) (lf 3424565)) (node (node (lf 51129505521685) (lf 12885426200) (lf 51129505521685) (lf 51129505521685)) (node (lf 1153027620231119008) (lf 1098953083654471688) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 131407344877742) (lf 3309923)) (node (node (lf 8486322021408760414342) (lf 1134999473396514856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 129753513033766) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528306077785) (lf 102265520603160))))) (node (node (node (node (node (lf 90117) (lf 1597464) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 7896026214343152943150) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327403610195) (lf 103365502009386) (lf 64327403610195) (lf 64327403610195)) (lf 113643749955258445145505848)) (node (node (lf 1138699) (lf 1135012670153392192) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 105561170247744) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410617757850) (lf 129756868477016) (lf 120410617757850) (lf 120410617757850)) (lf 17249050817)) (node (node (lf 1677893651) (lf 963865983540641808) (lf 1677893651) (lf 1677893651)) (node (lf 67623924883483) (lf 15570108511) (lf 67623924883483) (lf 67623924883483)) (lf 15638257831) (lf 3522871)) (node (node (lf 85837127663781805736280076) (lf 14227767320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 9395634188) (lf 680003) (lf 680003)) (lf 62129722695729) (lf 3178861))) (node (node (node (lf 1204363) (lf 10469269532) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 101167015591986) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 13624500363) (lf 16912449571) (lf 13624500363) (lf 13624500363)) (node (lf 7852204053) (lf 14630649946) (lf 7852204053) (lf 7852204053)) (node (lf 17248755873) (lf 972878680487821360) (lf 17248755873) (lf 17248755873)) (lf 3326217)) (node (node (lf 1237015) (lf 12885426192) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 909834883244310596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 128108541542568) (lf 3260741)) (node (node (lf 778267) (lf 7895990175650529263644) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 9932505108) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443662515) (lf 3309943))) (node (node (node (lf 13221601413) (lf 954870335063883822) (lf 13221601413) (lf 13221601413)) (node (lf 15839232170) (lf 117659958689846) (lf 15839232170) (lf 15839232170)) (node (lf 1761367) (lf 12348784696) (lf 1761367) (lf 1761367)) (lf 141304224719037)) (node (node (lf 5301723147) (lf 138551552344184) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 972852292678778888) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 9002956971651933814852) (lf 1925351) (lf 1925351)) (lf 3473689)) (node (node (lf 48932092846101) (lf 117655261069328) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 1062964968028889170) (lf 12685107357) (lf 12685107357)) (lf 16846250187) (lf 3457359)) (node (node (lf 4362346525) (lf 10469965852) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 828743699055116308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 112434676557187077582389332) (lf 3408255))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 138550948364346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108003719927611542) (lf 111063962566726) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105595)) (node (node (lf 1812111379) (lf 10469212176) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 81370236551188) (lf 4362543145) (lf 4362543145)) (lf 16443580645) (lf 3309863)) (node (node (lf 10537361547) (lf 11677319192) (lf 10537361547) (lf 10537361547)) (node (lf 96716463925156082222497824) (lf 111059801817096) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1941733) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 1098959680724238356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 7986667575) (lf 1597456)))) (node (node (node (node (lf 155659) (lf 119859854393368) (lf 155659) (lf 155659)) (node (lf 57728186064937) (lf 9297978763947629002798) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995624981) (lf 11945787440) (lf 51132995624981) (lf 51132995624981)) (lf 8389615723)) (node (node (lf 5033271307) (lf 14227767363) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620322978) (lf 14630469710) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 16375513180) (lf 68725718605909) (lf 68725718605909)) (lf 3195139)) (node (node (lf 1677893637) (lf 837769590141796368) (lf 1677893637) (lf 1677893637)) (node (lf 94905178124558541550600218) (lf 909818390569893926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781927) (lf 3506491)) (node (node (lf 103914654638229) (lf 16912449560) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 107761535320076) (lf 1728707) (lf 1728707)) (lf 13577380161132188991536) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 963877533110681628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 138550143057966) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470319301) (lf 111062620389426) (lf 134704470319301) (lf 134704470319301)) (lf 68727732084845)) (node (node (lf 15944059559941) (lf 116561319460942) (lf 15944059559941) (lf 15944059559941)) (node (lf 11363716799950966112276) (lf 16912449648) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 942181) (lf 1098979471933243440) (lf 942181) (lf 942181)) (lf 3326221)) (node (node (lf 5838675991) (lf 105561169854480) (lf 5838675991) (lf 5838675991)) (node (lf 4362575931) (lf 1044942872669577284) (lf 4362575931) (lf 4362575931)) (lf 15638233256) (lf 3211591)) (node (node (lf 1319067) (lf 819740901605031964) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 107762072190996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846315699) (lf 3506553))) (node (node (node (lf 1006706695) (lf 107214061633582) (lf 1006706695) (lf 1006706695)) (node (lf 15839232140) (lf 954863184077553718) (lf 15839232140) (lf 15839232140)) (node (lf 103367511432038939215151126) (lf 108864268189756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606910140)) (node (node (lf 11745222791) (lf 100059182202896) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 9396019212) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 1098993765584699474) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 84628054252196339615170568) (lf 138546787581968) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472861) (lf 129749620613212) (lf 139101174472861) (lf 139101174472861)) (lf 1941613) (lf 3195219)) (node (node (lf 12953329821) (lf 7084333443002902364200) (lf 12953329821) (lf 12953329821)) (node (lf 1663173) (lf 972858889278455828) (lf 1663173) (lf 1663173)) (lf 138554908754148) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 107214866939962) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416622097) (lf 963872582355566650) (lf 35737416622097) (lf 35737416622097)) (node (lf 66526426882073) (lf 129755660517446) (lf 66526426882073) (lf 66526426882073)) (lf 2056431)) (node (node (lf 82814444134824463330082835) (lf 1134992876326060048) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120639529) (lf 516144) (lf 8120639529) (lf 8120639529)) (lf 1099008067021611204) (lf 3326251)) (node (node (lf 14698111123) (lf 864791188308672536) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268019740704) (lf 129751499767816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7584211047) (lf 3293533)) (node (node (lf 127005338443943) (lf 11275272232) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222074355730) (lf 107763280150566) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577781975) (lf 119857706909712)))) (node (node (node (node (lf 1138821) (lf 8053612568) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 105564793733166) (lf 128105521160359) (lf 128105521160359)) (node (lf 51133264076869) (lf 13288128560) (lf 51133264076869) (lf 51133264076869)) (lf 8255135803)) (node (node (lf 9597722763) (lf 14631329882) (lf 9597722763) (lf 9597722763)) (node (lf 4094107699) (lf 117661971955796) (lf 4094107699) (lf 4094107699)) (node (lf 1567320846287716436) (lf 828753594659766310) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3285391)) (node (node (lf 117108525670547) (lf 963870381587218448) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393259) (lf 882798991828877354) (lf 138001394393259) (lf 138001394393259)) (lf 66528037642343) (lf 3440961)) (node (node (lf 846764701413228692) (lf 138546787516440) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221259480481796) (lf 118756651761676) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7986896979) (lf 3482023))) (node (node (node (lf 4630585349) (lf 11274616867) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 95665565597742) (lf 12550758539) (lf 12550758539)) (node (lf 119311307415701) (lf 129754318340146) (lf 119311307415701) (lf 119311307415701)) (lf 68726792364093)) (node (node (lf 1206980094371930116) (lf 116561319755860) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65424633258023) (lf 1135023662652096590) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 1098986069003108400) (lf 942187) (lf 942187)) (lf 3522833)) (node (node (lf 14429642899) (lf 14362001424) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 1062958370959122502) (lf 8389107771) (lf 8389107771)) (lf 7315742763) (lf 3162443)) (node (node (lf 1269911) (lf 9297996768450533867548) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 118757188632596) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727597867123) (lf 3375485))) (node (node (node (lf 2617434119) (lf 107214598160438) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122137102) (lf 1135007169977909302) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311441748119) (lf 129754989428796) (lf 119311441748119) (lf 119311441748119)) (lf 1056887)) (node (node (lf 26939175854089) (lf 116553869885456) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653868811560468630) (lf 9932890132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8929278100447367282850) (lf 3359007)) (node (node (lf 1946378259) (lf 85769423388696) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 666607514862911496) (lf 516155) (lf 516155)) (lf 1639371844329750628) (lf 3342675)) (node (node (lf 319523) (lf 9297942731852075089960) (lf 319523) (lf 319523)) (node (lf 1941701) (lf 7969876226739257507860) (lf 1941701) (lf 1941701)) (lf 138554908639444) (lf 10939383875))) (node (node (node (lf 9740061028098481635332) (lf 12886237248) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564376788) (lf 13556744266) (lf 14564376788) (lf 14564376788)) (lf 1153058960071049406)) (node (node (lf 14161191059) (lf 954855485616750608) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 12819300408) (lf 66524279021593) (lf 66524279021593)) (lf 7047274567) (lf 3162419)) (node (node (lf 8043618171440365453450) (lf 12482723864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151800) (lf 74772965097480) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449731119) (lf 3195235)) (node (node (lf 127005875364007) (lf 954855488033030184) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092909203) (lf 118758396592166) (lf 133605092909203) (lf 133605092909203)) (lf 66528440393833) (lf 107214061027352)))) (node (node (node (node (lf 1138823) (lf 878301993364799516) (lf 1138823) (lf 1138823)) (node (lf 127555698237606) (lf 864786794020339758) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327403610133) (lf 753712) (lf 64327403610133) (lf 64327403610133)) (lf 16980598971)) (node (node (lf 11476787339) (lf 1597552) (lf 11476787339) (lf 11476787339)) (node (lf 7852236851) (lf 138552693194836) (lf 7852236851) (lf 7852236851)) (node (lf 778327) (lf 882806686598234160) (lf 778327) (lf 778327)) (lf 3350935)) (node (node (lf 116558702747794) (lf 12482723856) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001260109979) (lf 891810589130145842) (lf 138001260109979) (lf 138001260109979)) (lf 66528037642281) (lf 3547567)) (node (node (lf 270359) (lf 6715398554930970476572) (lf 270359) (lf 270359)) (node (lf 14295801989) (lf 134149814779916) (lf 14295801989) (lf 14295801989)) (lf 111830139851395719213236274) (lf 3228021))) (node (node (node (lf 9463472261) (lf 92369916461096) (lf 9463472261) (lf 9463472261)) (node (lf 15906349227) (lf 105565330604086) (lf 15906349227) (lf 15906349227)) (node (lf 972894631594852500) (lf 108863999754296) (lf 972894631594852500) (lf 972894631594852500)) (lf 114852675792886373586534460)) (node (node (lf 1171471) (lf 119854821228579) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 666607518017028104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 7305739413381651562546) (lf 1925349) (lf 1925349)) (lf 3326229)) (node (node (lf 13745439023113) (lf 16912449552) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311901) (lf 1044946171204460618) (lf 68723839311901) (lf 68723839311901)) (lf 16846266603) (lf 3293515)) (node (node (lf 855771900466610318) (lf 10469621788) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12175328519692063694914) (lf 134150351650836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 68727597867093) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1135014320695902262) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 116560715481146) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108004270019068102) (lf 13154091076) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007711)) (node (node (lf 10035244966473436872716) (lf 783712100156669968) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8120639543) (lf 891794096455729172) (lf 8120639543) (lf 8120639543)) (lf 7852630117) (lf 3522847)) (node (node (lf 6107127827) (lf 92367030124568) (lf 6107127827) (lf 6107127827)) (node (lf 1564859) (lf 97865662087176) (lf 1564859) (lf 1564859)) (lf 16980484331) (lf 3211609)) (node (node (lf 1400995) (lf 8043645199630836695080) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 945837291782946836) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121147479) (lf 100066497314832))) (node (node (node (lf 92368171745412) (lf 981890282822516800) (lf 92368171745412) (lf 92368171745412)) (node (lf 3959873587) (lf 12885884992) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 127557442535506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034801)) (node (node (lf 14161240211) (lf 819750793317302288) (lf 14161240211) (lf 14161240211)) (node (lf 12416630952) (lf 13556768842) (lf 12416630952) (lf 12416630952)) (lf 6912794663) (lf 3359031)) (node (node (lf 51129505521677) (lf 954868679756480536) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 9003056017858387312648) (lf 1597507) (lf 1597507)) (lf 62129856946281) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 1134999473396580392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 134151559610406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528305946681) (lf 107214866432024))))) (node (node (node (node (node (lf 155653) (lf 116561319460888) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 8043600166933097791534) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972369429) (lf 111062083518506) (lf 48933972369429) (lf 48933972369429)) (lf 113643749955257345633878072)) (node (node (lf 1006739467) (lf 1335374) (lf 1006739467) (lf 1006739467)) (node (lf 133603213631667) (lf 1135012667536048192) (lf 133603213631667) (lf 133603213631667)) (node (lf 137453652033690) (lf 134154915053656) (lf 137453652033690) (lf 137453652033690)) (lf 2105537)) (node (node (lf 1946329107) (lf 95665028186128) (lf 1946329107) (lf 1946329107)) (node (lf 94902964506261946789871642) (lf 15838576735) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040911047) (lf 3359035)) (node (node (lf 86322065875085) (lf 14362001432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 97865930522636) (lf 1614019) (lf 1614019)) (lf 13577312605488510992432) (lf 3244397))) (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 119858445107246) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311307530437) (lf 103366038880306) (lf 119311307530437) (lf 119311307530437)) (lf 16846119099)) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852236821) (lf 14630715482) (lf 7852236821) (lf 7852236821)) (node (lf 17181638816) (lf 101161244229680) (lf 17181638816) (lf 17181638816)) (lf 3178765)) (node (node (lf 1677910035) (lf 954868679756480528) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 945863680263340100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 128108541542568) (lf 3293509)) (node (node (lf 188431) (lf 783712105122873372) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 97866467393556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577880275) (lf 3375481))) (node (node (node (lf 13221666949) (lf 107214061568046) (lf 13221666949) (lf 13221666949)) (node (lf 15839084684) (lf 12214730806) (lf 15839084684) (lf 15839084684)) (node (lf 48934106587207) (lf 127555697705016) (lf 48934106587207) (lf 48934106587207)) (lf 139104664527037)) (node (node (lf 5301723143) (lf 85763786211344) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 74773166784520) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 9002983993249698086980) (lf 1990887) (lf 1990887)) (lf 3490073)) (node (node (lf 48932092846089) (lf 117655797940240) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 118753631895640) (lf 16980091067) (lf 16980091067)) (lf 16846250155) (lf 3490127)) (node (node (lf 2214797329) (lf 138548935098396) (lf 2214797329) (lf 2214797329)) (node (lf 15772377291) (lf 846758097833033748) (lf 15772377291) (lf 15772377291)) (lf 139104664576213) (lf 3441023))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 102262635085882) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777753) (lf 115462009143366) (lf 1777753) (lf 1777753)) (lf 2105591)) (node (node (lf 5570207763) (lf 954848888546885648) (lf 5570207763) (lf 5570207763)) (node (lf 4362543129) (lf 1044916484390510612) (lf 4362543129) (lf 4362543129)) (lf 15638241477) (lf 3326247)) (node (node (lf 12550643867) (lf 95665028186136) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241712) (lf 115457848393736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2072813) (lf 3178845)) (node (node (lf 88859811120682653817520134) (lf 117659019165736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 11140464678) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 113038991888536552793096246) (lf 10939383824)))) (node (node (node (node (lf 286739) (lf 13087146008) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 102266258800686) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 12348489776) (lf 64327135158341) (lf 64327135158341)) (lf 8389615707)) (node (node (lf 2885902347) (lf 14228676692) (lf 2885902347) (lf 2885902347)) (node (lf 1089971177395601554) (lf 917582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 129757942218856) (lf 51133398294557) (lf 51133398294557)) (lf 3219847)) (node (node (lf 5704458261) (lf 864791188308672528) (lf 5704458261) (lf 5704458261)) (node (lf 103916399648939) (lf 972868785353195558) (lf 103916399648939) (lf 103916399648939)) (lf 15503777959) (lf 3350935)) (node (node (lf 103914386137229) (lf 8053702680) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 108861046964236) (lf 1613893) (lf 1613893)) (lf 1990771) (lf 3285391))) (node (node (node (lf 1089541) (lf 107212853674012) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 95665565319214) (lf 12550791339) (lf 12550791339)) (node (lf 117112149942421) (lf 115460666966066) (lf 117112149942421) (lf 117112149942421)) (lf 70926889558125)) (node (node (lf 1206973497100812292) (lf 13087146062) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1387172460663029780) (lf 16912449656) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 827459) (lf 1098981670956531760) (lf 827459) (lf 827459)) (lf 3375377)) (node (node (lf 3691175943) (lf 1135012667535654928) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026781) (lf 1062957271447494724) (lf 35738222026781) (lf 35738222026781)) (lf 1925227) (lf 3227975)) (node (node (lf 1319063) (lf 102265050841116) (lf 1319063) (lf 1319063)) (node (lf 126458200121538) (lf 108861583835156) (lf 126458200121538) (lf 126458200121538)) (lf 16309182643) (lf 3539321))) (node (node (node (lf 1543577607) (lf 878304194132918326) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 954863184614424630) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 111063291478076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1139548161054703804)) (node (node (lf 95667109314694) (lf 102258473893904) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 882782499154460684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1925315) (lf 3440925)) (node (node (lf 84628054252200188107210760) (lf 783712100156669976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 1062977062656868447) (lf 16980091037) (lf 16980091037)) (lf 68727060930667) (lf 3227987)) (node (node (lf 1319069) (lf 95668786282536) (lf 1319069) (lf 1319069)) (node (lf 1941707) (lf 81370034864148) (lf 1941707) (lf 1941707)) (lf 138554908754132) (lf 10939293712))) (node (node (node (lf 13745036271621) (lf 1135009371618508858) (lf 13745036271621) (lf 13745036271621)) (node (lf 62126769446959) (lf 981886981401952314) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865689) (lf 134153707094086) (lf 66526426865689) (lf 66526426865689)) (lf 2023663)) (node (node (lf 10134659219) (lf 783718697226534928) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 778288) (lf 8120639513) (lf 8120639513)) (lf 1892455) (lf 3359023)) (node (node (lf 12550627467) (lf 12214255640) (lf 12550627467) (lf 12550627467)) (node (lf 106115557171361) (lf 134149546344456) (lf 106115557171361) (lf 106115557171361)) (lf 7584211023) (lf 3318163)) (node (node (lf 100616656707719) (lf 138549740404776) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410953392339) (lf 108862791794726) (lf 120410953392339) (lf 120410953392339)) (lf 16577781943) (lf 10939662352)))) (node (node (node (node (lf 1204357) (lf 13087211544) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 7822284274044454305838) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672078421) (lf 13556596784) (lf 64327672078421) (lf 64327672078421)) (lf 16980599027)) (node (node (lf 10403029131) (lf 917539) (lf 10403029131) (lf 10403029131)) (node (lf 3825623061) (lf 119860995244116) (lf 3825623061) (lf 3825623061)) (node (lf 1567303803656110108) (lf 9002857875967457067046) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3293443)) (node (node (lf 117108525670533) (lf 100063074762768) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393243) (lf 891806191083634730) (lf 138001394393243) (lf 138001394393243)) (lf 66527500754985) (lf 3473729)) (node (node (lf 846764701413228684) (lf 7084306414808068325404) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940565910645915652) (lf 9395994636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986896947) (lf 3539313))) (node (node (node (lf 1409392645) (lf 11275624488) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1135002771931398190) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704738771093) (lf 134152364916786) (lf 134704738771093) (lf 134704738771093)) (lf 114852675792889672658419772)) (node (node (lf 1155211) (lf 1135023667417153620) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 981902372551442510) (lf 65424633159703) (lf 65424633159703)) (node (lf 876611) (lf 115454895603760) (lf 876611) (lf 876611)) (lf 3391763)) (node (node (lf 12282159239) (lf 14630469648) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 945866978798223434) (lf 68723570860061) (lf 68723570860061)) (lf 7449960491) (lf 3195211)) (node (node (lf 1269903) (lf 105563585773596) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 9932865556) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121131123) (lf 3391869))) (node (node (node (lf 4765048839) (lf 954870335600754742) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 105565599039546) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 134153036005436) (lf 135804250415303) (lf 135804250415303)) (lf 1056879)) (node (node (lf 18143082815497) (lf 7516389392) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 747678908379611156) (lf 1515577) (lf 1515577)) (lf 7315726437) (lf 3440927)) (node (node (lf 3959660571) (lf 864783491727163416) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 8559955857719852957704) (lf 516151) (lf 516151)) (lf 1639378441600868458) (lf 3359063)) (node (node (lf 352291) (lf 102265856147496) (lf 352291) (lf 352291)) (node (lf 1613965) (lf 882786896999645204) (lf 1613965) (lf 1613965)) (lf 2023543) (lf 10938941456))) (node (node (node (lf 9740061028098951421956) (lf 12885450816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 62125695639569) (lf 117660629778496) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794139) (lf 129755928952906) (lf 1794139) (lf 1794139)) (lf 8658067577)) (node (node (lf 12013723795) (lf 92366493253648) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 12348809272) (lf 106115288719529) (lf 106115288719529)) (lf 7047274535) (lf 3375413)) (node (node (lf 1286173) (lf 102262098051096) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 1044909887320358920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943791) (lf 3228003)) (node (node (lf 127005338427527) (lf 9298113868637915480104) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605361344659) (lf 11140825126) (lf 133605361344659) (lf 133605361344659)) (lf 66528440393817) (lf 100066497314840)))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 1204359) (lf 1204359)) (node (lf 127554691580040) (lf 9298023799943902789678) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045637) (lf 15570108464) (lf 64327672045637) (lf 64327672045637)) (lf 16846315739)) (node (node (lf 13624270987) (lf 983075) (lf 13624270987) (lf 13624270987)) (node (lf 7852154901) (lf 14362214486) (lf 7852154901) (lf 7852154901)) (node (lf 778319) (lf 891813885987192880) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 116558232961156) (lf 954865381221548048) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001260044443) (lf 97862910967858) (lf 138001260044443) (lf 138001260044443)) (lf 13282160193960349040680) (lf 3178821)) (node (node (lf 270351) (lf 6862972507520915324956) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 1098955282677727244) (lf 15369543813) (lf 15369543813)) (lf 16577896691) (lf 3277173))) (node (node (node (lf 10000343173) (lf 11678277678) (lf 10000343173) (lf 10000343173)) (node (lf 15906201741) (lf 864791191529979958) (lf 15906201741) (lf 15906201741)) (node (lf 1098997070630109332) (lf 111063023042616) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 139105067245805)) (node (node (lf 1140973575) (lf 119854821228611) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 9127583752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 9002857885863061717048) (lf 1990885) (lf 1990885)) (lf 3375385)) (node (node (lf 48929945346057) (lf 116555749425168) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 1062960569982378058) (lf 8389107741) (lf 8389107741)) (lf 15906726059) (lf 3342667)) (node (node (lf 1318945) (lf 116558702215196) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 6936723450620822208532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8389599349) (lf 3539325))) (node (node (node (lf 13355786375) (lf 864793393975787578) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 117660227125306) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 972895731106496662) (lf 127556503011396) (lf 972895731106496662) (lf 972895731106496662)) (lf 974959)) (node (node (lf 10035244966473436872712) (lf 819740897712504848) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 35737953558553) (lf 909808494965243924) (lf 35737953558553) (lf 35737953558553)) (lf 7315693637) (lf 3162407)) (node (node (lf 6107389979) (lf 819750793317302296) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 101164197019656) (lf 1564855) (lf 1564855)) (lf 1941739) (lf 3342681)) (node (node (lf 1466531) (lf 864783494948585512) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 9002956945263654748180) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8121147447) (lf 102265520603152))) (node (node (node (lf 92368171745412) (lf 105564055928896) (lf 92368171745412) (lf 92368171745412)) (node (lf 3959840787) (lf 138551351017536) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357895706) (lf 129756465823826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034753)) (node (node (lf 14161436819) (lf 864786790262095888) (lf 14161436819) (lf 14161436819)) (node (lf 12886417576) (lf 14093639762) (lf 12886417576) (lf 12886417576)) (lf 16040927463) (lf 3408183)) (node (node (lf 51129237020685) (lf 105560632983576) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 81373255860236) (lf 565315) (lf 565315)) (lf 62129856946225) (lf 3178857)) (node (node (lf 1384489) (lf 6863008546213539004462) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 11408900138) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288) (lf 105564055535640))))) (node (node (node (node (node (lf 90119) (lf 117658683621400) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 819750797209681966) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 129753781469226) (lf 51132995625029) (lf 51132995625029)) (lf 2056315)) (node (node (lf 1812045835) (lf 1597518) (lf 1812045835) (lf 1812045835)) (node (lf 133603213598867) (lf 14227767374) (lf 133603213598867) (lf 133603213598867)) (node (lf 137453651968154) (lf 15570108508) (lf 137453651968154) (lf 137453651968154)) (lf 3162371)) (node (node (lf 1946361877) (lf 95665565057040) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665770) (lf 16375513183) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040911015) (lf 3391803)) (node (node (lf 103914386186389) (lf 917528) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 101164465455116) (lf 1630403) (lf 1630403)) (lf 13577380161132323242032) (lf 3260781))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 11677859886) (lf 58827831894059) (lf 58827831894059)) (node (lf 134704738771155) (lf 107764085456946) (lf 134704738771155) (lf 134704738771155)) (lf 9298289549712696230074)) (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (node (lf 1387141674337452052) (lf 138553095848026) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 843877) (lf 1044936275599491120) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 1677910023) (lf 963875879145439248) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 972885278027612228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108541542568) (lf 3342661)) (node (node (lf 778263) (lf 9297942725255005323292) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 101165002326036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577880243) (lf 3424633))) (node (node (node (lf 882786900221427845) (lf 95665565057059) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129754989936780) (lf 12214796342) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426781003799) (lf 129754720993336) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609606975724)) (node (node (lf 5301985295) (lf 92361661284368) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 1044909887320743944) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 1098986069003305028) (lf 1892547) (lf 1892547)) (lf 3244315)) (node (node (lf 84626873552489231146975240) (lf 8053981200) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559197) (lf 1044953867785855064) (lf 12953559197) (lf 12953559197)) (lf 15772246187) (lf 3539279)) (node (node (lf 4362346521) (lf 954848890426392604) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 882786895388868628) (lf 14698504331) (lf 14698504331)) (lf 139104664461525) (lf 3473791))) (node (node (node (lf 13356032135) (lf 107214866874426) (lf 13356032135) (lf 13356032135)) (node (lf 26941189333009) (lf 954865383100809274) (lf 26941189333009) (lf 26941189333009)) (node (lf 66526426882133) (lf 118760544075846) (lf 66526426882133) (lf 66526426882133)) (lf 2105583)) (node (node (lf 5570256915) (lf 85769423388688) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 1062930883168428052) (lf 8120705081) (lf 8120705081)) (lf 16443613413) (lf 3162411)) (node (node (lf 14698127515) (lf 95665565057048) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 9127559176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1957999) (lf 3244381)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 101166210285606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279) (lf 116561319460880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053350424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 837765196256067630) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 12616958000) (lf 46734814781461) (lf 46734814781461)) (lf 8389615675)) (node (node (lf 5033385995) (lf 14362894422) (lf 5033385995) (lf 5033385995)) (node (lf 1089973376418857106) (lf 983118) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 134155988795496) (lf 68725718605853) (lf 68725718605853)) (lf 3227907)) (node (node (lf 5704491029) (lf 12214255632) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648923) (lf 1044926379995160614) (lf 103916399648923) (lf 103916399648923)) (lf 9076870068535266164902) (lf 3375425)) (node (node (lf 6936696433977169445004) (lf 117655797940248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221260487139394) (lf 111060070252556) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7852679251) (lf 3375473))) (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 954858786031042606) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319253) (lf 11946131506) (lf 134704470319253) (lf 134704470319253)) (lf 68727329366109)) (node (node (lf 1206980094371930122) (lf 138551552344142) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1387172460931514388) (lf 981901273039798350) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 876647) (lf 945863679390810160) (lf 876647) (lf 876647)) (lf 3457297)) (node (node (lf 5838921751) (lf 638992) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 909835982755938374) (lf 68723839311931) (lf 68723839311931)) (lf 8255283307) (lf 3260743)) (node (node (lf 1319055) (lf 837755300114546716) (lf 1319055) (lf 1319055)) (node (lf 117661100425350) (lf 111060607123476) (lf 117661100425350) (lf 117661100425350)) (lf 9224480056519836713138) (lf 3187075))) (node (node (node (lf 2617319431) (lf 878307492667850806) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 963870383332311094) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748167) (lf 115461338054716) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609204256956)) (node (node (lf 9346855575561) (lf 105557411430416) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 76972190040076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990851) (lf 3490077)) (node (node (lf 84628054252200188107194376) (lf 864776894657298456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135012671898730652) (lf 76974940848136) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 68727060930661) (lf 3277139)) (node (node (lf 1581217) (lf 783718701655769128) (lf 1581217) (lf 1581217)) (node (lf 1663117) (lf 1098959680723877908) (lf 1663117) (lf 1663117)) (lf 134706416615636) (lf 105564055560256))) (node (node (node (lf 22541666230281) (lf 1135014320964337722) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688721) (lf 1135009369001164858) (lf 62125695688721) (lf 62125695688721)) (node (lf 1549287205854937112) (lf 115462277578826) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 2023615)) (node (node (lf 10403094675) (lf 864783491727163408) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 11946156082) (lf 35737953443865) (lf 35737953443865)) (lf 7449944167) (lf 3440943)) (node (node (lf 14698111115) (lf 100063074762776) (lf 14698111115) (lf 14698111115)) (node (lf 141300197728441) (lf 828737101985349640) (lf 141300197728441) (lf 141300197728441)) (lf 7584210991) (lf 3514795)) (node (node (lf 127005875314855) (lf 954855485617061928) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605092925651) (lf 111061815083046) (lf 133605092925651) (lf 133605092925651)) (lf 16577650871) (lf 10939727888)))) (node (node (node (node (lf 1335429) (lf 138549404860440) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 7896071250339426730030) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327403610181) (lf 14093533232) (lf 64327403610181) (lf 64327403610181)) (lf 16980599019)) (node (node (lf 11476770955) (lf 1335408) (lf 11476770955) (lf 11476770955)) (node (lf 7852204083) (lf 14227996756) (lf 7852204083) (lf 7852204083)) (node (lf 1567320846287667228) (lf 9002857878166480322602) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3318163)) (node (node (lf 85771907383428) (lf 100063611633680) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1062942977796333610) (lf 102816351084699) (lf 102816351084699)) (lf 66528037642341) (lf 3506497)) (node (node (lf 846763051944411276) (lf 92369446043676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565910645915652) (lf 127552744914956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8255332435) (lf 3539315))) (node (node (node (lf 4630618117) (lf 11274838056) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1135002771931463726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470204565) (lf 103366441533496) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658288700)) (node (node (lf 1155205) (lf 981902379597906006) (lf 1155205) (lf 1155205)) (node (lf 93694038668630720082395158) (lf 1135024762163740750) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106994141370981130044981282) (lf 134148203970608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 14429642887) (lf 917520) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 972888576562495562) (lf 4362575901) (lf 4362575901)) (lf 7181262891) (lf 3244363)) (node (node (lf 1564827) (lf 7822284264148849655836) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 127553281785876) (lf 1663051) (lf 1663051)) (lf 68727329415253) (lf 3416479))) (node (node (node (lf 9597689991) (lf 981891933365026870) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 864793391090106426) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 108864805060676) (lf 119311441649815) (lf 119311441649815)) (lf 1007735)) (node (node (lf 26939175837705) (lf 8053260304) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 801722103908155412) (lf 4362543159) (lf 4362543159)) (lf 7852597349) (lf 3473695)) (node (node (lf 6107144219) (lf 11274616856) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 91268592222216) (lf 516143) (lf 516143)) (lf 1639378441399517284) (lf 3424599)) (node (node (lf 417827) (lf 105564391079976) (lf 417827) (lf 417827)) (node (lf 1941645) (lf 9002893894868871446548) (lf 1941645) (lf 1941645)) (lf 8121147507) (lf 13086425104))) (node (node (node (lf 92368171745412) (lf 13087801408) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446929) (lf 119859653066816) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398278219) (lf 134153975529546) (lf 51133398278219) (lf 51133398278219)) (lf 8658067569)) (node (node (lf 14161207443) (lf 92367030124560) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897448) (lf 13154115652) (lf 105565532897448) (lf 105565532897448)) (lf 7986798663) (lf 3391797)) (node (node (lf 51129237069845) (lf 102262634922008) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231151776) (lf 8560262102494514708488) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16040911023) (lf 3260771)) (node (node (lf 8486285992611741450374) (lf 92367030714408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 127554489745446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528440295513) (lf 107214597963800)))) (node (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 11677581358) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995510293) (lf 15838576688) (lf 51132995510293) (lf 51132995510293)) (lf 16846315707)) (node (node (lf 11476885643) (lf 983107) (lf 11476885643) (lf 11476885643)) (node (lf 4094107669) (lf 14362280022) (lf 4094107669) (lf 4094107669)) (node (lf 2105561) (lf 909828284765110320) (lf 2105561) (lf 2105561)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 102262634922000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 891816086688284732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13282196222757368004648) (lf 3195205)) (node (node (lf 221207) (lf 95667980976156) (lf 221207) (lf 221207)) (node (lf 1026937276495052932) (lf 91269397528596) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16846332147) (lf 3309941))) (node (node (node (lf 13221568645) (lf 13087653934) (lf 13221568645) (lf 13221568645)) (node (lf 15906349197) (lf 864791192066850870) (lf 15906349197) (lf 15906349197)) (node (lf 1098995421161226388) (lf 115461069619256) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139105067245757)) (node (node (lf 3154255887) (lf 13087211632) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 882780300131205128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 7969939303522319876164) (lf 1876163) (lf 1876163)) (lf 3408153)) (node (node (lf 31337759285257) (lf 116556286296080) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559227) (lf 115455097012306) (lf 12953559227) (lf 12953559227)) (lf 16040943819) (lf 3359055)) (node (node (lf 2214830105) (lf 117658213859356) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 6936741465019331723284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121131093) (lf 3359103))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 12483166266) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108004270019068054) (lf 129755526299716) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 974943)) (node (node (lf 10035244966473436856328) (lf 837755296490422288) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 66524816023607) (lf 945837291984273428) (lf 66524816023607) (lf 66524816023607)) (lf 7852564549) (lf 3211559)) (node (node (lf 85232590957988797898440714) (lf 837765192095219736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564847) (lf 103363220307976) (lf 1564847) (lf 1564847)) (lf 16980484325) (lf 3359067)) (node (node (lf 1368103) (lf 864783495485456424) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 8707836061681529323540) (lf 1728595) (lf 1728595)) (lf 7986896983) (lf 107214866432016))) (node (node (node (lf 11275411590) (lf 105564055994432) (lf 11275411590) (lf 11275411590)) (node (lf 7718002739) (lf 954868681635692608) (lf 7718002739) (lf 7718002739)) (node (lf 120410684874907) (lf 134154512400466) (lf 120410684874907) (lf 120410684874907)) (lf 8657969217)) (node (node (lf 7748434236364146507923) (lf 11677319184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 14496292952) (lf 1531963) (lf 1531963)) (lf 16577798375) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 105561169854488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 91268860657676) (lf 581699) (lf 581699)) (lf 62129856913457) (lf 3211625)) (node (node (lf 31339370061863) (lf 7084369475098456277038) (lf 31339370061863) (lf 31339370061863)) (node (lf 51133264076883) (lf 97867943788586) (lf 51133264076883) (lf 51133264076883)) (lf 113643749955258445950812216) (lf 107215269134360))))))
set_option maxRecDepth 524288 in
private def p19864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e3b786ce8e8b1dbc3a2470d8ede1d8a358c76f0d611b163b786c4801f1c3400746ab8e1a1aaa351c70d0d451a563b686948ed71db43b546a98eda1aa23a8c76d0ea11e463c987908e871e4c3a146f98f521be23abc7a90ead03ae3db80ea8f2f1edc3da47618f6e1d82383c7b70e0d1bde3db86f68ee71f043b946998f821a623afc7c10ebd1cfe3e0873e8e0b1f0438246fb8f821bea3c6c78d0f391da63c6876882bf1e840af47678f421d9a39bc7a10e6d1a9e3d086a68eb71ec43ad46d98f5e1b62343c7af0d0d1d263d787488cc31f1c330477b8f9619823bcc7c30cc11dde3e486608eeb1f1433047738f7e19822f2c7a30bc9166e3cb859a896f1ddc25b47718eea12da36dc773096d1b663b884b68daf1dec25b46d58ef212da0d4c6d903511b4e36b81a88d8f1b6c0d446b58daa06a234cc6d30351057e363815e81d71ad4075400f8d32003a34ac695001d1a46348800e8d1f1a3c007468b8d16003a343c687001d0c161a9830486130d4c184430b86a60c2a23dc49908f5112e24d844a889b126c22643dd893a0f721dec38107790f061c083c087770e041dd43e987060fa2667c419199d0c861ad8320873f0e141cf4379839e0de26adc1db1ab50c8e1ad83229a7714dc69d4d238b5a348a67bc37d19ed359e0e684a49a0b01746824cf583ba33d2689c3531a25343e1bf8d0e99bb139466e425f86be097a1e4c38907910b361ae82cc85a30d7416842d386ba0b4a193c35b064d0c7e1ad831e83f307640fc41fb83b207ea144c1dd05110a360ee828c87f70e2c1fd43b3870e0eca167c35d059d0a460ee829085170774145428f83ba0a3a11bc1db046d0ec61c383b0875b0e1c1d643af870e0eba1fcc38b07f10dce1ac837286eb0d641ba43b5870e0ed21a5c1cb069534460ee8d1099f70d7467d455983b215626b2c4e30b951b063d486c09ac730843178c1a9ac303cc08f4cbf80720e525ecc4c50b951d663b787588dff1ea437f4bd382ca063a12dc67304b606ea1dac0670a1a0ed220dc0cb019200aa1cac37d0729100e5e984030836105c5e84bd397b210442068bd297b32f642118cbe87ef0e2c1fb4cc188223302368c71b0da10c8630d83209aa7354c62c8bab0816316a1cfc03f073d1e9e3d487a69997140c2914cc797c6331c2078cca9abf1994334864687ef16b407e83f69abb27ac4c4806f1271356e1c4854709a51bae38686ea80ef007403b4d598a16141c3394d57845a0c8250dc26f143535561c580f307ed0c8e30d83229aa7354c5d884071769354e20f840f18f11e061c583f68d431e043b686a09aa30e1c28083b08b2b02fc12942b389f2165415984b703ca1a6c3bd432586b60c926a7c35b0c360c926a6c1650329352e33a85bd0c6d098e1af826286e30d640e583709a93136428f4d4784be35162bb857509a50e461be83909a870754044822a86f31a141bc4d4189b20e525e1cbc316de05046514d3f8cee18da671c3810a6e338c69d4d3d806e0e5a69dc1d5012208aa69cc5cd0b4210ea1cbc4dd072d1c963b687249a6f139c32285ca8d771c3435d4d35898613143134d33897612f43134d31821e0602697c3590d0a073c1ba4d2d8d06192a695c685039e0dda694c56f06ae09bc05f825086970d2c34183769a4f19e41b34229812208a2379c7af0de523f6134827311f9349662f84db18c1348e07e83fa85770d5415d4d218d3e1c7a68fc0330725347638786ed8f821bb2365c7b70d95346e30b861509a507de0ec81f69a330d641bc4d1789c6148a68ac6190c9511f60ab847c87e318741f884849a27184c0ae83089a2316b407e828c833316742e74197832e06ac0cc4d01896e34042ab4d0f89f601541d4469f8f621a7a686c041031a045a685c6190c8d1d563aa87c10d79342631785569a0f1a2438e4d05897e12e41d84d03896e34063c187af0ee1154e298855299ff14cc2a94cfd8726155c39087858f421e1267dc5ef02720b3a399c7330f5e1c7267cc01b002601e267bc4df0072108c1cb4cf58b5618941474cf38bde04e422f4cf18e661ebc3524cef8256176c0a6860319db1b143b787aa99d710d40404121835e06b4131866d05a1046e30c84848103048400a811a80ff0204008807e8ab3140c10982c500c607e22aac5590952155266cc0ef022d193e298855681df03bc07681ba84c30d7c130464d8c9a198c32746e583ba336234dc69b0dc91cc63b6873099d319842c487bf0f821e3a673c7990e531ebc39946898d121ca23a7c5330a623012373c7af0dcd1a4e349874e8eff13cc1d3468d8d1a1dfa258c51f0962170a395c68d0e55339639b87a10e99338e1df86970dd133862ab8cdf8e661ebc3c1473b8cee162236fc7b10dbd09761af825c8d2f1a5c39d4cdd8866336a36ec7af0db9336e1c2839e947f03cc214811e8d5f1e4c357497f826604dc0154135826a04c4015437786b20dda2e9c0bf04d603721b4c35106d117362e984bd0b9925ae66d897f05da0b6c4b5497f99b628fc16c897e99b70b9c16b82e512e1336607885a30519335e0d781b503290a8615f82f885370a4c66b8cd918a90a4e14d82a1052630d266cc2971849335e61b829b98920a6c6114cd585ca0b9c40a4cd384da09dc4834cd18082047a667c40108262f6a666cccd199e00bc5be4ccf96a233360188035169d) (ReplayFast.packedGroup 6 0x177415e4ddb8272118a6eac5db0bfd03de07d80f70375372601f807c9b7b071c19c867905ca0d9a243c35b02ca06ea1f8c16506490f160b383c5090d04be09783f09a7f0c2c68fc7070e2133d66de839299330d342b280b904952dce2d185ce8a570724694867f0dda1c3c1b545298a5212e429545e3825e178c0d48701057507c606581f104c51b4e36980da95630fb422f414782aa0d4c0e08ab102fe034406b86b50d82051a558c6cd0d921b0434c80d3028d29a627385ca94cb013c0f24a4d83720b4a4c7c107037e06024c6c6c50e0125de6ea8180825b04b43d88a7a92e30a3c67a85ad0909256e33485e90bde355424248bd807a01e245dc0b9068635320b0c161022606420c7c0b9031d204e13d83088e0704bc381480f81e20a223d9c13908c11c0e24d83530bc609ec15d87030ef51ec61a38d2a8f1f030405f8a2c8daf0fec21f463984c607a40f882fa8b73106c131457d87160e2424143f18bc60aea096c9c312722aa40968a7a86f300f403c81a1803a045a096c3f1025a124454c412d9a56070409681a101822ac42e08d310d9e1eec69f860f067e2992096c12d0c5217340408a990b82043c5e7412d86b20de469586290b9a020419f812c889317040878be2825b09d4224810717c617044f98a6905ea04b4526444984ea25dc4ad812d05ea25c21f8c3591a560de434284a508ca11c41f8878f0c720cfc547856d091e19dc0e0857d03fa16e417d8a610562055430784488c730b540e086390342069406080d101a62634083814d0d5b347c0bf463984ea0cfc2beca8f14c21274307857d02aa0d4c0e087b1148e1ab418443f1867e1b5c31c8b7305ea0fc464c8a610f6309ec523463985aa1ec45308275025a291c2bec2f513d504b630781550cee070413d83090e161c1436787b3030218e4083857d1026203c4c6849d02591b5e4c78b1916e607f417a8a610dae1e3e0608a8e8daf05540e0878f148e15bc36b88bd117604b25b9c07f1aba2dca4c7c2d5038209d413787b114c21e3e0aa8aa50dae1e3c50482f513a11ec60e081a50182034c6e4898d0f621b323c7c6d7148e37644f546d789320d4c13d8d130d5b1c2c0d48129025e263a2f0c6c70e8d112624e83530e0a1cfc34c877306160c241ed83dd012214dc13f844909ee0f0434b85e48b7315b4060867703821ab437a878f01b603742c3858902fa18bc10782ae825b183c0aa83530cee070413d83090e161c1438386cf03521ecc3bc8105030604b42dc86390f5e178405480ab001e153436b4dd985ea346433286671b8d375e36881829bab1b3c38547bd82aa183c3de81829ba71b0435a4dd1809e13d43e34dcf8da218da6e6c22f04c1372e34686da9b8b079c12f825d0cda37126e4c1a101a2060a6ccc3dd07b613cc6cc83c09b8f079c1318dc583720b421f8c28b051203e41f84dc387da33ca6d4c33f1b5116e62dc86091a7d37060568dbf8d561c9a6bdc22b009e1a543744105820a35ea6dec51f1b771a3438f4db9807a1f240154db78d821c4c1b54db5886e336a6d9c0f1023936c625d84cb0b9d36be1b481831b5b1b3c38b4dab8182036a6d4cd91045a0ddc0d581af1b1935e63358d789b1305546c4416382c2058c0154d89866a36226d3c16703291b4e35786d29b4b1d843a04da38cca19a4325478b8d561e2a6d0c6810c36192a6cfc5e70ce536762b983da8b4f169c3394d9b8ae609426c7c1651b1d366634b86d49b2f017403c4d958a8a08da6c9c22d1af206d46a74d91845a198c3338325036a35e26c7c22d1b1b35e46c5c66b06493626307830a9b0f0da431c8d858f2e1c426c1c2310a9136061b38d09029935fe09a82d09afb031c1ee44898c4a12226bdc1530301351e2b68d46850f0da46ab80da82d3187c0b48287064d35de2b7826d1aed35e611682609aef35ac69385868f7b18e4368c6d10f7935d60ae8613061535ce28181f69ae304ac0a64d6f82ce121a6b6c56d07b519560b88625090d162e08481808b0b162c32a85849ad7070c6b4c67f06d1196632c830a9aaf1ac438b4d4781820f6a6a0c7910b11349e38c87949a3f1b2c35f4d098d8a1c5a67ec57304a51ace06e86b30b1133be349872288f7183423d4ce3840e307247ec35906f11f2e39286d48dd71bac36b47c980ae01640dd47c78d2a1b523e2c4e10a451f0e0d487768d671acc3ca47c1818203723dfcc1109be30823dbc70506111ed607e85ad051d1ec6360814c8f5f18dc26d863884b70d7c12d47a986fa33f2258c4d709610ace0e982b28f470d7c6a347a188d633ba3cec4db1a111e4e0198d408eff0244671459586ae16523b7c35f1aad1db613a88fc8ec70d44693439786fa0e5a23ec37d1a3d08a629b82288363126423e41218362048238dc37f0efd0dae1a8836a84a30d5c128422b83aa08aa1e1c3810785174e0e485d287470dfc1d143a986fe0ea215ec355057907960e981e483c7074c0f141e183a60782129c35704a50efe1c083be85730d5415c42b786aa0ada183c353060d0a060eb828086cf0d441b3436586a20d921b1c35106c50e4e1be8392871f0df41c743e787060f9a1d2c37f07490e9e1bf83a687570dfc1d543e387060f8a1f5c38307d50f961c183e487b712741ed46c78e361b1a38cc71b0e311c0e38d87028de31c6c37846b38e361aca0d4c76f0351)) (q (ReplayFast.packedGroup 6 0xb6c4b74f2194a20b644c841ff841207fc5ab4f1f991231f42598c749b03071c6c04ba1853a2e82614cc6d175a0a746144f1d80b2118a78dc957020e265a78cc171064d34865ab820316d101d669080749e0f018c7834f17820e2eca5adcb5b16d91a3e0278ef4825b16fc086846d17c1042e2de8dd481c704b455c408f8b7a19d4060849d038a17fc3d587a50d8a1d140d48df90ee605240a683db01c6023c3068107021601ac0afc15f0d1d3c56032845707653c4e187828e9e1f1b0437f87a71e1d3c4630787029e1f3b5c0a4829d0bfd3c3633a85bd0bfd3c2e2ee81290f851cc637187311a1d3c262328eba9e0f0b140fc4f0580661ea26b8c46b1ae13c0e0f382f89e031b7c29786da9dff05240cf817e9dfb1c7413786e704511a8635080709df713d467a4ef980a23bd2059c0f707f502be0598003015d3bd60198ef49def01746a84ef580e23bce690847c997b16f41738cbc9de3095c2bc469180aa022c3484eef80ba0ec2776c0371cff39fc1c94eeb8f4a17fa28ec04f0e3a1c9c38f86dd0d461a3428e469183ae1a4267ac4d919e934ee1c08d3a9c6b11ac71a4dcd9be637320f5cd4503d5178e24d85e28c73032c31c47a989ba1ea268ec1c91a393a9626d8ea49dd300dc1c94d778cfe35da224c49108913b9e20b8ede997f136465f4ee5806e0e52295c2770a55363e1a18d8e9dc7085476d48098bde2022739c2071ce50e7e274839e9bcf0cd46f34de18c36378269ec1cd1b4d21b61be8d3c8f270df43c9422983aa08a240ecee3103a21b4196882e903b0cbc19d881c9dc72174441833510413b8626c847c841731141058b689dbf137c1ca4edd807a04723d9c5ef0f653b6e2718cca9db313f427f86729bbb072c6ee4ed78bba0aea76ac16709093b4e01f80789da301941d74ecf836606b40c843f3803a04cc1f94ecd8a7e0f22765c50507613b2603081ba9d8f08241078c1c9a3b09ac1b18d1d0b293b1627a81e29d87169c1474ddb838e0522404cddb0272109c2304807900e20242694ec1838607240e388c4936f1d9c3a6497b936e043c083897a936f253c08689b69d7f09ec1554ebd818215b41ee4ebb839e1a142524eb98cce19ac323437583960dd2061c0c101861a940564eb7888a381275ac05b00f13ace13a80dc9d63168c2e544b388ee12cc7264eaf80020e526f1c22d1bc51ae634f86b88aa315443904ead808202e408b4dc980b63722755c2bf05153aa61728ea7829236ee68483669a9336ec6a44ea58c5e170a751c0f1022d3a7e6df80b08dab1af40a645e18bc20f6a006c4770702393439c86970d261b5400683e88d230e0474f80e90d21398e01e82111cc53a862b285cc9d3f11dc7124e9d8b463a6e078828e8dcb0afc3724e758b4639d274cc72307213a5e01d80788d231a4c3484e9585e61e82749c733072d3a4626583fa9d1f18a42e54e8d8146151c1e440c58b460a3a061c0c3018a1a1a744c2771d113a2e02284330239366e0638d9a8eb711bc3ad871e8f8f03942c787c69d1319fc2b681c91d0f35041b546a78d4e1a3a6a0cd410e293a1615882fa9cc7016c03e4d238716348a28ec51d1cc601c2741c05d075d3a063408d669b0f19e43068d86873f10ac1cf4e7f9b76147273ec05503c5078615881e09cf71c1c1844b5b96b60a745a844b389660fa273cc619090139de04580ac9ceb0c3414743bf811614c41df4e7389ea2992738c4f30a3d39be36f868a9cdb0afc1464e6b8bde376a670c08b0a6233841df4e698cfa0d9c733ce5d0bfd39962d085ce9b5f070c6d74e2581d216641f447779c4a1dda731c26f03c5398629985569cbf19f42ff836b1cbb1c643d64e5b8076365a72cc71906d5395e33e836a9cab1a6c39347258e4a1e242ab47258e4a33da729c4e10a41394601182889c9f14cc3ce4e4d811611dc1e04e4b89e61472724c05b1179391e137827714252586137827712c139162d087809c87138c2188cda9c830d6c1af8e3c9c7f00cc1ca8d2100e138f612582410a7a08da71dc7310da934ee29b86eb1a7538e635180729c6f1bfc35a4e3582563754719cced0291285613b826f14292bce1ae835912d62bca718c4cb0b952bce17c8af29c5f004400e811c9c5b0a2c14484c5003a07ea715c237048538a604b82369c4f151c05182369b97372c28f472f8d261cba712c49d018e06a2711c72b0d153886286806703f5387e27983a29c3b024429b83c09c37022c0584e198e021b140a44e178b42172266ec04519b915463c285509c2b168c1454e138f3a1e2c0584e11811202c26dac0451b69383e2728cda9c1b1684705c4e30b9d382627980510751381e28083b29c0b166407483e69c0713a4218839e9b6b13a46da4e01808a336a6ffc4e9073d37f6272839e889711ac2254dfb86721d8a6fcc3530c1e1dca0c7c1af036a063a6fbc333067229526fac6fb0e1d0a1e33f81c904ee0a1a1f9c4c507620fca6f9c1db03b2097a1f9c3f308c5169e2d585a69be3177413d82db05713736015841b1b9907ae1308263046207ac2694def894a19942304d9d818e36726f6c04f006601cc69083909bd705c431284849bd3355c1b54de782aa379630783089bc70d146a74de18d0215941a2864a9bbf17b41694ddd868e0dda225c12b0bb6112a3dec3350f7931165ae8c45041a303215ec2e10252) (q (ReplayFast.packedGroup 6 0x3afc2de8a671c6a3ca453542b7820e04a417082b68cb704a42ee82e1038a159c33d826f0cb63d6c4738f291341196e13782e10cb63c247bf465b82520b845088107056f09ec0aa8f751e7e196c73d86fc81c7235c0718a1b14a1038e1b082b704de073c07142b782520b6450789a5146e09ec0838de71eea1c2432f8f4e825b159c79188e9025a235446588c5119a236433d83550bba09ec30781a79bce1c2438386ff0ef2069c76b412d8ace23a479182b7122a237448c867b037e041c2de8e3512263ca404085cd0dee2444232812c856f159c784812911d21774791891711b623ac46f8f0d04f60ada48bcf7f037e04a44c6892091d33c8c46b8947122e23a448f894b037e041c13d860f0cee25dc381893f1e522512493cd2b132234ac493490b933a242a0c0c33d030125be11082c50439257e2de867503920b9c6fd8e5d1ba9253650a896f14fd23860e381bf11c11ede4a6896912be1edc4ae49a7921a09ac51a496f84d628ba480c925127a09b4480492d92de24b22b0c56109a526764d38277133928761a485651a59286e1378a08940f03c475649ff85da25e24d3c9a714792436542826f14390eae02a83aa921724344858914934f09bc4ff49a386720cdc47547ed8fda09b43f0499d84d6281a485c26d11f51ede2ee8f0d02aa183c13d87b70f49239e4cd899d134e3c444d146f791ce19ec37b88dd1222246448581bf092217f47b84a17837e041c77f496f921209b44a449439322249e491896f126d240e4a189271205250e4a1826f04d62a024a1ca1704ee28c2493c92704da250a4c8ce471f5925be13688fe92cb25944b78a8304d628ca4b7ccd3143525967d9894692c325bc137895c91af26444b3826f11ad23264b28961119e09b4464496592fa235413589649f6b23444c3826f12c53ece669892a9f6303cc21c4faf8f6a3a7421d48e791ce251a7d6ca2704d629e2473c8e712923dfc48a4fab909e0b7c3fb4a578662295a7d4c33114a90ade30782b70f493e9e167821105a53e9604f8f9c9f4719f41b34fa197720a74619477f8b460a32180c3010efd3be626e8ef89f3f13ec0064a9388da11ac54944679306261423389889f3b150411b4f9b89c613f27ccc5050759290e0a48881825604a452147ff99aa220417687fe93670cac19b8339136537660958dd89f2f045c21f4f9583b609127c9c67d0cfe2aa27c8c4e109f929b60ab815514d93e3e19b89c49b5b137477a4cbd867232f20bfc1c3066e3cac6d6817e93630cdc19589b09ee7131c7b94f8d866e0ce44d34f8b866e0ce44e44f899d9a0f6204ac877066e209a049c095012606ea7c3c01100260332030c06107613e1613d812e9f0710ec22085a10b953e061c58385087121760ed81dd10f63c6442e46d185e211b43684f7f820e06fc33a85bd1ef13df60ab81a883031834247815703011d663ac87169ec311b41768f609d7f19d475f4f5b88da3d8275fc1bf08da04242dd8f788def04a47ad8f7d11be239476b85bf021a1bf437b8ebe9efb3d6c13d88de9eb706fc09485dd020e3d840a4891d0d7a09ec7ad4f0f82521774787484f8ffe0b844274f7b8e8a1c5a795c1c3066e0d9a2bcc4c5099615e2368c109038e0cec24887630e261c5c36086cf1e5506060c086d11a953de609485dd1c650f7e1ef875708953dde335866d050a3dbe7b782d29ccf0bc46de85bd1ccd3dd619881469ea712447a94f73899a15e27b8c155066234c27b7c1b3064d2636083827b0292263476b4f6d8082045a166c1d903ba0b32795cf2b029125de2488de7066a05544bb44fd89fa14821f7c47107dd3dae33a85bb0bfd3da638986f905553d9e1728dd89ecb33b46ed4dd9838e37627b1c5bd1c693d8608685bf1c653d7e01a86a69d4f1a940584dd9820e0cdc75343ef87de04de22f845b026e0ec2618c38b070e116a302c1dd071616b4269412185ea37640f381208c0330c45ad414f821a146c33d846d0b7e053a105c6050ca61802104c20b041231127aec5bb0c6d3d6e37d8ed693eb16fc2de89f49eb32ab42df8a9a9eaf263415d4999821a26627aac60d02ae3d4e31b86d1030136060958d809ea3183c18346358f4e1e5c2de86349e9f1bfc15d4f4d841a08045fb4eb584363ad411046a78d4e02c2719ce330bfd0ade37d82b69e97008c00e80cc856f1c1415b824f060d3d2609c82d29e8f11943d949c7820e04344e34f4583ce086a618c20d0d8b2edc6188c8e8d7f16f433a86bf0d8a1e5c3d586358c6a195c2ff4c31853a30c27a1c1ab09093d06554846d152d1d563aa814c9e7f04a476b469f80e21a7c34546ad8252041c356444d8bb6113279ec12902911ab60df86ad02913cee10e81e71e730be41104f378b7a2aaa350c6a11c953cc60aa8dd39ba605226ddc1c7020e0cdc6dd814a8e031c040948f309e6b33b40a64f039e0608721d5c4fb07553cce0a68ced0bfd3cc6362814c9e5f04e4168434b86961732789c01d00f139f627d8e7c8d9b03e4789463b83860cec3b145fd8b7a19dc36686cf0f4e1eec6a5863b0cae17f2796c4711acd066e1f68dea829f18143d586c50297053c0cd814a9e57067c0c04f2988e23aea2fec5830bf93c9e1d880cb04b93c9600083928e6313ec02a873103c50b7652282dd130d3c8e79182ed05b6232a791c91705b2235a790cf2105da) (ReplayFast.packedGroup 6 0x12ec71848d591aa09c44be48c7918e255413b895893a316841fc48eb91d6317c26a8c5c86e30d1c1b8492b93be274413a8273125527464a38271150524f649e89f104e229fa494c27504ee276247bc9d104de23da482c66b04bd1db62658e7a84cb1db4482826704ca24a2482c90504e2286275fc03907253ab626c84f51cfd1d56235812b0eaa113274ac5ef1e9135266a48ee09cf708c43d14e778d021292106c02f041939be2628e5d897a14826abc0c103860d4424e89dd1d121c5c7be87150f221c5c3a286b104ee19fc0e485870ada030426a83db01b614c4054855719bf337c1e040d99aae036271bc1291c6e25da72cc155066a060a69ccd390b9524561fe80811229179634a85e4924309dc4904e4782aa0c1270fc1390bde33ec169819d83ce0bf2077c0ef0239037e7c8826281b303640ce80de8b1319ec38987150f4e1e442c486029b5f19e40ab848f1b5d383e06082869a7f0cb46b581551a7d37a632b83089bb30cfc695437386920dca6ebc0670f65373e14e8c208ba312e426285d08deb0ccc37a4db7838e36da6dfcdbf015d244e26c89129b9319f40958f651495078e73781e29b87035c0564dc18046004c08b4d0f888a343a106c0d7041936ee10a8dc89b0b370423e4763888a382231ac67905ce1d8c38986350e21232e2c783e88deb0b6c13d860f0b7a232c37a82a891971bec38288ca9afb0d7c2bb86729ad3375c31b4d4189c61482698c6371b0a3e8a696cd8506d1069e2488dcf034d349e6728bfe891305c4244461d8c3a18842694aaf893a12642388aae9a4300fc6cb4d09808a10b466d4ce3893a126467143c3806e2ffc39983928123127424c80910a6e0f0a540ccaf150232d267ec5c119c133c624e849b1511338e39686890e6e1c741de800307252ffe24e849917fd334e20b841d168932d624c8cb2936f126424d858f081232d44db83e2996b12643178409092532c624c849b081a163c6588396996718bc2494cb199de0f8a657c49d093214c41dd4c8f893a126c70f4bff81160ef25f6ccef15252f6e0be8a93179b26dc24a4ba182fa1252549c499093603941f24a85877a2a0639487648dcf1a247044683835a1172115c05107490566373808d0456056434343738d060dca1e0c531078101c60178070845307541144a6f838a01bc74a406780ce14341d844618bd61182535c9eb0b7a27b2533cbab053a309a461c5a7051522d67ac85c10b7a2a622d4c5a9116a16fc46145a98b8216f445945a58b5216943394a53883a108c5da459f8b3e16743394a518426332a527c113022a106a2b0c0c719f9156e2ad85608b0f15b42c340dd83920372525c5db08d6180a51ece7719e20efa518c1c900de09c406ecde901b9277613b88d8889b04ac235844c8cbb342446c45898cba16224e7cb7d053a2e124a6cba117fd23d61728dba8087010c707426d84da273c47a826b13b924064a68900945f14243394a0b9db214824fac9af0a5127ce2818218939727d44f948ef9bee282a006c58f001923b62b6856f143d09b6477827704da23b2477c9cb04de23ba50dc3b51f32098a4fdcdf30056106c02d826293e727cc2e089fa93bf277c47b827713ed28560e4892094230e241c283d8941f07241b44a0b94fa0cac5314a019bd2036a4fec4c50b9d27262718521098a382a4d7c2191357140c29049a7898a1482030c4c500c1245648a8cb1196e108c5e649a1883e32ba4cec48b0b76331a4c9ccb1196a103c5e64991869a26362b2864c8d4302e40cb4541842614a2106c0510b06135410686a08a0f150428348e78a96239a470c1c511c125de1708f3e92eb15cc6be43f38bce0fca4b0c0331dcd252e2f78f2e878b18841e240c3810a030a2f0c49d0bc1251602e8f1c862f027c18b80f902e501f600b801f00f912160d984848ecf1d9c3904915922a2f3c20e8bc6922b108420f8cb28dd719ec71a42298a6e1bac11448e9922a23a2493c9d713d60bc44ab4919923223623cac8d70cfe071c72c87948a0f141c7784921923235a248fc41d0729246669388d6922f2e0c5d1817d1835104663c8bb50822322a48acf4d1a41244e26f8c8e921b013c0288bec91d7137426c8c8c91d32d646718be480eb11f4019807491cf137469248df8cfe35046b548dd85c23de2383c67d0e0e0daa233c46715262a642348a9e826f19b428281371f31236e5ed840d17a9236633f836a909f3eac178884e8573177415c48d78cfe161a192c22d02ca0d0c19248cd845a0d14121467189ce3ac204dc6710a8208dc7d2809b0375232e76b819f06111ede4d3827712191de61a4824a8e0f397410546fd9cba3c3237bccf90439197e0ed8240811f0bb423585db0256023a32dc05503c917f638986f9055d162e0958f351ba9038e33380e31bba250a071c0e31286112617a88fc834f12442c541a388d63762096c4711b85038e2b389270652250c19f8349025a038c0d1896106aa177416d844912a625d44c9827b0c1e19d40d3444985b609bc78487b6834707140d185fd1e4226ac52981070cea16f471a8a4f1e5202042e68449149517f60e2867b04de266c4fe8a0b020e0bb40aa85bd1c6a280c7948a01092217f469841a38ace0d5417085dd0cb6197c4e489af0cea09ec3078f3f0dfa1bfc383877503460c2232fc2e1038a041c15b8a6f0cea)))) (q (q (ReplayFast.packedGroup 6 0xdd2010c0331031006600c80211bc2219200cc8a9003201ec24580210af9006603d88a10b7601ec26784bf012a1724014838500320e2c08e8cc68327182c30486da80f7025444640258bba0b7c2ff4021812a223403d8335070e0e2c2638e6b099e133417f8e7b0c4e22841c486750c1e0d4c2dd8025004221dc1ac868505b23dcc33985d50fe6064c3d287730932224a012c60f06c20cbc42780250392071c3eb40258b7619d401283671a621c4c24587a705223daa19ac8a1012a0cd441484cf097e01ec2e482ff004a00a400c83870716047c20187fb1cd611ca16cc2d910a621021c4c07b11510cd603d88a9012a0cd4248888c866b025419a8805066a0e2445086750c1e05541a98095037e38c42448843115612741ff4489812a38c40df88a1004222ac244849d0e2e1f9c0d44335866a22842dd86750c1e18dc3dd86cf0f721e9c0aa8025131e1fdc31d85fe80f73b9c03d84c7812a0094239882680f70d4c4498613110e057424c88a1070e0e2c735880311361f8c428867b0ada030403d446985e2071c4ee4389914202541c3838b0bb6177470b42d98ada15cc4224291870e0e2c2ed85dd05b1025604a88a0832700942ff85dd10a1034e26c8cbf09e61f2a04ac09505221a044478387071611c434184a4812b200c0128827071221dc0e3867d06a204ac17685db09360a44012838507161a0425080950b6210fc0808ea91bb63724194832b0d7a1b0432487130c0e186c1b587730afe219a04ac8770cfa0bb40e383510256176c24d80251baa38d479987a50f5a040438c836b06ce0ca41958095032605440b2869901a61f7a1c4c37b052322a41c48357004a209c26784bf099a131c3fb8291102a18ec33a8f0d0f4a11c4403849b0e7e1dcc6fc84688e7f15bc4064291852207143f14291852221dc3bb873f0b7a19d43fb8025104e133c25f85cb070a0e2c21f81011c6a11c4447473f8f6220b2148c7f7099e12fc2e58dbd0e261b04148873e8eef133c25f85cb0eed1fde16a88fd0ffd1fce16a88fc88d3183423443898712335401087f305da212a1c4c4cf097e172c1c4881510961fdc0104389804a133c25f85cb0cea20c41c485db12be399c3eb4389804a209c26784bf099a131c1488471100d0a4619c8675004a0e141c48e670eee071c14886350a963b5a3fbcdbd0e261b0439f477780520e1400c838b02ea3e5a39fc025070a0e2c7c0843f08e2040445c812b1bb518ee26784bf099a131c1c3838b0bb617744038e6b0fed1226178863a88d30e241c5848885230e1c1c585db0bba0a421ffc5730eed0b6645b8e6b10ad009623283870716009422e81ad1862199425241199e9e1c22084c56d1241009623284cf097e13342638025100e042474082d9117211b4458410988ca00a41c2801907161cfc012882b099a131c25f84cf100e00a41c28019071622c408c8109199e2f541ff8bd0804b119442d802508d1216e2328e8105b211a242cc51b19d121561258245067e08da234c80308d222323f3c0c10fcd214e2b788ac909b183433c8636907f1b7432d483982ca0c7a1f5c49b09320faa413c83910ee00a400c883f068e209c40181171e2d20fe41c8d2b10ed20e63f18c1904ee226a418c021107d1b9e373871c903f137c71f481b9a0e0e5240ccef300e5202e23b8e1c8cb713ec32d4403870a0e2c2018cc517c2103c66447fb903e20c437a881a8d6716f465c46ad838a01bc75945b78cf603042b682750a361aca2d4c2c703f1122640584890ff515f61c4838b10ca122444945258aca092a1bdc3491a5500863f188770f62008216cc4cf097e0e141c585cb087101ee0e28f0a8043008443b402580520e1400c838b0e7d008603d8025104e0b646d484cf005213346958239069215f40b98627004220e216ccda9014e133c01484bf024234ac47e8ebb065208e41a48f6d05aa172c232857d05b205541bd88190d5a216a1bdc155070a0e2c21f81c1049a0dec29286ad10a621642db88548a4b0e141c5843f101620544ce898285b321343fd886b1efe21ba148c81b1cd620aa03dc29110720b645088291099e00a401284cd1b5234ac11d857d0c4e05cc010c021097e131c00c88fd039e1a1403d852511d207e478385a88afb0e241c5857d090206d43358260917f19ec459c51b14dd22be5c88477171d16a6163825a85230a440908da905b2216443388c10dea22fa16cc56514210a460908385071216a46d483d90052133c1488565115e21bc42d849d04f620c401480191032045c094810705b23dd45e045a98cee04841c28629099e00a401084bf00320e2c47e8ebb022e01e416a85cb08ca10fc2d48b79104e18a42d481c10922260c4598855020e3de25bccb9d16f2035c65b41b19ada36940d847bd821e17047a9473f822e10ea2dbc33502aa183c1a986770ada030424e84911cb21ef46b486c90a9e1c1439f87730b6e36246b68ebd09ee08a2773c389071639e276bc0b907b139ee0b3857c9c630e1c1c581290256385e42a8e6b1161347e68f8d1299df03143da80f902350fa667783e897a73b2c1314a8384d223fa53fc5a507f1299e71383d894330d0c5e945458a8a0c4c11b49df94ce318229cc5390a7619ca463c8c704ea09cc467497d89ce385a4acc5630aba134a492c2731249254e4e3810f12a5235646a895892ab) (ReplayFast.packedGroup 6 0x13ec65584f71949148e2d3828c8a3b150c1e444f98a620e0426d858f1a06154a27bcc9f044a3282264cc21182a307c5f28c1b182e074c11244c18f6a1954691422589b614c41c084770b1e1dc425b87370d2608920b6c16d005512ce5c38c4302fa2e9a1e3c3c709050a7e606829f174512c60178dc2846b08d40b68d8c895f0c343da405f80c6017c0dd448981fa16b473641598b1e056223dcddf02620fea0c2c1850375111e223847b17ba10745e8447b880e10245eb444791b62f8a201c2571f390ee60dd816319b10da6217897c86c7269c2e4420985aa3b1c1048b58869b19d47ae40b38b4a02ca190c18519b102b6005800501590bfe26284bd0a450bbe1a382fc8407080c28e8792834300440d042e38e521d2425942b5888a343c3978e0484db249c17482e312f109ae01e811684a73a441e4424f80e61ae4088422785620a32112c3c10016232a0e8c5331a0106c668f836280fb071c03e41838bb619ec42c41718fc616e20acc0e5081e0f9a099c5e702661172063c5f9071e1c8c38f878d0d1a12c203ec12b1d51014e2358d80804f05c42668053017e225c13780270ade093c194807d018e208203ec07d049e0d0c0b88053112e009c26680bf04de15bc127832903a22294439888510c220043e88677142a0a1c507849d0c1e0bbc172854f0a9a1c3c2958d1d01ba1c146fc8225005e013c058822702b21a920b8c027101a209203ec027102a2092029c027112e093c3ec8053069a1fc2029c80d04d61f84266856f00a61c543c888d70a961542029cdbd0fa9009e44b8053004e1f943ee849d00fa1fc433b84cd0ade05c43d281830fb61bd43f7418383ba076474a87e90faa1fbc23585db05da3c320b8c1dd03b21c146fc8de704f61f6c74a87e90bb61fba03ec7cd02ea13342b7824f065207740e88629069209ac13687e10992237c33f8d7706d2122426a87170e1e1d143768d9d12ea366c29b84f31a0209fc5d24027849e009c1a4889710e6133405f826f0ade093c19480c6804f225c0298171099a09bc0ba8027002e01f408b81b1102d01f6266826f00fa060c0ba8027002e23f417a811703621fd437a88108363041c5d1418382ea134401384c1002e045c3fc85cb10d2041c2de8bce80fb133413784d10982172c03e883b0b7a30820b8c05302ea0d3c12740c7942a12bc143405380a60c844524053912e19dc0b882ff099a15bc127832906ae0cfc135826d00a61f943f587e1093a031c0ab860d091e361c1b481b10a9e1c5c387870d0e8a1bb43b9847b12ea366c27b818280a705c4029848f1121014e26680bf0cee05c417f856f049e0ca42e987cf10f221ec201849d02ae06c41dc80531d7a094c4c787fc84a719dc266856f049e0ca41ab86c90d9e1bb43af87730f7634a423d84f70f5e060e2c985e280a7055c26680bf049e0ca41ab81d10e821d1c3a186cb0ec21e5c37886c70cc204140c1847b1a96094c02984f9056a02ac2c984470bc9174e26680bf0cee15bc127832903a228541438a0f0a9a02a405587170e1e1b3c35887450dda04142e98d2904a6013c6a186e90d2a0dfc75e87d2902b0d34127480d868e093a032c0651d911f7e3ef8190900f058c0c841a5834a05322b9c60f0ae5179e22d87b30bce0a321d3ce3b074d201623884a5035a2ac2401c34d032d1ffe02280f3085a0472282c505145d1bf617386fd1bf5006600c89588ab700642ad45b9803216e23b6c0190ed9187600c861c8ff700644fd47f78032293a0b1c01902c51fb600c8d7e8fcf00646e641eb803207aa3f1c0191a891f7e00c8db88f4700643d147d78032346a09ac01902691f2e00c897e8057006401544d38032134a15dc7130e1e1bfc38282ba8f7b273c5cd47b98c5e15523bbc25704891cfe6e78c0a81a70df42cc80d28d0706dc339457d839215f2202c33b0809197e1a28d928cbb0cec6d741a38cfa068a1f7c5e707dd18ee0e489dc8837006412684cd08350ade19882b68c6f123c7aa461385b63c3a0d1c2f10345182e16d8f7e8bff19e473343ef898a0fba0a7c2f3029d178e0ea8d3a8aff0d542f1420597ca30341028b5884d713342bf826b04de21f22bfc7ed099915f6135836a8993009c00b81168913041c3ea43358d023452127c335049d100e303860d0c1e2172113c309044e0c2a127c403004e005c2648489105e0cdc08b8817020e093a264c3390af9093e26681d903b62f145df824f1779100e2018d2b1106133426884c103b2076c43f85cb0b7a32b464a824f192d100e69584c91a56220c201833d104115f60ec8c0f17d213340ed824f18051326244881c80fb01f4264457382aa1ef2159c1cb1b4d089e11382b28993130426485230ae512be05384ae8ae70764474455181723e52267ce9508e504260e4810885df0bbc51844cd907a007e6f9801f0982076400b84fd00f2131e474821d106912fe083806f029512be2a58f94864307740ed83450641122605c865e880b123c426440383ba076c1a18838866b076c2b28242857737a415d417182e20cd21ffc1cd03210e2e22783b4871315b41484387895e15421c2cc19080a305a1bac4d918390cd60ee81db0c4a0c9a136c1c303821f82132c26504d90b7e49e8929124a23ca09fc13f02862dc216ccec106c50a4633f8e86812b231c46a407b838e19746ed40298682)) (q (ReplayFast.packedGroup 6 0xa5460547e59306041c4de45438af2167a29fc53f0a850ace1a382b28fc314cc5fe42e385c62e8a152c2a5184118163028e6a8fbb08b41a747db861a0a3a15ac2b5182d1f6618680c48c6f041c31b473f8e7e2e8a3cacaa913121e5453d450b86ba142a3a1c0370e851f5602e8eca870b0e145d147d38faa1f4a134c7d904d209d448447d99292099c51a47d58faa09a413a89068fab28cc13389468fa723dc4fb47d18fc6098a3d1c037170507c60f887e68edb304c5f2883f0e39014e33e805280ef005403b47538e923892029c2f100a515ce1998572804b19f401245b99be616e22d5c4bb0ed907ae00f81ea878f007c3d142358b561d4a0b7c16f078d0326064823483c7074c0f141a7837e069a3e7c0331b091f361aa8e3684530e04114460599f607cc3024687837e1a1a167c9b30f990b3616782cd02691f366fb8a7c8f9725e408389b48f77091418682368cb7102c32d8cc2861b0914186824a8f5f0b343f6479f868a1ed421d479b85ca26223ccc01d1aa11e0e1a282368f0303e40dd4771932e27b419d89d68ec31d844e143f385120fcc145445f8f96117a3b0c9ad138a1bd44d4409f813e08da311ccc70c46330422345eb8bd619ca31ac1c7067218d23afcc0d16ba08045f3475386220a2a3a6c05f03ed0d9633e83648e8f2bcc6ac40a59d9e04540d980a5026908261048c4487f319541fc474380722df21fac3f502350d6e1ad81ba8e8310c42e646b78d6e37aa397c1bb063a19ca386c067075a3b446ef46f19bae3a52374c03917451b2e0948e1905791b260dc855904c51b1e2f182d28d7317bc17c46b79a221892352ced91a2d180e33d86028d37137c4738c908c3f138c31f8a0a8bcb0c9c30f85e488c3140423045498cd215242f146258c4a3c62345c59f14d1189e24186268d0f041c0c045ad94fa16f453d450b8bc619ca00dc01b0b5913366248c23053a2e9a1afc24d099a0d7c33982630bc6142c0fc46618ce635642f181f882673444099465b883e111a311c4470846331a29dc53b0c3e134a2d6c0110b5917ae6cf85eb09a517ee4c585e992e61bd44b645e7928224fc48886f51239179631184d281ef03dc3c045058a0a0ec22f1c5ed0bd2134a2a1c5430ce5174e06b87bc8b87271c4a989828b53142c2d445ad803a1fea0cec19d05f1154e1fe8e0a8a6f136473f44fb89b23bb227cc9ff14f512de6ac81fa895f03c4015447782ae18346b44445888a043408788c4888b234c08388e487cf0314145813107cd0e0e3eb864685c70a8c610422789960a2a0f2c61d090101561ea83cb07a6092c12282e31b76079477b807f03fa01541cf84af05460a5461a40559bfa089c21882a318ee322c63f8c6d17f62e6c1c0808b02fa039402a81d31ebd089e0808dfd07fa10f414a822718f22e446328bf118de30b40be803506fe01540e9808b061a168c058828f0d4a0384343422781ca089c5c98b8f172a2dfc5c68b85088a11dc18685a307ca0a2c3a982b10d36196a113c0e5006a089c6388c7317de318c615814302fa0c342d1811105161adc158883e844f00d407283830116089c6348bf5185e01540e9830d0b461a2c14586df0562196a216c17303750f9e16884ff0a410b8e17183c1842e01fa171c3cb05c607940808c3d18860f541e98b870966311c01a808b0a62384a171c3cb03ca37f41fe8ef7007e3124721842b07aa0f4c61e81011876310c2598b87188e310461f8477006a022c22285ad1d4d089e0be82e31d4d07966fe807f042e07941138ba7086e3122113c1e500fe085410b8dfd1dee0f2c61e83fd07a62f9c61d8ba71886311c0e984fb085a089461f41e59bfa079421b822707820f2c63b43c1844e0f041e58c7287833bdc11383c10796318a1e0cdfd03ca10b411383c1079631ba1e0cdfd03ca10cc11383c1079631c21e0cdfd07fa01fc11383d50a6e08540fe85fb088a0f4c1e5858f17de2e3c63a8ea50f321e7c3cd86dd0e921aa43c28e7d07ce178c3dc422787aa37f40f2842d086601fc10a83fd1dee154c1138b93172a2dfc5c88b8d088a11dc2c785e4844f07942a98dfd085a10cc29b807f042a07f41fe8ef707a612dc1138c6718d631942fd85310b1e3a946738e4c844f0e041e08c7d17e214c426d862f03a613ec3ce8d010f0616342c886dd185a196c07882268783163c1e08c8317e614c426d8f9e8783163c23b808b0bf611142e983e3052e1d4c3a687490d361cdc3cc8e1d0782170c6038bf9186618c432d8c530562179a25bc381190231a463c8bf5191211142c781d309f614c426d86d90db612dc27c86a50dbe1a4c73e85e307cd179e186880e8bcb0f8c3a5872b1a1d154e6fe842d086e10cc29b807f042a07f41fe8ef718da322c63f8b9b17f6321423b84450ba60f4c5cd808b19220f042d6855283cb14dc03f821503fa37f41fe8ef7007e0f541e983cb176a2eb45cf8baf16fa2ee41bf805509f614c40f28bbb1c8610ac5d98bb1088a11dc72685ad0ba6154e39e87390d4a1e0c34d86930aa639f41f285e384de02b20f2c53103a60ff4317879d044a136c6808783176216342c886dd174a079407e82268ba711dc25484ab1c9a33941f145ad8e521d241e0800b07c915466f58e268a6f37f477b807f07960f4c10a8ba3086e0ff45f28ba3085a132427d8c1289ef32746498ca903a6) (q (ReplayFast.packedGroup 6 0x14442a582d5033a0ca411f823b0a8214a42908f9104be196c16c83590d0a0cfc17a8a0b11861d84303846108e233c413e85af0382174c5548a47153e298451486770161118623288b501022d6c2bf84398f46308216cc943184216b416c87150f22250c3ca85851e6d06760ce83d7048106766958047013e159427082d5047a1484422865b18aa22d4238819c813f11843d88565008e13842ae83cd0a5229442908f911ace131428086631ade027c11d825f1aca0be44a187b3183211ec21c8466813f02e40e6824119ae07ac04f44618aca011c230823b09c214842628ebb14d213845288f9104be148428084c512860d3c61088b5018610e417c87b3107a0fea230c5651a5611844a18845181d118602384e10a4215947c88a511a560b5412f86c9047a08b423082cf033b067413e4327869e0c9c17c43b988e21b5a0e5c347048237740e5866719ae098c04f43278a761a0c142832686d3138432d8520830718f43208a0a81873ec42204047808e34ac1a4833f047e0ca434287b106b2152c16a83690bd2131c30088e9057e3aec2328471018633ac3458567106a33c413e866f030601bc0838b508307261c4b98989130a09d41a9860f030509f646888e3020e1c0a061c3b902021c0c33787f10d6601bc25f8b4f0d7a1b0c35f80ab0e0a1abc44f8aa9113a29846f386ad04fa030c54746b3930e262441482750d651fc64c58aab155a22fc550466f938a25444e089c30cde26fa381c8d1126e24ec49c88e3126606fc33b8f628c0323c44f489ed132e27ac4ab8f1b038219dc2de8e350302279409689e6898f131c2e6808111d20afc1dc45e9808e1ec4695823f06920cfc1b482fa898f23c44f489ed132e27544f18677038215ca1b4c54b05ea1d84695832905aa131c75d846508e233c42bf81c10b5e174c4c48a47151e0da453045d38d7e17a40838a428b5f07044c58a4914c62a441b4c10711020d541b4457f91a224ec487860b1271131e17a80810b9a3aec23983f30e7e2d6c4ef85d3088a179c5298bba8773180439f436981823cc20cecc0f033a2e22139c41b04b9067606b8b5e82d309ec2bf40b18ade1c0a023c2fd0aca0674263823f043a02c4023823b047e0ee2058c19d043a159413984c7109e250c1b485cd086a20fc21a83fd06d2087411d823f02d205d41e680b082d30a8460c823b02d200b460883750fe20e4a139c2fd033a08ec11f8565098e0874139804707730be40b481ed039a201a139c19d043a2bcc4278943047608fc2b284c70a960b543b883fd05f207bc0f682c704e610a42d78175039a04540b083b9005602740584273928630644a1879504e630823b8c8b518410cbe7608fa2833b06742b2832f043a23a405c82710ee2303a197c5650a96067416a821d048223a4111832f10a1211640c88ef0a7b073445d432f848223a4116832e833b211405c8845039a067429e8240908b06742b289431032303a29ec53d013d09ce2fc8c1c832b073404fc1951a9a027a138c84504e224dc139892290a7214c4c9485794e62a5c13b893090a7102c4d0447b898a348c23d47cf800e1f3a428c9d713d223c429589cc909f3c0c17e484b84ee2912422c8f113ae09dc4f44843857e38b214cc299181521062a185ce907f0ed46798e20907b0f3432a483b858e0be2114c22910011e8e06b8b9a84e309d41388a7880c3019c1e3806104b902c660887a3016116be00c82a105fa158c1a781690a76011c21485ae9073395473946718ce217964aa86c705f105b60da81af032105a617c82bf03da07bc1a78563003217940b4816c8d0706cc18782d2898f0764263431b94ae26e2160c2c105860c6c34181ba906b2ab42dbc9ed1276262c54885b7155520c67c58a78905f0cac4d6455b8e8e156a416c9d713da0ce43a6479594522aa42b78794863706ec18d8824901704d416945898b12207a197c32f0e991d663ac844c8907059c241466f8cea22ca1c8cc2f1c4a31e2058c3910e3a1c9c39486ab01622e3c5c88b9510162e02058ce110162022c60245eb8cd219b433785ea86b70d6c146482b81ae28f23fbc4351c151e6e00e80cd0c4513e627c82e70f3514de0d787f703210e1e1c983870a6d1d7e2e285c709a5050e4f5895708d6279209fcbc3028604fa3a6c8f113ae278408489e888db278c4ab846d13d514263a3874c828b019c0a24205886e0f6209fcca3027e2f2a0ffc20503fe1d7a168c533180105164a583ad1da214241684143828a050c5a94829930e146c4c445b780de07142db481f838e2362408c051103d0bae175881113d5209e14b8c0a85d70ba41758988904b188c14748218cda293240cc81914fa0cf44da47ef9bd61fba40eca7b0a3629e2197c9ed13ae0cbc4ea481986723e3a40bcbeb1cfa315a3c0c2c1061e06ea15acc1317ca0ad460545498cda152232dc4b917b115e614785791d850a961528ba28c4703d43c043b983b20b141dc44478c46111c210865a902b2534604481185da255a3eec2450fba092a406c4e70aca34e2400cbaf18ee0a7461547f18e3a1d243f847fd8c3214741ec47fb978e101c5e447f985fa09b460647f58efe168c1adc0f901ea0d6c14542e385c63032216c35906da0cfc21647f19826305c75b8c0a8fdf3b541a7463791c218da3f6c44504ea170a3f5c565048a092c1a28e268fd3) (ReplayFast.packedGroup 6 0x2bcc0c245e59d62179219ec33d0c6d0e1e26a8386885b0d1c216436389c60d8a0cac1fd032912fe31e87fc85d30ba425f466f85c21b2a302c60512950ace05c82b28cbb19ec33b8aac8cab06fc0e081c3119d104620886551776102c63f4655881210845d846418442189e27089af044116066e083a684cf092c3c18244822324dc513826713d1002e01a83930e4e1aec11e800b0221081e027803309ba3b8410384f50e3a3ab477a80211a921b742c081c511ba39ca30fc4d90f9e3bd2300c0511c4638222f5c26f043917a617c82188bcf10d42f1c0810ba732642e640f78b4203da2bac66b1daa3b322b4c5750ad1139e74b805b08f1060e2738182836f09bc74b81b719a1169e5ae8c3b10223122160c5a7058116be2998d0319fd16ae08389988b3b35e43b74249814e088c1244201840236b22c7c5011a81162e01e8a3e8b13085403f4585842201fa2bfc1a1036f015c00881b703121f222bbc7b51d290fce3da8e6b07e50a961528c0e8ad710d476e40d984ee036431d45698c2e360a0cbc0b9032e200a2b3c7e31f39065e6da8990817702ec0cb45638e860e522aec767072911e610d807e88a7051473543e9972231f46328c7b041a2d921adc1fd00fe0822181ce110f163982160c2c106b5000e2c7800b000610341f4839482bf121c229414d860634a2073c1c708d6176c1788e5e811b0bc433d85db08d615bc05f81c506ae04ac24d84690a561c4c38b870f0d821d5c0d48773029a112c046847901ce0c0c035806d02bd156e17885888a8710a40404541803212da1a5cceb086a0d2a29dc3ed100a12943348f428a4719cc16188c289f70d541a88a3a89a310cc1ec44b7868e092a163c673058e12da267c9c314f62a9432e8aac898f270c4df846b12a1114e41282d281ef114c07b44c186fe014434f422583a60892006c531001912e61ec8d0b0a3a191a17fc2ff1c15111e2238337105d12be2b287eb07b111fe4cb89c30a362702129c53304a505860b089e288ef39e40b944639f423242230c69b1a49115e25c89fc88ab09a423140f98b4603e2223cfa91369094e26d872481f7006412240a181f6028423f825287f7135c26a8c90844f0c3411387ba816702cc7a583fa882f1ac406d437586ea3042099c7b302650fe6760894e87eb0f4c00c411d80820472101c4d904050f9e33a82d8847b08f4774431b8b8a18f4320855a836f06dc18d42038066080a00fc01f0fa105ae0b583f48783007c2d543a783ba12ba1b1c5a307cd0d761bf83a686b3190c30f4327891e11da112c40904490c862718362863706ac190420389ea080a16cc46b0b150a162b4856b0db1045608a81130055031e26b8417018d03e6146828b01f2353a13ec1e7129509a633285ea847b00dc74f41cb93620c6a0cac209199607fa0b4c623051104d6260843c81771b340c8404783d21f9a00cc0470782011c03f8047026a08442b2801906b225540e5837905ea0b540ca832904760dbc19f880d08ca29a42d084d109ce196c1e681e50b9a152c3b0854308e233c412e80bb04fa16bc0e085d314c2291c5368169153d06566958135804e006402382110aca08f41eb81350476139c69b86710cb616747678326826b009c2b28019008e33e40ca83d7079a139c108823d032e206417c8eb10ce21734534813507fa16840168b89189631445f48c4d184a1a44627423d804e139c45e80590ce108a626782f88033006411e8229068e1a82114c047003208f413782f5045234ac19f82890e7d08a6023801907ae08f413782f506b208a413481fd032a15940718d2b04760dbc19f85230ec220543628c2913be13cc75d84650afe0f3440087bd006e13ec77e8392847b011c137803d0f62045a00cc22912860064023856505f20d7411e8343050a1cfc3da843f0ee10a1645e823f8316061c3e4423d8aca0b6200cc23d008e0de40138229042215944a1873f05f20a141e680190ee2195421f844108e211ea11ec047045215941a783d719f238f2114c047042208f411d825d00ae22f412f8577003e09340ca83cd00321634137823f05ea36a41448269102a1b1461484f3045108fe0238211047a08ec12f825d035e08fc0da8057117a06442b18577003e00643368565064d08f6023821107f200ec11e826f04e50fe6023856504220fe466b82630cce377416cc84505b10fe6120822d1a560b3c16ccc550b5a303c16c85bd127209dc55442d9927629f413b8aaa84df005478942699226318426b8c5c832b011c3ea8194833b17740948f32832b011c0ca8565033a3a0c77784710ba106761e6855d008e01740ca8079007a3a5c67c807f042215947418455089e115c21f8447093e128477782691f0e06743b8898312021ec417a833f0bce2a643b08a41056e296a134c4c500c22f4c6be822d036a189a117c22f04e5072e05c81ca833b0904720872f1c790656023805d0aca01e400a803d0ac60f3475d8eef1d0613147c182f90de233cc1fc828e82c32a5c28d8a9881bf150c69b40b184d2274c4fc826f11f102963db892c813f286c06583ae80c3018403384b91e4d011e023809f0162073445d80b90f621574013856509c20bf417c82130bc614847c884c50cb6097c4a18c21116a058414782d303720f3405240b18172157411d819519ae150406f409f808e027c232856509c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c31784db15ee0f2c24e8ce115f5095e045849d09322a1411a40a1844a2c12032c44f075e02842508064846f3b74562423589322e82112c3d3044908ae5ff87331dc9089657b822b044a2c1c01b84df079a0e5438e872917fe2bea115c3d7159508961eb8b0715da07d456683fd165210842048ad9164a03cc1e68b2301162ffc39e86ab09623b7455f41f5883a2c020f7cedf03db341c64741e3883a108c57141d1893a126c11541b1981a2e1c5ae80d7187230ec77c8c46832f18ec7bd8ebc826f0724500411f83820c9a04ac0190495020e2e6801f916a2eea006c00d0aca007c1ea83590495007e6f08565001a0254013837b0d0218f41ea83cb023e12940d581ad035e020c2cf85cf0736007c17c82fd19e607ac0b88137032b0ebc1d6801d018a377a09bc02705f20bf40b8859f0b9e0ff409b863f0a4606544a182b4832b250c60c417183de07b43eb82c6803f18f40b8845d049618fc75a859f0b9e009c0ca8569003e1d7c0fa835e82e3167c6da863d004e34840a280671c2a25ac10f80ff181a05c413241379b46143c2694083823e00341ea80951bc215941bd80830b8a18f46da8c99026e0bf412281db0a0e1bda09bc1370cda116c27c84b3098e31020cac26504da328c1ad81428107003404a868107aa020a08fc00d07aa025434084310107065c3c5400d801a0ff404a8cdb002a3264040868107a6342c75c872f082100361e98083001a0dec4b586810c8e193411a82f90999020e3408647001a0dec64c8095004e185c02280811b8206843ff843300f209a404182f9032a0be44b58c410442050a041cc9903421a040408095008a370401384330c8e185c3ff8269075e12940d783cb06f600344b586150706140c29481eb05f2250c27b400d8d02191c30a861b012a009c1c18d5f19320744281800d008a06c2006c1d100aa00340fe8528801b074429481d10d02025401383830a02140c1bd864d1932191c30d86150c2e0ca468583f909f2003425287b3035a06bc23d86c703d610f413c8943023d00360e883d507961a0404a80270706140428182b10c8e186c2768eb901061ed43928015001a2db45b18b5716ca2dac1128b66810707441ea8681012a009c1c185010a060ac427686470c2e020c5ad839b084a00320e8c6810c8e0dec3268c990c360254013838309da181c1948eb91abe342c31481d1073613e40f186830f6a1c9421e801d08e208dc1d7850e846f07cc42181e5928630320f1c02703c6008c166880b03de0bf20f1c11703e2250c39f41d187f2020466d8a73137a222452d898312622a5c445801505ca041c13b87251776047c69f86c51f4216441fd81d08107140c3638e95035a11cc252400d8d02191c30d86171d72342c3148245199a3a3425084c9121a003453286e30d52078c1338579010612c43de41e394ca1b843c286e3049a16e407081e3096a12b42ab81e4801b2fe45bf8bf517f62fbc5f884db0019078e53281e30dc61dac11b8b95011631ca11bc497092622bc045817d175d079634b87511e3e2e620d8ce9b1b82202a08fca73152a06c452d409587323264040811f0abe13a41bd84e51d720e741cc8943012a006c03c411f8abe1a0427486470c9a079411c861b19320e741cc84bd0976095c11b80230fb6047c39f425783ca0dec1ce839909ca095c12a80cb0d2201e410e85ab13ad095e1cc8c990102157c2748eb904c61a04323864d0e7e0b8c15f823483cb157c1ea8244833327bc4f889d91c1e23ca04acf3b03320b7c04a810d1775066679d892b0b7e0b7a0cbc565048a13a434085651f2a149431f81991afa18f40f284e90a4a1a0431f81990ce6095c1bd81971bfe2724474821d0b5626544ec86bb13b6123464345ab93d2065c478895704ee02042d58ba283cb0f2c0f2479599be1552269caf309a503de57980f6836f2bcc0db418395e6060a11fcaf3047d057e579815e8a472bcc291478195e61e02163caf3058d1e2e579884082d32bcc0b440b395e602ca06fcaf301bd1a9657986a48a132bcc284478395e62092311caf30c4514fe579853e86b32bcc1ac468b95e61a2a282caf30a09017e579805e80cb2bcc032477195e61f7a3b3caf311851cbe5798a7e81df2bcc077472595e63b0a381caf31415024e57980928b4b2bcc2d2459f95e6167a375caf31db11b9e57987c88daf2bcc66c467395e619ca0ddcaf30375198657986608d97109c190448595620fb424246c380de25e235fc2eb0d7d05ae0118db10b9e05ac1e4457995e615e4011879a8d7f265c4f588f113d227944ab8f1b03821baa160caf3018a3d2c16046bb903a275a301c5dd0d6633b430146b3837e3cf2357c0130046011a117c013045d1ab61a1822d04851a7e1a1831e8d370bc47d1422f804608ba023c0470b7104460fe811104ea2a0a348c1fd00fe23a2005c17d0015080602782008d0701147514671891e183438887971a95042e176810a8b3b2ee45d18583176d0c7e116831f036a167232ac08b0a62374222fcdb71bb50fe632a88e107f109a6134845e8c7b10ac732424f80620504127457f930601bc2d545678386395a16bc2d704f60a9a29ccb6f1936327465386e71dc1134e26987d70a72192a001c4df00050c6e579857e83b7076c2b341d983b20c6a31bc361128514ee3408d0a831311c429d41858312) (ReplayFast.packedGroup 6 0xcc00283950e3a1d24003c0650122126424d8afd07ca07bc0708aef023a3a741d6877e800b10040c24001800200140038224800b00040028065093a126c01d80a1036e2d0457280f3004e001c1d2804919f200aa0dbc007191d06162098b3e800f0614103806503da0f3c00340a1830a000410381b7168e028420f8b44836f0614000841901422c0a0c2c00103ea2cac1348c8e800307d400081850e6a1cac0db400180ca0f3c0f682070002001e344871d03a2001c59b41d18e5a1cdc24e849919c612a41dd4007967a2ce426e8413071d000603283cf093a126424d81d1056a0e941d180070002129c1c9871d0e520ef456085891615081e002820700ca095c1e78b3484af001410381f5164a019412b83d71685095e24e849b09ba32bc6718729074a1c74792420783ea081c12b8abf03a209a63968737030b01941eb83cf030a2cb212bc20703ea019404883d7079e2cb45918caf0e6a1cac15a8c8f16123b8c595420784ae13641038c8e84af2c0c0488237884e3832103c06519c60f3c57d41f587aa0192002c06507aa001457b41b7991e09a459541839ce62b52004c3d515b1001624e84990936060c20081b707ca0f8c0028008836f127424d874b0d261cac39183a3074a129c75741838306101c5a28183080e103c1fe81f503de1d2c39581b683eb07d40e886890e3a3b840488b49163a138c5b941f5958a2b8c1378236830707d438e86890e92074415a8c8f1526060a0fac4990936081c0fa42378ad60242103c74b0e56074415a8207191e060e0c181b7991e0ad40328091046e095c7718ad5086a06da12bcae51c922c3a11bc1d11576179c04842078e961cac0e88abd007202843a5872b16060ad42c481ed072e2c420f6c3d700c9060e5618b0d0b122d1a004c0090956206c1d2406580ca08dc16f8cf103120b1a032c23703062b2c1668499160207b4103817d092a1d943b487490e460d7c43683cd03062ccc0328b42840f11940c18383059a02442d88adb00ce0f3412b8ad515ce2aec103858f15c90c86280852083db2b2c1668183070602440f6832115ca0f34573886d071a1c72190cacb059a00dc24c83aa84af127c048805d1d963a0c68285050b3e11c455786190b9108de16682370642107c2078b45167e0da4598825703da2d2212bc2cd0642107c2078b3f04ae0242190c23707060b345718ae1080e2b7c1b48adb03da0c84572438d8d12074415a8abb1dc62b521b4c065030507b616684d9159600dc0f68392864302441c182cd15c6101c56f82578b42154a11bc38304560b320c1c383059a060c12b822b8832104c571418387062b2c1668091093208ac59c8add166e05f420f839b092a1da43918cbf10da2cec59e81830d9508ae1c18acb059a00dc0488bff0e721da41908237073208ac11ac18306d108ae1668acb045613641c18b49046a2b92190cacb17fe1ca438e8383059a0ff41d7832115ca13641e14321859a0e341908090875f0ff4166838d0122107c1d78b4906430c840c183d8875f0b3426c8ebe84af0e0c565825715a50e0e1c180810122174c1c1c091086a33c424e8499151606260c4866507050eb6048849d0932126c21784351bd633cc55a43ab82fa12543b48e9887330e64573439b89322ce456e8bdb1669095e580825715f50e665a5825716790e0e331848486bf102c549435b82ce0ffa166caf704ca0b340e6819102ce0b7e24e849915150b36565849d07a60f2c16f802f15a60b340be8b4b167220ac58c42df87960244274849909360b7c55d8ae315ba37fc1cf8bff07fa2b7c39c86930ed20f8c249858d1d1d0b7e1e5809106b637fc16f8ac486b702441fe842b059a05f459f8b391a4e2a4a16fc17d059b12744dd4269856a07445848589157d099657b8db50121089664781d1158d07d61f183e5095600141ca41ef8b3203a41f541e389b20e52050c1ed197d02460508acb07aa024457b4185995e2c8a048c09103ea2c1a048c1e3030a00cc1348225079e02445a582371671024658384df072a1c8c3b4871d0e52089424c826509262cf43188091164208e458b41e3814208945838acd165a07bc59441858142089458381e3159a2cb4594818503df2a041e78b22830b078c55f8b2901422b345838415084210245938ad9030a2c920f1cb0705be07bc20e840d03c6334c5628b3f030b22f42c5805900ae06120f7cb0105be0894583835b007209945648225160e00e413281ef169a1624588803b1b2e2ccc16682b483df00ec583803904ca08940f78d9716650d6e1128b07160a2b4c55e8cb5117a39243b2805d15d21a2415a8af885bf0284565426589be0992166cd0719ed09a658384df014208945688acf04cb157465a42379d2632ba050c23704ca2c1c13480a0858f12745434269806e136c1ca82690e45099616382cd0796099459c42cd960e028416682c7164608dc0508225160e127424d8b290c5e32d43b487871c9e2c4c746853b156e0fb455942cd964a26dc59442c7846e2c1c050849d077e1ce4134c769196a2c0211bc0a1160e1274134823719a62ca41e58b3909b633f215ac49d09360eaa11bc2b504d20ff458380a109b62ca40f1803719622cfc0798237006e0f0c1c98b390e3a019434481d116610ad658385c101422c1c26d8269093a0f2c6708b3884d32c1c20e82658142)) (q (ReplayFast.packedGroup 6 0xc06b84c0823711840fe811b04260fa410083930e3a07d43a48e25185d080662b8b8b18ba08345b041f58e3a1c8c3a487691c4a32cc61a411b86be046c6598bfb03ea2db43478c608237046c5fa8c5b04022d9a1afc7650ed21b743918397102d0d2e022801883eb10e45b6411b82362d9a08ac27105f623f2015c045008207d40158041008a07d408a827083eb15041b84115802e004c0088115007a0114020801506960bd404a80fb00320d0c0c3818b03ea0f6401c81e704620f244ad897105a608a4364866709490d2e01e821903ce0dc44a1402b84e200f4022804106be00ac12580950c4d00ae01e85e906be0104022834b03ea09140c5818704aa00ac0dd435f807a3ce21a5c03d008a0064320402b842632641a181b9069e062c0c381bb007a09c4110896b00550c8601e82210432140c02280410026350472980378d0212e2017c03716c200bc5c54035971600d45d54309867e0d243b042ff810a1b62165cf3b12850b2633c8d2d10990a6e307827b06660c22149c27b03d90a3608381290bba09ec7ab86b28503055440942618e8e17c212dce6f1ac908ee5d48c37052a30920e8c52f03a107e601784d50ca907c62728320835313a431e417b9a8200342e8404d90721e4a025c04b009a06a2098c081174e047611f87e481df24e4554827714f503b62e6825a815f0b2c72940858bae18242d98675013a3baa038c50300c71394290402b805606b416485030372188c72e828c80570214015821500c607f42ac8503181a2d740578b8701da31040388067187501c66248c23099a0144038869d0d461d243938961187213946848e01187e0ff475b40ed989213340768e8b1e2a30e4621841d0b4d02be5ae80d7170d018e2ac8085099a03b403140ad888a25ec13b85c2810b138c4d54063899a343414d402b8ab200ac281806303f20b2476d84cc8057140c03f802b00c607e41648131056235cc2ac81b902463b6c6068b5d053634345c380ef04c207c4111823b008a311c06b8c49184616441498af107fa30e4436871d0e4e1c8437986ab0f0a02bc05684b105020214621817b0f3a14bc14c40ef8a061f143bb402b8a06018c0fc81310ab206e40d6807f05fe03bc040811d0bc631246068b5d005a01140ba8b871872035c6218dbf00550bfe281806303f20b242ac82ff09990c0626184bb0a410b7e0408ba8859b34d437542cb93e614a2163c67d0cf22ae2161c7810f050ad621e8cda85330554079870b061509a60da853684cb035c100425b8b822eea12bc685039e0d2c25240e181c21b5201bc03700662d3a11fc10d021e2542115c21b1c920882112c34107e1087e3bb80e2841f026469c420787b2356c12241f584960776122834314cd0666186834e82d7001c758411b972a035c60d4117807a22f411f811680ef119c60c402b89be247a003c1990b4601dc0b585c709c6001c04c82cb058600ac1a28349051e119c1378c41043e09b2003c645001a001c03b85a30d9a05ac2e383f702360d1414780231f1105ae00685a30b9e00ac1a28e9d0f3d01de0158cf3068a1ed2015c6450056171c006800707b20d142d1828f19de05aa015c5a3000e00341ec86cd0b9e109c08d802b1d9a008c1a280c48057168c2e78007001a0f640ee863f0c860664015850b068a128403b4199868a385203bc3c10af1001e1a280068057190c31f81dd0e8e0b2c29f875e800f029c2d186cd0c8618fc19481dd1d3a1ed4147828b002a008c098823906920f541e781f50d4a001c2e3843b0a92128417e802b0f5d001e14780770f6a001c1048eab11d1001e0cc8271000d07de3a381f683eb168c147828b03ea17ac15f826f044107d62d183cf04720a2c0ee84e30a923e6c04c416b80460f2425d816a800300043e141ef8002374a0f6c0010f9907460008ce8836f00046fc41a980021b4a0a3c001028d061600087748307000435a40f3800206a2070c0010d310286000877a813b00043b940998c8618fc3394097844220ec10e409384de0a3a048c6e9182101266078299174500e601c805f043900e679d896f03760274066402b84b61422004c73f057e0b8a003c8530ff6264a002c4271c890006000802b0b1e0242000c00115f2001457f800700120124048849d16062bf45808039080e2b4c21a8a86800f001c0248069000a126c57f8b0315ea113c1c5820f043e2792003c009000a2bfc58180910bce01240498afd00722b8c20380068127127424d844f1511019621385cc8093019455e4039881e2fb43c94005812e2c0c048802b0a02138c03280050012106401c849b157a0504293809308de07f40248e390eb9025e0328005012e050455e4097800a002420c803909361d6c0f1406580ca396c01540939aa200ae0008af8801307d457b400580ca00140048265000b00040328091000a16840508041085e3554070802b0126025c22c8b1f031a3582015c06500820244217802701e638bc015409780ca024421785a11aaa0104000849d0132025c6d9809308b22c6c58a8301165d03860e68d60814333c4002849d09322a2c1f6822b150d001e048849909361e4c38e86dd0e920f940f780e115ae1dfc15882bf03050016569800500022c0c57c8afd0a0210040508abd0066001c7298693160a1c8c1cb4005800a02860328041063601e2002cabd09b2) (q (ReplayFast.packedGroup 6 0x296c7948a5c83a334ac1a381cb037e23f416a837b033a06ec4408129148e2914524867b0ae63ca452041cb861234aa0d8cfb5024236a40d841bb820e0cc40a341b394920adc53141b193120dec2fd419d921e24e448d86f51275064e4bc898704ee2342057c3f5015d06361a782cf1751058e20d8163037500961b287130f4e0092000c001074d06265cb8b990b062e0a07dc0fb08d905be4e088e304ee26d20a1c22d0c4903fe1fa824a81c302fc2be813702861c3a05bc1c51b5502d605884e30a42196c22b8a5107ea02543408ebb1b42129417c81ad1bbe00347d7409581c2138c24f87030a5202d46a0850309fa39bc11b80950d5e07ac1e381b5037208b46b287f71c2a12fc07f80b708350386271849f0e06181c294858f016a03846a0850309fe13f4737823708ca16c42888e6b031211cc21a8dc705aa02c436483c70d420b4c111827902de082c3d287ad0e0a1c64223832f060e29520b7c1cb01de303a05ace6f1aca02d4180823506b2378471540b5846e025411a816f016a0f6474680b1048d06266a085031cde06246ef80b103660c8c6b241899cde08d4271816b1b423592070c37b04b500ce2818521006603841a4821305f900ce07084e509c218a40c48529042a063411c8b5d1872311c01982d10f5106360c6852909c207a410a81fd031213946a881b0831b03840c4834903c90626070834909f10386270864c817b05541a982f300de19d40e085db025611ac6b88a6f0eaa0b6407086bd0a2a14642d980bd01821c140db835d0a6a36220a9c6c10eae1e9c050c1531ae2014405041198102170c5d3409982aa0b940e18337025209ec15d83670ca2194c08c8098814319e41a88a4b089a039c2ed84d71c9613cc2d9877d0d1a1a2436c81930e3615c4050417b84de3cea076c62901d905861a2876e811b068c0464153838e1d6472b41438dda0924128411b800636ca08bc26f022d045612e882104bd005e170819c8027133400b801281f7050c03b89e681ef16546bd8250818f11c46f740b38486063412240b186b2096a04fc03316b102661988280806b1d0c01a40978cfe0b1a04ac43102f5020e0e3869a8033109c00c407788e2062201ec1d50b5d00de1dc8440805b1694059402b82ea0cf200fc37f0c0100660dc80f6802f0a5c1518ba480272eec61a82950999003e69588fd13d63aec0098349001e27b42de84710d7d004e1b78ddc802306840008580801f01fc1a383490022003c0098445047e15fa009c0810105004604085cd02c211fc087801e801f02042e6852916ea2dec5aa87ed13950006001803d008a00b40098019012a000404c891518222d6460d8c210f7e0e543918721183e1da43c2862f1e0a193c2968c15196611d41e44001808a000c02080950056000400c87bf005a0054008852903fa084c73787db001e0be411482b11d2a0ff47038c110eda0e52007c0950082005473787db00320c04022800300021efc0168013096e02042a1891509a20f2423a8036800300040158041012a000c00a8017001e39bc04087db096e025c17c8e1f00ed005e2948000801f00040158041012a006400a82131cde1f6c1fe8511000601143df802d183230441be83950e3a1c8c3908c1f15d62f946108c0b0f1a1e140e9859118361ee4752879d0cf60a142fa81d0800300ac020809504960914001804500321efc01e802d002e0054009801109d602646108c1901622e0c60e85f91312227c44e89c3037e24e40548c1116b2307c04f839319ea01ac09e80cf0c5618b43938aeb09de13c40078153000102c60fe88e905fa0bec2d4833f06de0b1420186731b2a095408a409f9822031c60e40998056010404a803d096e213c04bc041049601140ee4095869600aa00cc02b008a00642f38ebb012a19ac020824b0132173421780130fde3b341024095805601041258245008a000c04c809f0b9a10bc00a87d9005a025c04a409f8b9a10bc020866306de1fbc7468204812b196c6a085cd07fa167c2e58673062634cc23a8094812f00ac2f380990cb6350475d803d012e0bf204cc04104960914015803d002632643bc83450c7e190c04082fd0b8a171c0ed8703012e0262015c02b007a03ec10c8041013e0054009830d05121f6c0f380b0805700f407d82210432140c0018d41005503ee00182eb1819027e04f803d015d027e2a58565007a088410488fd105902561ba803798220e4c38e8c0b0ea6305a015cc0d104e3082001c003013e011402080130032025401580fb0fba046c1ac80368237027c01e884e81f7000c4a140e98fb602c626587ba8007027c00180450082004c00882f50032025407d802b0a521de41b7833f01d215143e981f71f3a02c429186910b7a3a5435f40e9813e0104022809506da0dbc252809f008a010407d82310056000c04a808106de00643bc82f50a52005c00a80130022179c27580e9058a1ddc12a8661022b07cc30e842c81d314a4348847114d61afa04fc8fd04e200f411082190a06394c01e8221000608640f3804100260c0442a8942800700f40208011022a000c10c88fd0442140c0fd83211ca600ac3ee4003808a006417c87b10102095c1fe80151a560cfc1448115007a0114020802d048a3aec214847107b23a347138475049a027c0fe811b186632445b58c6b18be2e6463e81d701d2) (ReplayFast.packedGroup 6 0x28ec07785dd012619ec27d89231286064c0e281291ec2215c008807d0002064c4b589431932047c01a816e802319ec43a8871124629f42d686f514aa08b40308a710ada023c53a819b08e229dc099802b0d3e26d2000c07d0006250c13881e70002032452a83530326326453e80ef012629c42b6887510e2248c0478a751d2a1ed4679847110ae046c08680ec800301f44a1827103ce000c491816f000229540c980cb088e1f2c27c8147025629d474a8011031a004c79d40cb9cde144403e816f0006000449181c1012603bc33d82711286079c0c980cb04fa29d410c806909f21e82065c07d00062954138894303ce248c16a81bb025629d474a83f30f320a3a000c07d128609c40f3822f000608b412e825f022a37140658f7705060fd446680010fb616b43e581cb1f362eea064c22d120a0c9203ec1b1001e06c447e82fb11fa024c13a807c8127000c53c81b113d204446d48a5f0126034455588fd017b2aa433a89e9126e2254064834713821bd40e08a450ae62a5c4c380bd0d0e2a740968aa281a30dcc1a480c987ea090a049c00314f2024c04cc37b1555024e0018a79036227a40888da914be0ccc0018a79036227a40888da914be088c49b80930e121b043d889c11d76261c23282e8812736246ba89c105662a8a001c36104e218dc001809903ce024c11680c904ba097c19481b51b15024e31b836104e202640f3800304ee03bc0688aab01263a5454e895f08d6064a049c36101de0b9c00181c904ee0344555809306563e8c38787050c6e09c404c81e7045e09e43da80f91a263d444e08aa30446120c2ba825e81a30d8400180930c6e09c404c81e704ee03bc1738f93193205bc0c98155020e068c0bf8a9d01ae3a5447a87b508ca33ca04cc00304ee07241b080ef05ce09c40fe8637049a291404c8093065609ec37a8fa315561c4c3878c9901a21bfc382816f1be23e1472380f50e62088c0308cba8133000c13b86370192047c19c8aaa80070d8407782e71f2618dc0788099023e24ec19c80030d3e050c0b789350ce23caa001c36101de18dc0788099023e24ec2de8339045a3e4c688800307ea1ab4186824302de029c18881c3064e1fbc49a400386c203bc0788d110c6e09c41738099023e24ec48785dd00062e9c0978cbd068605bc0e1810f0dfa215c232843c825f096c0bd877e823f378c1a2861b035606d418f8d910fea192204cc36101de03c4173819d19320262078c36104e218dc0f3807d1b8a09f410c822d126601a448d832b00a6064a001c00306c209c431b896b023e04bc13b86070cd6243c02380f102c20d8407785dd04ee3e4c1a88f2b0e1e02742b6892e825f3e4c1b080ef0006040431b896b023e09dc487812f04f203c4407841b045a0c9412e816f03be3cac6fa82b8825f243c1b0896b0c6e04bc0b0c8e319321a7c0ce412f9f260d84077863703863cac38986f9025e246c0a18161126a060449d412f866e0b5a08fc36112d603bc0808637126e29140e4812f023e03247d180930e2609ec37c82a6825f24dc001863701ea03c440789c10836363a08fc32906560c7c52f40f584ee0b745228f9306c2009c68883371e560324389809305160a2437f8f85098a132c25e801d01ea2a741d8845481f309e419681551bca1c1438783611b7a064a064c361019203e40b740c98c6e0d0c6c7869f0192032c000818e81f33e4c1b080ef0c6e08b4030827104ee07241738f2b0e261c4437f8797023e3714522812f1556197c30d83450cce058407c8648825f177417385bd0dfa10142328aa3028609e4099812f1539047e7c9836101de0b9c79587130df205d413b863707ea233455587dd0b7a029c08f8aa3028609e40ee82aa80fb0fd416a8937034e250c138892303ce19fc0e880ef0326246c46686ad1276268c0b7832f0b7a01f40838f68834f06c447881111b52246c0d38333066224ec64c88e2834f06c447881111b52246c49b89390cf6234416a81db06f61ec449d88e30b7a183c0df8107034e38d44988f291265076e0aa815d11c60acc49a41d1926e0b541b086370cfe0cac13881e701de064c04187130e1e1be4382807d03a205544718c99127616f4154407d838e09e474a893308d6176c03e829d1cd107461fa83051a26379411189351276097c0e88f9b0a75034664c81b107ea250c46682d5013305bc0c98035806a024c0dd8129109628ea049ca5504ee297a01ac90f1246026448d4013993206c44a181fd01de004c16a83f5119a084410b844703a2076c11180d10069004e64c81b11286079410d8e6f0aca2334223801306b20d8c11d40138aca2334049801283cb06c464c816f1286079c4b581dd174d03464a18565119a32640b7862903ca24dc53c8a5f01a207040548fa302aa0edc387870506160c146ba860704f22a8c3ca848108c60e7c1ec41e58aca32640b781dd0b39034649b8a79151a297c0e080d11f46055438b870f0e8a1c1432c83da806b18a40068035171606245cb83871731076e0e8821b193208741bc806905aa06c44a18565119a111c05382391752076c0eec1070325076e4da88e301b227020e8c1b112861594122825d0196072e0d88e97059506ce0aa80f28363376422481b11a560d1c0e581bf03a2298452f8a391236218c42f8a5906f619ec2ee81b30ada0d540948f61011e)))) (q (q (ReplayFast.packedGroup 6 0x1e03f83f5000a3aec0038017003612943328019037205b412583f505f206647d3401980fe084416a85b104c603fc10782f9097a0b0c7d38e951d9e0fe400c401b87ea01fc003821105aa3aec2d881bd035e073413180ff05f2066474a801980ca30645d18c1b170605f4263401780fe00140038681094a06bc03f821104c60fd467c83d9048a151c133400787ea3aec3368667049612946b381ad05f23e9c0038198800b380c047801707b20064023801b002e023c2f3824b0cd6001403f8cf91d9a37ac1ad87ef05ea000448b8760808f006c00b808f012a380c23c83d90eee011a00dc017011e380c1ec8017011e011c00d88bd048a3a3423a824b04de39d40028e031aa6016c5c58bab18b63164613817d179a389202dce031aa609bc73a809511d6158c38e87230e921da402d84950721016e0008916808f005c002808f048a15447464017879e128474b809509ce179c72d803b000a023c24f8e0300fe09bc00b8deb090219a43358621128a011c2398e2905820ff40008ba3183a304460f874f1816304c60b81d701a5005e04a84e70bce0b542508e970dce015c02d80590076029c00c808f093e119403f826f0b62017c24380170b9a08e419f8315061e11c417c82731ede0fe42ea80651746133c72f87ca80cb01a4052896511920f9c481401780d20ddc12183f9062e08b418e8049014a259446480e30cea005c16c8673121617bc481405f84de33e405c817280330014250826f19f2326400c8e97079e378423b86e68033006403f8211000a023c701826f19f201941ec8473093e0dec05086b900bd02866f580c5045101961bd85c70b8a0064047849f1c0633e417c824b0c7e081c26185ed1afa099a00cc08f093e0254701807f19f211e447e84e7003211c42e2806512d6303410f84bf04c219ca032c4e700fe3d142574019812a01fc11588fd193213e45d380ad18190016137842713a2023c24f809500fe001410d80650c32192c003837b04510016137842713a2128400c800508a2023c24f80950b0a392447e84e706b6173403f86190c96001c7d3896b0261023e04a83f509ce23f423c849f00fe3a840ec808f0482141c345408f87ea037c7a2896b01070004606407d800204745d1405f8a7e0f22029c00116dd00f6468846b1265009602f8025007a014c27c811880bf00f447e40259552261c1768aa900a600f44c38f4119322aac620847300be34bc53c83390049017e02989871e8200f4620847319322aac5548329004a23f453c4025839a110c0298a970b76261c01e802700020d940e387071cbe009438787110a22195c52286ed0f2e0d3467d81391296122c0ef8aa3078a059c02f8a8d028a114c2b080fd144e18140b181e7073a01fc29c403d9552023c555867500a62a5c2df807d06520b5444c800101420d1c1a1898714f2297c0868f41038e020c30785ff08be1c1c31a870f0bb2175c0cf84d50e0a00f418540a180a6023c2e68aab15522a5c2df80011382124465b408f9552014c54b85bf00fa0ca416a800119322704087834914f217f41b2407d80fa270402989870ba634ac53c807d1382028455580b9011d02861fa864c811f071c0298a970b820ce40298a97000234f464c8aa31556122c164407d80fa0cdc6958a7880fb014c54b810f02ea0b7a029caa90002023c4e0807d14f2028455584f90ace1c5c4c386810386014c55181571f260d440068937018e02f454680c1026e03cc053812b025215941ec8a9d148a37040d087b30a3a1412063caa9011e270403e8a79130e11c40d18a9c817b2aa4000808f138201f453c80a1155613e42b387170d62261c0e180531546055c7c98351112a226454680c10f8204dc079806d015204ec09e812b0006159454e878908e215545ef40a180fa29e404789c103862aa40298aa30002123c19d85bd0591023e49b8aa900fa29e44c381c7000213e472b87170d62023c3e08a8c811f000444c8895155201f453c898709f2071c72b871700a62a8c0ba8f9306a201b4035808f027a2a34060813701e6021c0ad86a6811f261c0008899112a2aa403e8a7919322aac27c808f153a3cb433281c71cae1c5c3a281cd1f260d440138a8d07de030409b80a700c2117c0918129018e29141d0806712ea057c1348a26811f071c72b87130f4e1d5c36087191ae201bc050407d811e014e05e80c9155601f44188052819303242b28334819301dc54e832901922aac1bd800d130e04ac53c8001155213e47c9846b01ce020c22f85b10e2604041ef843e81930ca4029c937017a01f403b8053153902f649b8a8d018201dc54e80011932073455589871552071433a846b017a0ca4029834114be16f408582ed06a638d416c87ab00c2105a029caa90cea261c0e288951132000453c84f9141e014c389871900de054a05ec0b91a7901f603e89c080c3040409d80608133164c2cb809c8127153417f407d80fa023e04c8aa30d0a023c6ee89c0811f2aa4343898680fb0dec5558aa9039e1a14252846500fa261c47e860b05ea291203ec937151a030434281cf15520dec555867503820ddc47e8329067e297c2b983530c1e02f454b822300ee0a6454e812b130d018605380cf03220544079403588e22a82015c00105c5004e000873e8023089c12282331ca1000e09281270d290006001807d0002) (ReplayFast.packedGroup 6 0xb603f82fd04da014a013c95713c202dc478401d8be6027200bc0c10ada19fc13b81c906a21c5c38787150d621d143c887c107ba161c03584f30a9e15346e5851f0c121df404e86890bbe0ea2006cc99001a020403e4005800a0872006c37b002e00746f0837b0b8e17142d88c9905fa0be400c802d1012111c000800d1cee06bc0f58ba3004a23b400087cb06a200cc08388d11302258c0478078801b007400c85650d020dec006800505fa378400080b50b8e1284013821c806700044e189bf01ce2542013c2fd05f218a40f382c5004e026c01e402d80ce00b423880a0805b3b44032401d8d0232641bd800d006a0054011801d018612842388565131a342c75c84b90472020c019802d019a1b5c21f403382f600cc12f4035801a00dc02d8034806f00343408c990aca3db46e084b8806b1a0429d8eb9087e169401b402988fa1c9c351810702f205dc03a804b00e5000e4c5800300520b9453e40298fe6000e01a8029155a0be4001846b154224ec012803514fa11943d983a100bd00d67848002805323f449d802514fa000c0148053027a00e44e28d57152100a601488ef006a041c04b4035974e045c61b402984de00a45d3826b117a07340b286e68053040408389c5039a059450c86e71d2d000e0018a631bb200a2001c0470052000c03f803905ea2ab44e2805d1491000e0238029000624ec0e2807b153600d45248701009900d649d802505ea27b42948aad0a3622fc01a8b7680f7011c0148003004a04340a586bd0df6013417a89ed029e2ab2026ca4904f625dc5564029800624ec01280010051011e001893b004a000447e802994fa19fc02040039276011c02680bf000629f403d8aa70052298c0ae88fd1276071417a8a4905262ab2014c07b154e011c026800314fa24ec05f80250ade0d5c0e2802905ea2924556865d0bba04a430986ef030a060c694860702ae088c11289c4805301ec553804d000629f4342893b017e0d5c0e28c4100522714098810702ae11c40f7812b154101ee023804d000629f4342807b14c602246208029138a04c40838ba7085237aa044c93b038a009417a8a49155a197430986ef1a52088c35b407b808e01340018a7d127602fc012856f06ae071447e82f514922ab432e85dd04f6184c0f686ef029a0612001c0251276013429581c5000215bc48c85330c761c3c3768595052213d426a80bf0e2e1ac406d808903be1c44389867f00d601b445388a3155a01ec309808d149239cc55086e30dbe01dc74a869500061b6c55382790206056c1f080ea80f724ec0e280250cfe18ec3898aad0c262924000804d0ade1c3c376859503be229c451808d15423a5413c86f9153622d408682ac809b2ab4012804d14fa00042ad807b012f00e44e2407b82ea24ec012804d14fa18ec38b86cf0e261b0433f806d114620647b38a1703460494054801f00bf065c548404d945624ec035804700de071445388a3004a000434281cf0242292468c8039155a19741aa85dd02520fd44e28c1f020e017c3098e330cde144c28b857b030a16d47808ec48073326455687b1193200e453e4041838e0dac38986c1034a037201ccc99012e010400081cd004a24ec0e382f106d61c543c8870f0dda1c5c3a286b10e261bfc3ab835102ea229c45185b7152207f406087c1032e0e246a38587026e01b403583a10a2e144c298830300c2022c6cd80390e622a8400f82bd024a29247a3807a808332644c5403985e211ac09580e708961f1c03d402f801a1d0200cc019005e068474b802f00320104751804d085e179c05a8039013e087475d809905ed027e28681a1076633cc02ccebb05f100e605a83f5009a10dc47580011822027c01c8392809b0064040402f8032020421b804d1cc600bc02c86e5016a10bc1fe8001183a305c6088c0b03c61c743a48e0508860ed2026c0b5086e0ff400c83790d2208744f483f5031201340518b6b18be32341018bf88147160c62e8bf704ca2da2026c21d183a2d645f28c111d0a013202cc01906f20fd421b83fd005e000460f8c11072e00e638e86891826179c60c80b5085e2d6460e8763182d00661fa80b90496062c0c380b300b2174c0898437016a0be417783d90146006401c40ab80ce304a041c0ab069209b417e80828157000469587f8814b000409f81ff12ad02862bb8cf281331bc438640078f1e001a01fc67f007d023e16a8d6b0e261be405f828702fa0aba03ccd6b0e1e1bb469481d50b2a02fc0e187170d9e04143a286b10e3219fc0848e0f0f82351c75e88df0a6602ac054838100f2007c07b85df0c2209fc04c859a80b3016425b407983a607e2034c3f50fb501960338194804f079c013405f85c2180a005c41f0015017616d828c80af0fd44664011848a015c008405b80b20fd400b405987ea23f202bc16904b21d9a023c98b13da01bc49d403f8ade038201ec091183e30443f087a880771d3c3d44027804e05c200dc027101500660138770800f0d4c0d94005803601e402c807f003208440028ebb004e00ec00384e9001a179201dc001003601e402b805d00b201fc00c821105aa001475d802706360be43d9803b1932359c0e685e50cca12f40af403b814e01a460c802517461f2c06c803d1271006e00c803b007e001a00cc0051d76005e27c8082800f0fd400381170495)) (q (ReplayFast.packedGroup 5 0x306c01480110092303c12182bf1c2a18cc18c8003000e287464c801680230df4012857b05aa135405c8239079e208c4e180370075002e02d8ee10e4e1aac38e8689174600c40128c1f0af613545758b830c3e03540678c1b122e002c70d823d027601ac04380670bc21c6c6094005802a002410880048013005460e8ba303fa3084152873f003608740048489182e007c60883d50542016c008401f80b6307c26a8cf70e3a1c7c3a4868d02b2110c1da8c131ce216f417c83490005006e00a81fd0422307402d873f1842307c1378cf9005a0f54769801f1ac6006c75c8002805b2f9460880911df616f401a401585c63034110802700b6139c13787d88023092c1b7836d067e004417a8014804f1fa45d1401f849a03a2003c057000d007612687ba803718e40034017804a238c01f89b4802b0afc348800f801e23c400b81cd13d6255c01689e908d21c543c887170e8a1ac438986c10e1e09dc17881c70cfe0d44006883313da14f44ea802713c215b46a38ebd0f8200540db808b00da01842fb85db003e04940a44017932e003400189eb12ae00b44f482f1002e3a244f0401793d2255c016827713d611a438b80170a9e153441b88330e8a1ac4178867f06a215ec00d80fb0082021401389e1019e02a46cc401b8e221e5c38783510c1a00742024017805a0cec3a64007802e376400340179426009400b827711fd005e00b899f145223fc0e6801b001a258c1728025103e1c5c35887130df2071c1a88a2b143e16f470787c100c20aba00dc00d1f1a0cac29e8a0c802f258c1728025103e006c0068039120e211c4248a37002e28b201cc00d1456258c0d186870da2288451280771445001e5068007001a006c4e6896912ce23f417a86f512b9001e01a8a0d000e28cc33a8038800f006c4e68a0d007a241c0e287b1134a23f40aa82f5141204a414d80070e1500f633b8a0d0073006c4e687b111fa0b5417a85bd0dea23ec4cd81c5020e1a1c2b98e35140a288403b8a02803707f400d8963139a01bc47f401b80fe00045ac40158ada1cea009c03900e2006c02a8013016a0864052401389ca01544fa8e6f0072006c272803d00260a3c3da8015056900f61fa81f10036004c01c801b02660c3402183d1026900e601c83d5012a006c27283f50a52091412580631cde003401e870306260b341ad834f05ea0a2c009403d86de0fd425180130176066201cc0950056006e038803d1cde011c66e806309fe01146da80590036370401c800107ea358c60f404787ea3a6c503830c807b139402a89f4806f144c0494035801a000a019cd630005005e00b8e88805b00b44eb86c31245) (q (ReplayFast.packedGroup 3 0x14607805b183e000c3198c1a800b00140008006800b001400c80b1022e0882003c05b0066307a002c005000e02d42718001181a009c0b5829f181d001e00281fd0056085c109800100b6004c5d18c1118420a945f28c1f16b2001c2118ded017208e40838bfd138616f41294007815e0c047378013174630445f28c210e7e2d6467b804f00d20c3438e802305161b7400e81e0800b00040fe8ba3183a016c60f8015001200145ac821d000e30640a08011182206a41ea8c17070a245c072800b049d004626a8021001701440554007800e00bc608400788ca2e8c018805b05aa307c26a8aeb03fa3b8438e800b014e) (ReplayFast.packedGroup 1 0x1000614a460e8025000a2d64003851b1ab9001e001800e800b01fc001c00d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19864 : (runProg 6 (evenMask 217) (s19864,get4 s19864 0) p19864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h112 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,Z5436,Z976,Z976⟩,⟨Z2138,(R (R Z7190 u18 18) u82 82),Z2138,Z2138⟩,Z3095⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4548 u124 124),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1261,(R Z5740 u120 120),Z1261,Z1261⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R (R Z7283 u18 18) u82 82) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z459,(R Z4806 u72 72),Z459,Z459⟩,⟨Z1452,(R (R (R Z6219 u18 18) u82 82) u110 110),Z1452,Z1452⟩,(R u113 Z2623 113),Z3578⟩,⟨⟨Z694,(R (R (R (R Z5013 u36 36) u76 76) u100 100) u103 103),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6902 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2870,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5466 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2155,(R (R (R Z7214 u18 18) u82 82) u88 88),Z2155,Z2155⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1301 26),(R (R Z5778 u36 36) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7506 u88 88),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3357⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4848 u72 72),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1495,Z6527,Z1495,Z1495⟩,(R (R (R Z2694 u100 100) u120 120) u124 124),Z3635⟩,⟨⟨(R u15 Z732 15),Z5095,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R (R Z7038 u18 18) u82 82),Z1765,Z1765⟩,(R u113 Z2946 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4340 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5610 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2188 u110 110),(R (R Z7233 u18 18) u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3214⟩,⟨⟨(R u15 Z309 15),(R Z4728 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,Z5999,Z1370,Z1370⟩,⟨(R u113 Z2529 113),(R Z7755 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨Z580,(R Z4888 u72 72),Z580,Z580⟩,⟨Z1529,Z6663,Z1529,Z1529⟩,(R u113 Z2739 113),Z3682⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R Z7082 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u26 Z2984 26),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4474 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u111 111),(R (R Z7256 u18 18) u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3247 63)⟩,⟨⟨Z406,(R Z4757 u72 72),Z406,Z406⟩,⟨Z1404,Z6151,Z1404,Z1404⟩,(R u113 Z2568 113),Z3501⟩,⟨⟨(R u79 Z645 79),(R Z4955 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R (R Z6754 u18 18) u82 82),Z1606,Z1606⟩,(R u86 Z2797 86),Z3735⟩,⟨⟨Z938,(R (R (R Z5269 u36 36) u100 100) u103 103),Z938,Z938⟩,⟨Z2102,Z7166,Z2102,Z2102⟩,(R u63 Z3036 63),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4100 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z987,(R Z5441 u124 124),Z987,Z987⟩,⟨Z2142,(R (R Z7201 u18 18) u82 82),Z2142,Z2142⟩,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z200 1),(R (R Z4561 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5762 u36 36) u100 100) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2347 u111 111),(R (R (R Z7288 u18 18) u82 82) u110 110),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3318⟩,⟨⟨Z472,(R Z4812 u72 72),Z472,Z472⟩,⟨Z1470,Z6255,Z1470,Z1470⟩,(R u113 Z2634 113),Z3593⟩,⟨⟨Z708,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6906 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2884 u40 40),Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2166,(R (R Z7218 u18 18) u82 82),Z2166,Z2166⟩,Z3177⟩,⟨⟨Z249,(R (R Z4588 u36 36) u100 100),Z249,Z249⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R (R (R Z5786 u36 36) u100 100) u120 120) u124 124),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u49 Z2510 49),(R Z7510 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378⟩,⟨⟨(R u15 Z518 15),(R (R Z4856 u72 72) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R Z6555 u110 110),Z1500,Z1500⟩,(R (R (R Z2698 u100 100) u120 120) u124 124),Z3642⟩,⟨⟨(R u15 Z741 15),(R (R Z5117 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R Z7042 u18 18) u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2955 113),Z3861⟩⟩,⟨⟨⟨Z88,(R Z4363 u124 124),Z88,Z88⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5616 u36 36) u100 100),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2209,(R (R Z7237 u18 18) u82 82),Z2209,Z2209⟩,(R Z3226 u110 110)⟩,⟨⟨(R u79 Z340 79),(R (R Z4736 u72 72) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,Z6023,Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z7836,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3451⟩,⟨⟨Z588,(R (R Z4902 u72 72) u120 120),Z588,Z588⟩,⟨(R u86 Z1541 86),(R Z6691 u110 110),(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2750,Z3697⟩,⟨⟨(R u15 Z766 15),(R Z5191 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1923 u103 103),(R Z7089 u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R Z3012 u124 124),Z3885⟩⟩,⟨⟨⟨Z141,(R Z4506 u124 124),Z141,Z141⟩,⟨Z1189,(R Z5691 u124 124),Z1189,Z1189⟩,⟨Z2246,(R (R (R Z7261 u18 18) u82 82) u110 110),Z2246,Z2246⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z4766 u72 72) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1408 26),(R (R Z6171 u18 18) u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u113 Z2575 113),Z3524⟩,⟨⟨(R u79 Z656 79),(R Z4965 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1630,(R (R Z6761 u18 18) u82 82),Z1630,Z1630⟩,(R u63 Z2808 63),Z3746⟩,⟨⟨Z949,(R (R (R Z5274 u36 36) u100 100) u120 120),Z949,Z949⟩,⟨Z2108,(R (R Z7177 u18 18) u82 82),Z2108,Z2108⟩,(R u127 Z3057 127),(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4114 u76 76) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,Z5453,Z1004,Z1004⟩,⟨Z2146,(R (R (R Z7205 u18 18) u82 82) u88 88),Z2146,Z2146⟩,(R u63 Z3137 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z4570 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R (R (R Z5767 u36 36) u100 100) u103 103),Z1287,Z1287⟩,⟨Z2367,(R (R Z7292 u18 18) u82 82),Z2367,Z2367⟩,Z3323⟩,⟨⟨Z481,(R Z4831 u72 72),Z481,Z481⟩,⟨Z1480,Z6287,Z1480,Z1480⟩,Z2647,Z3615⟩,⟨⟨(R Z719 u110 110),(R (R (R Z5054 u76 76) u120 120) u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6911 u18 18) u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u49 Z2921 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4188,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1053 86),(R Z5496 u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2176,(R (R Z7224 u18 18) u82 82),Z2176,Z2176⟩,Z3196⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4652,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1341,(R (R Z5821 u103 103) u124 124),Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R (R Z7527 u88 88) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4861 u36 36) u72 72) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),(R Z6587 u110 110),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2706 49),Z3649⟩,⟨⟨(R u79 Z745 79),(R Z5136 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7047 u18 18) u82 82),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2965,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4432 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1153,(R (R Z5650 u120 120) u124 124),Z1153,Z1153⟩,⟨Z2218,(R (R (R Z7244 u18 18) u82 82) u110 110),Z2218,Z2218⟩,(R u63 Z3232 63)⟩,⟨⟨Z356,(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100),Z356,Z356⟩,⟨Z1392,Z6095,Z1392,Z1392⟩,(R u113 Z2538 113),Z3458⟩,⟨⟨Z618,(R (R (R Z4911 u36 36) u76 76) u100 100),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6731 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2775 u22 22),Z3704⟩,⟨⟨Z811,(R Z5220 u124 124),Z811,Z811⟩,⟨(R u102 Z1957 102),Z7131,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3016 u90 90),(R (R Z3935 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4513 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1199,(R (R (R Z5709 u36 36) u100 100) u103 103),Z1199,Z1199⟩,⟨(R u112 Z2269 112),(R (R Z7267 u18 18) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4774 u36 36) u72 72) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z6185 u18 18) u82 82),Z1413,Z1413⟩,(R u49 Z2596 49),Z3543⟩,⟨⟨(R u79 Z660 79),(R (R Z4989 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z6801 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u63 Z2820 63),Z3765⟩,⟨⟨Z960,(R Z5295 u120 120),Z960,Z960⟩,⟨Z2115,(R (R Z7182 u18 18) u82 82),Z2115,Z2115⟩,(R Z3068 u124 124),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5461 u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2151,(R (R (R Z7210 u18 18) u82 82) u88 88),Z2151,Z2151⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4579 u36 36) u100 100) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1294 26),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7497 u88 88) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327⟩,⟨⟨(R Z507 u76 76),(R Z4837 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1491,(R (R Z6387 u88 88) u110 110),Z1491,Z1491⟩,Z2662,Z3619⟩,⟨⟨(R Z723 u110 110),Z5066,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1755 102),(R (R Z6915 u18 18) u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2932 49),Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4216 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1110 86),(R (R Z5588 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2183 u110 110),(R (R Z7228 u18 18) u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3201⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4688 u124 124),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1363,(R (R Z5872 u120 120) u124 124),Z1363,Z1363⟩,⟨(R u113 Z2525 113),(R Z7565 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3413⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z4866 u36 36) u72 72) u100 100) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),(R Z6615 u110 110),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2727 113),Z3666⟩,⟨⟨(R u79 Z751 79),(R Z5146 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R (R Z7051 u18 18) u82 82),Z1886,Z1886⟩,(R u26 Z2972 26),Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4460 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R (R (R Z5664 u36 36) u100 100) u103 103),Z1171,Z1171⟩,⟨Z2230,(R (R Z7251 u18 18) u82 82),Z2230,Z2230⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z376 u40 40),(R (R Z4750 u72 72) u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1397 26),Z6131,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u49 Z2544 49),Z3465⟩,⟨⟨(R u15 Z630 15),(R (R Z4934 u76 76) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2779 u22 22) u38 38),Z3722⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5261,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1975 102) u110 110),Z7158,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u63 Z3023 63),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4522 u103 103),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1235,(R (R (R Z5714 u36 36) u100 100) u120 120),Z1235,Z1235⟩,⟨Z2314,(R (R (R Z7279 u18 18) u82 82) u110 110),Z2314,Z2314⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z449 65),(R Z4783 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z6199 u18 18) u82 82),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u49 Z2609 49),Z3566⟩,⟨⟨Z684,(R (R (R Z5002 u36 36) u76 76) u100 100),Z684,Z684⟩,⟨(R Z1657 u88 88),(R Z6880 u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2855 u103 103) u120 120),Z3773⟩,⟨⟨Z967,(R Z5311 u120 120),Z967,Z967⟩,⟨Z2134,(R (R Z7186 u18 18) u82 82),Z2134,Z2134⟩,Z3085,(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,Z5437,Z977,Z977⟩,⟨Z2139,(R (R Z7191 u18 18) u82 82),Z2139,Z2139⟩,Z3096⟩,⟨⟨Z194,Z4550,Z194,Z194⟩,⟨Z1273,(R (R Z5750 u120 120) u124 124),Z1273,Z1273⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7285 u18 18) u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u26 Z462 26),(R Z4807 u72 72),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1467,(R (R Z6223 u18 18) u82 82),Z1467,Z1467⟩,(R u113 Z2624 113),Z3579⟩,⟨⟨Z695,(R (R (R Z5014 u36 36) u76 76) u100 100),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2872,Z3810⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4149 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5467 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2156,(R (R Z7215 u18 18) u82 82),Z2156,Z2156⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4585 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1304 26),(R (R (R Z5780 u36 36) u100 100) u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u112 Z2499 112),(R Z7507 u88 88),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3359⟩,⟨⟨Z512,(R (R (R Z4849 u36 36) u72 72) u100 100),Z512,Z512⟩,⟨Z1496,Z6539,Z1496,Z1496⟩,(R (R Z2695 u120 120) u124 124),Z3637⟩,⟨⟨(R u15 Z734 15),Z5096,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z7039 u18 18) u82 82) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2947 113),Z3856⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4344,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5611 u36 36) u100 100),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2189,(R (R (R Z7234 u18 18) u82 82) u110 110),Z2189,Z2189⟩,Z3216⟩,⟨⟨(R u15 Z315 15),(R Z4732 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,Z6011,Z1371,Z1371⟩,⟨(R u113 Z2530 113),Z7758,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3436⟩,⟨⟨Z581,(R (R Z4891 u72 72) u120 120),Z581,Z581⟩,⟨(R u86 Z1534 86),Z6667,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2743 113),Z3684⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,(R Z7083 u88 88),Z1897,Z1897⟩,Z2986,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4475 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R (R Z5671 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2241 u111 111),(R (R Z7257 u18 18) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4758 u36 36) u72 72) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1405 26),(R Z6155 u110 110),(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R u113 Z2569 113),Z3505⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1627,(R (R Z6756 u18 18) u82 82),Z1627,Z1627⟩,(R u102 (R u86 Z2798 86) 102),Z3739⟩,⟨⟨Z940,(R (R Z5270 u36 36) u100 100),Z940,Z940⟩,⟨Z2104,(R Z7169 u110 110),Z2104,Z2104⟩,(R u63 Z3037 63),(R (R (R Z4012 u36 36) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4104 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,Z5442,Z988,Z988⟩,⟨Z2143,(R (R (R Z7202 u18 18) u82 82) u88 88),Z2143,Z2143⟩,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z4563 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5763 u36 36) u100 100) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,(R (R (R Z7289 u18 18) u82 82) u110 110),Z2354,Z2354⟩,Z3319⟩,⟨⟨(R u26 Z473 26),(R Z4826 u72 72),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1471,Z6263,Z1471,Z1471⟩,(R u113 Z2635 113),Z3595⟩,⟨⟨Z709,(R (R (R Z5020 u36 36) u76 76) u100 100),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6907 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2885 u40 40),Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4168,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R (R Z5472 u36 36) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2170,(R (R Z7219 u18 18) u82 82),Z2170,Z2170⟩,Z3182⟩,⟨⟨Z258,(R Z4624 u103 103),Z258,Z258⟩,⟨(R u26 Z1311 26),(R (R (R Z5787 u36 36) u100 100) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2511 49),(R Z7511 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380⟩,⟨⟨(R u15 Z519 15),(R (R Z4857 u72 72) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1501 26),Z6559,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R (R (R Z2699 u100 100) u120 120) u124 124),Z3644⟩,⟨⟨(R u79 Z742 79),(R Z5124 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R (R Z7043 u18 18) u82 82),Z1791,Z1791⟩,(R u113 Z2956 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4364 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5635 u120 120),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2212,(R (R Z7239 u18 18) u82 82),Z2212,Z2212⟩,(R Z3227 u110 110)⟩,⟨⟨(R u79 Z343 79),(R (R Z4738 u72 72) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R (R Z6035 u18 18) u82 82),Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R Z7839 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨Z589,(R (R Z4903 u72 72) u124 124),Z589,Z589⟩,⟨Z1542,(R Z6695 u110 110),Z1542,Z1542⟩,Z2753,Z3699⟩,⟨⟨(R u79 Z787 79),Z5211,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7090 u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R (R Z3013 u90 90) u124 124),Z3886⟩⟩,⟨⟨⟨Z146,(R Z4508 u124 124),Z146,Z146⟩,⟨Z1190,(R Z5695 u120 120),Z1190,Z1190⟩,⟨Z2252,(R (R Z7263 u18 18) u82 82),Z2252,Z2252⟩,(R u127 Z3254 127)⟩,⟨⟨Z429,(R Z4767 u72 72),Z429,Z429⟩,⟨(R u26 Z1409 26),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R Z2593 u82 82),Z3525⟩,⟨⟨(R u79 Z657 79),(R Z4980 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1631,(R (R Z6762 u18 18) u82 82),Z1631,Z1631⟩,(R u63 Z2811 63),Z3747⟩,⟨⟨Z950,(R (R (R Z5275 u36 36) u100 100) u124 124),Z950,Z950⟩,⟨Z2109,(R (R Z7178 u18 18) u82 82),Z2109,Z2109⟩,(R u127 Z3061 127),(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4115 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R (R Z5454 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2147,(R (R (R Z7206 u18 18) u82 82) u88 88),Z2147,Z2147⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z4572 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1289 26),(R (R Z5768 u36 36) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7308 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3324⟩,⟨⟨Z492,(R Z4832 u72 72),Z492,Z492⟩,⟨Z1482,Z6311,Z1482,Z1482⟩,Z2652,Z3616⟩,⟨⟨(R Z720 u110 110),(R (R Z5055 u76 76) u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6912 u18 18) u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u49 Z2926 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4213 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1057 86),(R (R Z5506 u120 120) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2177,(R (R Z7225 u18 18) u82 82),Z2177,Z2177⟩,Z3197⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4668 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1356,(R Z5822 u103 103),Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R Z7530 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3399⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4862 u36 36) u72 72) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),Z6595,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2707 49),Z3661⟩,⟨⟨(R u79 Z747 79),Z5137,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R (R Z7048 u18 18) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2966,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4440 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R Z5651 u120 120),Z1154,Z1154⟩,⟨Z2219,(R (R Z7246 u18 18) u82 82),Z2219,Z2219⟩,(R u63 Z3233 63)⟩,⟨⟨Z359,(R (R Z4744 u72 72) u76 76),Z359,Z359⟩,⟨Z1393,(R (R Z6103 u18 18) u82 82),Z1393,Z1393⟩,(R u113 Z2540 113),Z3460⟩,⟨⟨(R u15 Z619 15),(R (R Z4918 u76 76) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2776 u22 22) u38 38),Z3706⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5221,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7132,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R (R Z3017 u90 90) u124 124),(R Z3943 u103 103)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4514 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1200,(R (R Z5710 u36 36) u100 100),Z1200,Z1200⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z7268 u18 18) u82 82) u110 110),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u65 Z441 65),(R Z4777 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R (R Z6186 u18 18) u82 82),Z1414,Z1414⟩,(R u49 Z2597 49),Z3553⟩,⟨⟨Z669,(R (R (R Z4992 u36 36) u76 76) u100 100),Z669,Z669⟩,⟨(R Z1654 u88 88),(R (R Z6802 u88 88) u110 110),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u63 Z2826 63),Z3767⟩,⟨⟨Z961,(R Z5296 u124 124),Z961,Z961⟩,⟨Z2125,(R (R Z7183 u18 18) u82 82),Z2125,Z2125⟩,Z3073,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5462 u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2152,(R (R (R (R Z7211 u18 18) u82 82) u88 88) u110 110),Z2152,Z2152⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4580 u36 36) u100 100) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1295 26),(R (R Z5773 u36 36) u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7502 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3328⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4839 u36 36) u72 72) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1492,Z6415,Z1492,Z1492⟩,Z2665,Z3620⟩,⟨⟨(R u15 Z727 15),Z5089,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1756 102),(R (R Z6916 u18 18) u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2935,Z3845⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4246 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1111 86),(R (R Z5598 u36 36) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2184 u110 110),(R (R Z7229 u18 18) u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3203⟩,⟨⟨Z300,(R Z4701 u124 124),Z300,Z300⟩,⟨Z1364,Z5959,Z1364,Z1364⟩,⟨(R u113 Z2526 113),Z7569,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3420⟩,⟨⟨Z567,(R (R (R Z4867 u36 36) u72 72) u100 100),Z567,Z567⟩,⟨Z1516,Z6619,Z1516,Z1516⟩,(R u113 Z2731 113),Z3668⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5149 u36 36) u100 100) u103 103),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1892 u38 38),(R (R Z7052 u18 18) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2977,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R (R Z5665 u36 36) u100 100),Z1174,Z1174⟩,⟨(R Z2236 u111 111),(R (R (R Z7253 u18 18) u82 82) u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z377 u40 40),(R Z4753 u72 72),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1398 26),Z6135,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u49 Z2546 49),Z3467⟩,⟨⟨(R u15 Z631 15),(R (R Z4935 u76 76) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6751 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u86 Z2788 86),Z3726⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5263,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),(R Z7159 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3024 63),(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4534,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u26 Z1236 26),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,(R (R Z7280 u18 18) u82 82),Z2318,Z2318⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z450 65),(R Z4800 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z6203 u18 18) u82 82),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u49 Z2610 49),Z3572⟩,⟨⟨Z686,(R Z5005 u76 76),Z686,Z686⟩,⟨Z1659,Z6882,Z1659,Z1659⟩,Z2860,Z3774⟩,⟨⟨Z969,(R Z5312 u124 124),Z969,Z969⟩,⟨Z2135,(R (R Z7187 u18 18) u82 82),Z2135,Z2135⟩,Z3087,(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4096 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,Z5438,Z978,Z978⟩,⟨Z2140,(R (R Z7194 u18 18) u82 82),Z2140,Z2140⟩,Z3097⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4558 u36 36) u100 100) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1274,(R Z5751 u120 120),Z1274,Z1274⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7286 u18 18) u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u26 Z465 26),(R (R Z4810 u72 72) u120 120),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1468,(R (R Z6227 u18 18) u82 82),Z1468,Z1468⟩,(R u113 Z2632 113),Z3589⟩,⟨⟨Z702,(R (R (R Z5015 u36 36) u76 76) u100 100),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6904 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2882 u40 40),Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4150 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R (R Z5468 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2164,(R (R Z7216 u18 18) u82 82),Z2164,Z2164⟩,(R u127 Z3166 127)⟩,⟨⟨Z244,(R (R Z4586 u36 36) u100 100),Z244,Z244⟩,⟨(R u26 Z1307 26),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z7508 u88 88) u110 110),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3372⟩,⟨⟨(R u15 Z513 15),(R Z4852 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1497,Z6547,Z1497,Z1497⟩,(R (R Z2696 u100 100) u120 120),Z3639⟩,⟨⟨(R u15 Z735 15),(R Z5100 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R (R Z7040 u18 18) u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2952 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4360 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z5614 u36 36) u100 100) u120 120),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2191,(R (R Z7235 u18 18) u82 82),Z2191,Z2191⟩,Z3221⟩,⟨⟨(R u15 Z318 15),(R (R Z4733 u72 72) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,(R Z6015 u110 110),Z1375,Z1375⟩,⟨(R u113 Z2531 113),Z7762,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3437⟩,⟨⟨Z585,(R (R Z4892 u72 72) u124 124),Z585,Z585⟩,⟨(R u86 Z1535 86),(R Z6675 u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2744 113),Z3686⟩,⟨⟨(R u15 Z763 15),(R (R Z5156 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),(R Z7084 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2997,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4476 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R (R Z5685 u103 103) u124 124),Z1187,Z1187⟩,⟨Z2242,(R (R Z7259 u18 18) u82 82),Z2242,Z2242⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z415 1),(R Z4761 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1406 26),Z6159,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u113 Z2570 113),Z3506⟩,⟨⟨(R u79 Z647 79),(R (R Z4963 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1628,(R (R Z6758 u18 18) u82 82),Z1628,Z1628⟩,(R u102 (R u86 Z2799 86) 102),Z3742⟩,⟨⟨Z941,(R (R Z5271 u36 36) u100 100),Z941,Z941⟩,⟨Z2105,(R (R (R Z7174 u18 18) u82 82) u88 88),Z2105,Z2105⟩,Z3042,(R (R Z4018 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4112 u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R Z5444 u36 36) u100 100),Z989,Z989⟩,⟨Z2144,(R (R (R Z7203 u18 18) u82 82) u88 88),Z2144,Z2144⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z211 1),(R (R Z4564 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z5765 u36 36) u100 100) u103 103) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,(R (R Z7290 u18 18) u82 82),Z2355,Z2355⟩,Z3320⟩,⟨⟨(R u26 Z475 26),(R Z4827 u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1478,Z6275,Z1478,Z1478⟩,(R u113 Z2636 113),Z3613⟩,⟨⟨Z714,(R (R (R Z5034 u76 76) u103 103) u124 124),Z714,Z714⟩,⟨Z1712,(R (R Z6908 u18 18) u82 82),Z1712,Z1712⟩,Z2912,Z3823⟩⟩,⟨⟨⟨Z35,(R Z4184 u124 124),Z35,Z35⟩,⟨(R u86 Z1051 86),(R (R Z5486 u103 103) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2171,(R (R Z7221 u18 18) u82 82),Z2171,Z2171⟩,Z3188⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4640 u103 103) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R u49 Z2512 49),(R Z7521 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3392⟩,⟨⟨(R u15 Z529 15),(R Z4858 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1503,Z6563,Z1503,Z1503⟩,Z2700,Z3645⟩,⟨⟨(R u79 Z743 79),(R (R Z5128 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7044 u18 18) u82 82),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u113 Z2958 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4424,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,(R Z5636 u124 124),Z1129,Z1129⟩,⟨Z2214,(R (R Z7240 u18 18) u82 82),Z2214,Z2214⟩,(R Z3228 u110 110)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4739 u72 72) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,Z6063,Z1389,Z1389⟩,(R u113 Z2535 113),Z3454⟩,⟨⟨Z590,(R Z4906 u76 76),Z590,Z590⟩,⟨(R u86 Z1546 86),Z6703,(R u86 Z1546 86),(R u86 Z1546 86)⟩,Z2755,Z3701⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5212 u36 36) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z7091 u88 88) u110 110),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R (R Z3014 u90 90) u124 124),(R Z3895 u72 72)⟩⟩,⟨⟨⟨Z152,Z4510,Z152,Z152⟩,⟨Z1191,(R Z5700 u124 124),Z1191,Z1191⟩,⟨Z2258,(R (R Z7264 u18 18) u82 82),Z2258,Z2258⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),(R Z4769 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,Z2594,Z3536⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1644,(R (R Z6763 u18 18) u82 82),Z1644,Z1644⟩,(R u63 Z2814 63),Z3756⟩,⟨⟨Z951,(R (R Z5276 u36 36) u100 100),Z951,Z951⟩,⟨Z2110,(R (R Z7179 u18 18) u82 82),Z2110,Z2110⟩,(R u127 Z3062 127),(R (R Z4038 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4116 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z5457,Z1006,Z1006⟩,⟨Z2148,(R (R (R Z7207 u18 18) u82 82) u88 88),Z2148,Z2148⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4577 u36 36) u100 100) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1291 26),(R (R Z5769 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7352,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3325⟩,⟨⟨Z503,(R (R Z4835 u72 72) u120 120),Z503,Z503⟩,⟨Z1483,Z6315,Z1483,Z1483⟩,Z2656,Z3617⟩,⟨⟨(R Z721 u110 110),Z5062,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1736 u36 36),(R (R (R Z6913 u18 18) u82 82) u110 110),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2927 49),Z3832⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4214 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z5507 u120 120),Z1063,Z1063⟩,⟨Z2178,(R (R Z7226 u18 18) u82 82),Z2178,Z2178⟩,Z3199⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4672,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1361,(R Z5823 u103 103),Z1361,Z1361⟩,⟨(R u49 Z2519 49),(R (R Z7553 u88 88) u110 110),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3403⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4863 u36 36) u72 72) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6607,Z1510,Z1510⟩,(R u49 Z2713 49),Z3663⟩,⟨⟨(R u79 Z748 79),(R (R Z5138 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u103 103),(R (R (R Z7049 u18 18) u82 82) u110 110),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u26 Z2969 26),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4444,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5653 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2223,(R (R Z7247 u18 18) u82 82),Z2223,Z2223⟩,(R u63 Z3234 63)⟩,⟨⟨Z364,(R (R (R Z4748 u72 72) u76 76) u120 120),Z364,Z364⟩,⟨Z1394,Z6107,Z1394,Z1394⟩,(R u49 Z2542 49),Z3463⟩,⟨⟨(R u15 Z621 15),(R Z4926 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6745,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2777 u22 22) u38 38),Z3716⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5248 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7133 u110 110),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3018,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4515 u36 36) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1201,(R (R Z5711 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2295,(R (R Z7270 u18 18) u82 82),Z2295,Z2295⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4781 u72 72) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R (R Z6187 u18 18) u82 82),Z1425,Z1425⟩,(R u49 Z2598 49),Z3563⟩,⟨⟨Z671,(R (R Z4999 u76 76) u120 120),Z671,Z671⟩,⟨Z1655,(R Z6803 u88 88),Z1655,Z1655⟩,(R u127 Z2847 127),Z3769⟩,⟨⟨Z962,Z5297,Z962,Z962⟩,⟨Z2128,(R (R (R Z7184 u18 18) u82 82) u110 110),Z2128,Z2128⟩,Z3074,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5463,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2153,(R (R (R Z7212 u18 18) u82 82) u88 88),Z2153,Z2153⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1298 26),(R (R (R Z5776 u36 36) u100 100) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7503 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4842 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1493,(R Z6435 u110 110),Z1493,Z1493⟩,(R Z2670 u36 36),Z3632⟩,⟨⟨(R u15 Z728 15),Z5090,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1757 102),(R Z7033 u110 110),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2940 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4330 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1112 86),(R Z5605 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2185 u110 110),(R (R Z7230 u18 18) u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3208⟩,⟨⟨(R u15 Z305 15),(R Z4703 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,(R (R Z5963 u18 18) u82 82),Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7642,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3432⟩,⟨⟨Z574,(R (R Z4886 u72 72) u120 120),Z574,Z574⟩,⟨(R u26 Z1519 26),Z6623,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2733 113),Z3670⟩,⟨⟨Z758,(R (R Z5150 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1893 u38 38),Z7057,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u26 Z2978 26),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4470,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R (R Z5666 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u111 111),(R (R Z7254 u18 18) u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z378 u40 40),(R Z4755 u72 72),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1400,Z6139,Z1400,Z1400⟩,(R u49 Z2547 49),Z3498⟩,⟨⟨(R u15 Z634 15),(R Z4953 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6752 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 (R u86 Z2789 86) 102),Z3732⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5265 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z7162,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3025 63),(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4542 u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1241 26),(R (R Z5716 u36 36) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2319,(R (R Z7281 u18 18) u82 82),Z2319,Z2319⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),(R Z4802 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z6211 u18 18) u82 82),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u113 Z2621 113),Z3574⟩,⟨⟨Z689,(R (R Z5009 u76 76) u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6884 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2863,Z3793⟩,⟨⟨Z970,Z5431,Z970,Z970⟩,⟨Z2136,(R (R (R Z7188 u18 18) u82 82) u88 88),Z2136,Z2136⟩,Z3093,(R Z4078 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4098 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5440 u120 120),Z980,Z980⟩,⟨Z2141,(R (R Z7200 u18 18) u82 82),Z2141,Z2141⟩,Z3124⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4560 u36 36) u100 100) u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1280,(R (R (R Z5761 u36 36) u100 100) u103 103),Z1280,Z1280⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z7287 u18 18) u82 82) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3317⟩,⟨⟨(R u26 Z471 26),(R (R Z4811 u72 72) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1469,(R (R Z6231 u18 18) u82 82),Z1469,Z1469⟩,(R u113 Z2633 113),Z3591⟩,⟨⟨Z703,(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6905 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2883 u40 40),Z3814⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4152 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R (R Z5470 u36 36) u100 100) u120 120),Z1038,Z1038⟩,⟨Z2165,(R (R Z7217 u18 18) u82 82),Z2165,Z2165⟩,Z3175⟩,⟨⟨Z247,(R (R Z4587 u36 36) u100 100),Z247,Z247⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R Z5782 u36 36) u100 100),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u49 Z2509 49),(R Z7509 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3375⟩,⟨⟨(R u15 Z517 15),(R Z4853 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1499,Z6551,Z1499,Z1499⟩,(R (R Z2697 u100 100) u124 124),Z3641⟩,⟨⟨(R u15 Z737 15),Z5101,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),(R (R Z7041 u18 18) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2953 113),Z3860⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4361 u124 124),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z5615 u36 36) u100 100) u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2205,(R (R Z7236 u18 18) u82 82),Z2205,Z2205⟩,(R Z3224 u110 110)⟩,⟨⟨(R u15 Z320 15),(R (R Z4734 u72 72) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,Z6019,Z1376,Z1376⟩,⟨(R u113 Z2532 113),(R Z7765 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3445⟩,⟨⟨Z586,(R (R (R Z4901 u72 72) u120 120) u124 124),Z586,Z586⟩,⟨(R u86 Z1540 86),Z6679,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 Z2745 113),Z3688⟩,⟨⟨(R u15 Z764 15),(R Z5175 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),(R Z7085 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3008,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4504 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,(R Z5690 u120 120),Z1188,Z1188⟩,⟨Z2245,(R (R Z7260 u18 18) u82 82),Z2245,Z2245⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z4765 u72 72) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1407 26),Z6163,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u113 Z2572 113),Z3517⟩,⟨⟨(R u79 Z648 79),(R (R Z4964 u76 76) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R (R (R Z6760 u18 18) u82 82) u110 110),Z1629,Z1629⟩,Z2806,Z3745⟩,⟨⟨Z948,(R (R Z5272 u36 36) u100 100),Z948,Z948⟩,⟨Z2107,(R (R Z7176 u18 18) u82 82),Z2107,Z2107⟩,(R u127 Z3056 127),(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4113 u76 76) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z5452 u124 124),Z990,Z990⟩,⟨Z2145,(R (R (R Z7204 u18 18) u82 82) u88 88),Z2145,Z2145⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z212 1),(R (R Z4568 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5766 u36 36) u100 100) u103 103) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,(R (R Z7291 u18 18) u82 82),Z2358,Z2358⟩,Z3321⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4828 u36 36) u72 72) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1479,Z6283,Z1479,Z1479⟩,Z2645,Z3614⟩,⟨⟨Z718,(R (R Z5045 u76 76) u124 124),Z718,Z718⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6909 u18 18) u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u49 Z2920 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4186,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1052 86),(R Z5491 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2172,(R (R (R Z7223 u18 18) u82 82) u110 110),Z2172,Z2172⟩,Z3194⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4648 u103 103),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z5818 u103 103),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u49 Z2514 49),(R Z7525 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3395⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z4860 u36 36) u72 72) u100 100) u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z6571,Z1504,Z1504⟩,(R u49 Z2705 49),Z3647⟩,⟨⟨(R u79 Z744 79),(R Z5135 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7045 u18 18) u82 82),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2961,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4428,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R Z5640 u120 120),Z1130,Z1130⟩,⟨Z2217,(R (R Z7242 u18 18) u82 82),Z2217,Z2217⟩,(R Z3229 u110 110)⟩,⟨⟨Z354,(R (R Z4740 u72 72) u76 76),Z354,Z354⟩,⟨Z1390,(R Z6087 u110 110),Z1390,Z1390⟩,(R u113 Z2537 113),Z3456⟩,⟨⟨Z591,(R Z4910 u76 76),Z591,Z591⟩,⟨(R Z1549 u90 90),(R (R Z6714 u18 18) u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2764,Z3703⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5219 u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7094 u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R (R Z3015 u90 90) u124 124),Z3931⟩⟩,⟨⟨⟨Z158,Z4512,Z158,Z158⟩,⟨Z1192,(R Z5706 u120 120),Z1192,Z1192⟩,⟨(R (R Z2264 u36 36) u48 48),(R (R Z7266 u18 18) u82 82),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),(R Z4773 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,(R (R Z6183 u18 18) u82 82),Z1411,Z1411⟩,(R u49 Z2595 49),Z3539⟩,⟨⟨(R u79 Z659 79),(R (R Z4988 u76 76) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1645,(R Z6794 u88 88),Z1645,Z1645⟩,(R u63 Z2815 63),Z3763⟩,⟨⟨Z952,(R Z5285 u103 103),Z952,Z952⟩,⟨Z2112,(R (R Z7180 u18 18) u82 82),Z2112,Z2112⟩,(R u127 Z3063 127),(R (R Z4042 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z5458,Z1016,Z1016⟩,⟨Z2150,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2150,Z2150⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4578 u36 36) u100 100) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1292 26),(R (R (R Z5771 u36 36) u100 100) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2374 u38 38) u48 48),Z7443,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3326⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4836 u72 72) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1490,Z6343,Z1490,Z1490⟩,Z2658,Z3618⟩,⟨⟨(R Z722 u110 110),(R (R Z5063 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1737 u38 38),(R (R Z6914 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2929 49),Z3841⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4215 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z5508 u124 124),Z1075,Z1075⟩,⟨Z2182,(R (R Z7227 u18 18) u82 82),Z2182,Z2182⟩,Z3200⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4676,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1362,(R Z5827 u103 103),Z1362,Z1362⟩,⟨(R u49 Z2524 49),(R (R Z7563 u88 88) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z4865 u36 36) u72 72) u100 100) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z6611,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u49 Z2719 49),Z3665⟩,⟨⟨(R u79 Z749 79),Z5141,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z7050 u18 18) u82 82),Z1871,Z1871⟩,Z2971,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5661 u124 124),Z1168,Z1168⟩,⟨Z2224,(R (R Z7248 u18 18) u82 82),Z2224,Z2224⟩,(R u63 Z3237 63)⟩,⟨⟨Z365,(R (R (R Z4749 u72 72) u76 76) u124 124),Z365,Z365⟩,⟨(R u26 Z1395 26),Z6119,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u49 Z2543 49),Z3464⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6748 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2778 u22 22) u38 38),Z3719⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5258 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7136,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u63 Z3019 63),(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4516 u36 36) u100 100),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1202,(R (R Z5712 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2300,(R (R Z7271 u18 18) u82 82),Z2300,Z2300⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4782 u72 72) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6195 u18 18) u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 Z2608 49),Z3564⟩,⟨⟨Z678,(R (R Z5000 u76 76) u124 124),Z678,Z678⟩,⟨(R Z1656 u88 88),Z6875,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2850 127),Z3771⟩,⟨⟨Z966,(R (R Z5310 u120 120) u124 124),Z966,Z966⟩,⟨Z2133,(R (R Z7185 u18 18) u82 82),Z2133,Z2133⟩,Z3079,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z5465 u36 36) u100 100) u103 103),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2154,(R (R (R Z7213 u18 18) u82 82) u88 88),Z2154,Z2154⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1300 26),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z7504 u88 88),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3352⟩,⟨⟨(R Z510 u90 90),(R (R Z4847 u72 72) u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1494,Z6499,Z1494,Z1494⟩,(R Z2671 u36 36),Z3633⟩,⟨⟨(R u15 Z731 15),(R (R Z5092 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u100 100),(R (R Z7037 u18 18) u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2943 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4332 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1122 86),(R Z5606 u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2187 u110 110),(R (R Z7232 u18 18) u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3210⟩,⟨⟨(R u15 Z308 15),(R (R Z4724 u120 120) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,Z5991,Z1369,Z1369⟩,⟨(R u113 Z2528 113),Z7754,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3433⟩,⟨⟨Z579,(R (R Z4887 u72 72) u124 124),Z579,Z579⟩,⟨(R u86 Z1528 86),(R Z6659 u110 110),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 Z2738 113),Z3680⟩,⟨⟨(R u15 Z759 15),(R (R Z5151 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),Z7071,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u26 Z2981 26),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4473 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5669 u36 36) u100 100) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u111 111),(R (R Z7255 u18 18) u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z379 u40 40),(R Z4756 u72 72),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1401,Z6147,Z1401,Z1401⟩,(R u49 Z2549 49),Z3500⟩,⟨⟨Z643,(R Z4954 u76 76),Z643,Z643⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6753 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 Z2796 102),Z3733⟩,⟨⟨Z917,(R Z5266 u124 124),Z917,Z917⟩,⟨Z2083,Z7165,Z2083,Z2083⟩,(R u63 Z3030 63),(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4546 u124 124),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u26 Z1242 26),(R Z5735 u120 120),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2339,(R (R Z7282 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3273 63)⟩,⟨⟨Z455,(R (R (R Z4803 u36 36) u72 72) u100 100),Z455,Z455⟩,⟨Z1447,(R (R Z6215 u18 18) u82 82),Z1447,Z1447⟩,(R u113 Z2622 113),Z3575⟩,⟨⟨Z692,(R (R Z5010 u76 76) u124 124),Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6901 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2866,Z3794⟩,⟨⟨Z975,Z5432,Z975,Z975⟩,⟨Z2137,(R (R Z7189 u18 18) u82 82),Z2137,Z2137⟩,Z3094,(R Z4080 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19864 ok19864)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s18731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123151745450008) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 12818645040) (lf 26941189349391) (lf 26941189349391)) (lf 6778560549) (lf 3424565)) (node (node (lf 10537246853) (lf 8855256906177794457646) (lf 10537246853) (lf 10537246853)) (node (lf 16644513960) (lf 97859890610184) (lf 16644513960) (lf 16644513960)) (lf 13577380161132323209264) (lf 3195235)) (node (node (lf 14429905047) (lf 1117015860944044096) (lf 14429905047) (lf 14429905047)) (node (lf 1843407) (lf 81368424251412) (lf 1843407) (lf 1843407)) (lf 17249018041) (lf 92369916166184)) (node (node (lf 4362346521) (lf 860285394758287372) (lf 4362346521) (lf 4362346521)) (node (lf 53332555767837) (lf 1098969576328691750) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785) (lf 1080943082922508304))) (node (node (node (lf 1597587) (lf 837755296893321244) (lf 1597587) (lf 1597587)) (node (lf 62126769446959) (lf 12818366532) (lf 62126769446959) (lf 62126769446959)) (lf 13282160193960349040680) (lf 3522881)) (node (node (lf 26939175854089) (lf 8265069182209072152622) (lf 26939175854089) (lf 26939175854089)) (node (lf 16912957596) (lf 134148203610120) (lf 16912957596) (lf 16912957596)) (lf 16846315731) (lf 3539313)) (node (node (lf 14698127515) (lf 136353804124246) (lf 14698127515) (lf 14698127515)) (node (lf 981902380672499858) (lf 1098959680724058132) (lf 981902380672499858) (lf 981902380672499858)) (lf 68727329366109) (lf 1135014320964337722)) (node (node (lf 30239724216359) (lf 105013293121556) (lf 30239724216359) (lf 30239724216359)) (node (lf 778331) (lf 134152767569968) (lf 778331) (lf 778331)) (lf 3285391) (lf 100065222246416))) (node (node (node (lf 2617319431) (lf 1008892084881096732) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 6980100166) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15772246187) (lf 3293515)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 7748299120674179547148) (lf 614467) (lf 614467)) (lf 1135043461982863588) (lf 3359103)) (node (node (lf 121506840682645) (lf 1135039055815114836) (lf 121506840682645) (lf 121506840682645)) (node (lf 12544308438262509764628) (lf 12348424228) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 139104664527069) (lf 688195)) (node (node (lf 1384489) (lf 12818186276) (lf 1384489) (lf 1384489)) (node (lf 1843361) (lf 990893085037396018) (lf 1843361) (lf 1843361)) (lf 3490073) (lf 1080943082922999824))) (node (node (node (lf 5033517067) (lf 1134999473396121640) (lf 5033517067) (lf 5033517067)) (node (lf 11437512784544503480342) (lf 1099008064269221996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7449927727) (lf 3539287)) (node (node (lf 1946329093) (lf 13825065024) (lf 1946329093) (lf 1946329093)) (node (lf 12175256455500754599946) (lf 1098955282677530636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577880279) (lf 1080953530431176720)) (node (node (lf 86441664369572614215221262) (lf 6375899144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138003542139091) (lf 134152767569956) (lf 138003542139091) (lf 138003542139091)) (lf 2105583) (lf 138551552344148)) (node (node (lf 1400875) (lf 105015709843494) (lf 1400875) (lf 1400875)) (node (lf 1990891) (lf 1098999263142838340) (lf 1990891) (lf 1990891)) (lf 3309861) (lf 1080959575597105176)))) (node (node (node (node (lf 1138821) (lf 1135030259721961496) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 105015709941810) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 7986815079) (lf 3506487)) (node (node (lf 5301739535) (lf 95663149285422) (lf 5301739535) (lf 5301739535)) (node (lf 11585104751532957909018) (lf 6979616776) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990771) (lf 3211625)) (node (node (lf 1261021641035644936) (lf 13825114190) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1843345) (lf 990873288056373268) (lf 1843345) (lf 1843345)) (lf 8389615675) (lf 1080956280485314600)) (node (node (lf 6510092321) (lf 76972189859852) (lf 6510092321) (lf 6510092321)) (node (lf 12839366271999406669852) (lf 93463052156970) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8657838145) (lf 6420223621556246741008))) (node (node (node (lf 2483101701) (lf 981870486714056732) (lf 2483101701) (lf 2483101701)) (node (lf 62125695639569) (lf 115461539381316) (lf 62125695639569) (lf 62125695639569)) (lf 7449976939) (lf 3227973)) (node (node (lf 10035244966473436872712) (lf 1135002771931168814) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 516151) (lf 12348882952) (lf 516151) (lf 516151)) (lf 2007157) (lf 3375481)) (node (node (lf 14698373275) (lf 131956428636256) (lf 14698373275) (lf 14698373275)) (node (lf 51132995625029) (lf 990873288862040084) (lf 51132995625029) (lf 51132995625029)) (lf 14020102025499227553884) (lf 1597504)) (node (node (lf 100617059377319) (lf 945860935041040404) (lf 100617059377319) (lf 100617059377319)) (node (lf 1827035) (lf 6979878960) (lf 1827035) (lf 1827035)) (lf 3211529) (lf 1008885487811166224))) (node (node (node (lf 11208417415) (lf 95668786282536) (lf 11208417415) (lf 11208417415)) (node (lf 3422855189) (lf 1062960575552520266) (lf 3422855189) (lf 3422855189)) (lf 1639378441600868458) (lf 3539279)) (node (node (lf 12013756563) (lf 1008906378532257846) (lf 12013756563) (lf 12013756563)) (node (lf 1459221260487139394) (lf 76970377641996) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 138555110105316) (lf 3539327)) (node (node (lf 10537312397) (lf 12818571300) (lf 10537312397) (lf 10537312397)) (node (lf 12618104422856248573974) (lf 115454224236580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445872513900345131228) (lf 14631067738)) (node (node (lf 26940786663433) (lf 12818350116) (lf 26940786663433) (lf 26940786663433)) (node (lf 876647) (lf 1098976173398474802) (lf 876647) (lf 876647)) (lf 3391773) (lf 85766202163224))) (node (node (node (lf 13624270987) (lf 123156577386536) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 76970377445384) (lf 101717107859607) (lf 101717107859607)) (lf 16175194319) (lf 3178845)) (node (node (lf 10470203538) (lf 15033172032) (lf 10470203538) (lf 10470203538)) (node (lf 1053962173398212802) (lf 101165002162196) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2039929) (lf 1335320)) (node (node (lf 1269911) (lf 120952655151112) (lf 1269911) (lf 1269911)) (node (lf 8191345281055680184474) (lf 134148203773988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383) (lf 1008926176385433690)) (node (node (lf 11745452171) (lf 105014769516586) (lf 11745452171) (lf 11745452171)) (node (lf 1990819) (lf 9003002010946742485066) (lf 1990819) (lf 1990819)) (lf 3309863) (lf 524312)))) (node (node (node (node (lf 1138823) (lf 756690504942682140) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 990896933328093234) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6912794663) (lf 3440955)) (node (node (lf 11745239183) (lf 1116988373153087534) (lf 11745239183) (lf 11745239183)) (node (lf 16845856947) (lf 91266444738568) (lf 16845856947) (lf 16845856947)) (lf 8255332403) (lf 3178861)) (node (node (lf 1946378259) (lf 14362001492) (lf 1946378259) (lf 1946378259)) (node (lf 50033618231379) (lf 828760197903564820) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003) (lf 12215148598)) (node (node (lf 319523) (lf 1062926485121916940) (lf 319523) (lf 319523)) (node (lf 123709890977949) (lf 1062947375842476080) (lf 123709890977949) (lf 123709890977949)) (lf 17249018097) (lf 8264898028930557345808))) (node (node (node (lf 4630618117) (lf 113260167282716) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 12818645060) (lf 1466419) (lf 1466419)) (lf 7181262891) (lf 3162439)) (node (node (lf 1204243) (lf 9298167915131978907694) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 134148203773960) (lf 1564847) (lf 1564847)) (lf 8121131109) (lf 3539321)) (node (node (lf 10477894764999764770828) (lf 138554572243056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734814781461) (lf 9003074038853966594068) (lf 46734814781461) (lf 46734814781461)) (lf 16980599029) (lf 123156241842240)) (node (node (lf 127005875314855) (lf 105013293416468) (lf 127005875314855) (lf 127005875314855)) (node (lf 1585337444088922204) (lf 1098989367538040880) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3244301) (lf 113259361976336))) (node (node (node (lf 22541666230281) (lf 8855220874082240544808) (lf 22541666230281) (lf 22541666230281)) (node (lf 169328146415636) (lf 115455701016658) (lf 169328146415636) (lf 169328146415636)) (lf 16980484331) (lf 3293523)) (node (node (lf 1220629) (lf 981886979388473402) (lf 1220629) (lf 1220629)) (node (lf 11953940565910645915652) (lf 765688905688498188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121147479) (lf 819744752043212816)) (node (node (lf 8117288054694580748428) (lf 12818087944) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2040023) (lf 134148203610148) (lf 2040023) (lf 2040023)) (lf 1007735) (lf 16107462768)) (node (node (lf 57727649128485) (lf 111063492804644) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925349) (lf 1062970470687408220) (lf 1925349) (lf 1925349)) (lf 3359007) (lf 1134992876326060056))) (node (node (node (lf 15944059559947) (lf 1008898681950863400) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 101165002031112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040714415) (lf 3375457)) (node (node (lf 1237015) (lf 123151745450048) (lf 1237015) (lf 1237015)) (node (lf 1695823) (lf 81370840072212) (lf 1695823) (lf 1695823)) (lf 1693423836756623464) (lf 89620667170844)) (node (node (lf 1237135) (lf 129755190755336) (lf 1237135) (lf 1237135)) (node (lf 1810525) (lf 120953259130916) (lf 1810525) (lf 1810525)) (lf 1958079) (lf 1135043458626453624)) (node (node (lf 8633913991695749628042) (lf 1098983323848310826) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852597349) (lf 1098999263142936668) (lf 7852597349) (lf 7852597349)) (lf 3244331) (lf 13825064984)))) (node (node (node (node (lf 1204363) (lf 8264925057125391384604) (lf 1204363) (lf 1204363)) (node (lf 35737416622121) (lf 12348809286) (lf 35737416622121) (lf 35737416622121)) (lf 66528037642343) (lf 3408193)) (node (node (lf 13892968591) (lf 123156980039726) (lf 13892968591) (lf 13892968591)) (node (lf 1532061) (lf 111055640854536) (lf 1532061) (lf 1532061)) (lf 16443662547) (lf 3285391)) (node (node (lf 3959644179) (lf 16643981396) (lf 3959644179) (lf 3959644179)) (node (lf 102158438020456222074355730) (lf 945837291111743508) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846250171) (lf 102265520652346)) (node (node (lf 1400995) (lf 860280997248581652) (lf 1400995) (lf 1400995)) (node (lf 1135030266232520860) (lf 111063023042608) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3187075) (lf 783705505637187600))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (node (lf 63225610002451) (lf 134153237332036) (lf 63225610002451) (lf 63225610002451)) (lf 16040943819) (lf 3293511)) (node (node (lf 5570256915) (lf 12214337590) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705503264) (lf 1098999263142838280) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 112434676557187077582389332) (lf 3391869)) (node (node (lf 10537361557) (lf 1008926169741606996) (lf 10537361557) (lf 10537361557)) (node (lf 64327672045589) (lf 91264028819492) (lf 64327672045589) (lf 64327672045589)) (lf 141304224719085) (lf 13825761358)) (node (node (lf 8486322024707362447522) (lf 1098983322371915796) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1843421) (lf 1098999263142838320) (lf 1843421) (lf 1843421)) (lf 3490065) (lf 123154966773776))) (node (node (node (lf 2885787659) (lf 11274813480) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1062970465587028060) (lf 1499191) (lf 1499191)) (lf 1135039063399416036) (lf 3408215)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736550504384708614) (lf 990868890009862156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986667575) (lf 13087408144)) (node (node (lf 221199) (lf 105015306240008) (lf 221199) (lf 221199)) (node (lf 51133398278219) (lf 97863514603556) (lf 51133398278219) (lf 51133398278219)) (lf 974943) (lf 16912769148)) (node (node (lf 12349415590) (lf 12818645028) (lf 12349415590) (lf 12349415590)) (node (lf 1925351) (lf 990907372917112900) (lf 1925351) (lf 1925351)) (lf 3522847) (lf 1080956277062172696))) (node (node (node (lf 9731940491) (lf 9150593959243499175976) (lf 9731940491) (lf 9731940491)) (node (lf 136901614297257) (lf 81370839941128) (lf 136901614297257) (lf 136901614297257)) (lf 70926084186217) (lf 3490145)) (node (node (lf 5838675991) (lf 1008923970718318656) (lf 5838675991) (lf 5838675991)) (node (lf 16040714443) (lf 9002758786880050085908) (lf 16040714443) (lf 16040714443)) (lf 16712130745) (lf 1008895937198424092)) (node (node (lf 2214830097) (lf 666609717040283660) (lf 2214830097) (lf 2214830097)) (node (lf 68725718605909) (lf 1098969576328527910) (lf 68725718605909) (lf 68725718605909)) (lf 8658067569) (lf 79169132363792)) (node (node (lf 1941645) (lf 6375899184) (lf 1941645) (lf 1941645)) (lf 7315693637) (lf 3506479) (lf 15033171992))))) (node (node (node (node (node (lf 155653) (lf 1008926169741606936) (lf 155653) (lf 155653)) (node (lf 91276186993368266130636814) (lf 129755190755376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 16443613413) (lf 3359031)) (node (node (lf 702640716170477700) (lf 102266258800686) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1531963) (lf 12348325896) (lf 1531963) (lf 1531963)) (lf 16175194349) (lf 3309923)) (node (node (lf 963870385950048390) (lf 1135030259721961536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1974479) (lf 81368558469140) (lf 1974479) (lf 1974479)) (lf 1153058410315284664) (lf 963862690173468712)) (node (node (lf 6509830169) (lf 105015709630476) (lf 6509830169) (lf 6509830169)) (node (lf 68725987057693) (lf 9002920926362240368678) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753) (lf 702640711002193936))) (node (node (node (lf 7158066364012550996100) (lf 102265050841116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688721) (lf 6375915588) (lf 62125695688721) (lf 62125695688721)) (lf 13282196222757368004648) (lf 3547567)) (node (node (lf 26939175837705) (lf 1008901980485746734) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564735) (lf 97861098684424) (lf 1564735) (lf 1564735)) (lf 16846315699) (lf 3277173)) (node (node (lf 12550627475) (lf 123159932829786) (lf 12550627475) (lf 12550627475)) (node (lf 1089988771729391762) (lf 8117513229723985657876) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 114852675792889672658419804) (lf 524323)) (node (node (lf 88859811120685952419553314) (lf 81370236354580) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 778327) (lf 111055641018416) (lf 778327) (lf 778327)) (lf 3293443) (lf 102264245534736))) (node (node (node (lf 4764803079) (lf 8855446047466539712540) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177395601554) (lf 129749620613190) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1941613) (lf 3359055)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 9002677717688710758412) (lf 680003) (lf 680003)) (lf 138555110105330) (lf 3383707)) (node (node (lf 10805813389) (lf 8855446081551400173658) (lf 10805813389) (lf 10805813389)) (node (lf 1761367) (lf 4563796004) (lf 1761367) (lf 1761367)) (lf 16980549869) (lf 1597524)) (node (node (lf 26940786663461) (lf 105015306240036) (lf 26940786663461) (lf 26940786663461)) (node (lf 843877) (lf 97861233049650) (lf 843877) (lf 843877)) (lf 3522841) (lf 8855446040869469945872))) (node (node (node (lf 9597722763) (lf 113260972589096) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 666609712007053320) (lf 101717107957927) (lf 101717107957927)) (lf 7449731119) (lf 3359067)) (node (node (lf 5704491029) (lf 688192) (lf 5704491029) (lf 5704491029)) (node (lf 12175328513094792527882) (lf 9002956940865608237068) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577880247) (lf 1116982327450206224)) (node (node (lf 1319067) (lf 12818366472) (lf 1319067) (lf 1319067)) (node (lf 138003542139035) (lf 115454224400420) (lf 138003542139035) (lf 138003542139035)) (lf 2105535) (lf 1008923977362178134)) (node (node (lf 10994736874783047434250) (lf 91265841004582) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1925315) (lf 134148204068932) (lf 1925315) (lf 1925315)) (lf 3326245) (lf 12214255640)))) (node (node (node (node (lf 1204357) (lf 6420223628153316507676) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 105015306387506) (lf 96218744414351) (lf 96218744414351)) (lf 7047274567) (lf 3522871)) (node (node (lf 5301985295) (lf 963865983540789294) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957843482) (lf 134148203511816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7852679251) (lf 3228009)) (node (node (lf 1261025489527685128) (lf 117661569302606) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1974417) (lf 81370840170516) (lf 1974417) (lf 1974417)) (lf 8255135803) (lf 11678277678)) (node (node (lf 10805813393) (lf 990868890211549196) (lf 10805813393) (lf 10805813393)) (node (lf 105181121531399715726983196) (lf 101167015542832) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 17249050873) (lf 756683906530738192))) (node (node (node (lf 4630585349) (lf 1008892084880932892) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446929) (lf 115455096930372) (lf 62126769446929) (lf 62126769446929)) (lf 8255283307) (lf 3260741)) (node (node (lf 9731956877) (lf 8855401021365870575662) (lf 9731956877) (lf 9731956877)) (node (lf 516143) (lf 134152767569928) (lf 516143) (lf 516143)) (lf 8389566579) (lf 3424633)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 64327672045651) (lf 8707854076080038838292) (lf 64327672045651) (lf 64327672045651)) (lf 14020088513050675347548) (lf 113260637044800)) (node (node (lf 96218610196615) (lf 945837291984273428) (lf 96218610196615) (lf 96218610196615)) (node (lf 1827031) (lf 129749620391984) (lf 1827031) (lf 1827031)) (lf 3293449) (lf 1080943082922835984))) (node (node (node (lf 91269532598407) (lf 7600842277067709333544) (lf 91269532598407) (lf 91269532598407)) (node (lf 7852154917) (lf 1062960569982378058) (lf 7852154917) (lf 7852154917)) (lf 1639378441399517284) (lf 3162451)) (node (node (lf 14161240211) (lf 8265123229802647207990) (lf 14161240211) (lf 14161240211)) (node (lf 1459212463387459588) (lf 990868890009763852) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2023543) (lf 10939293760)) (node (node (lf 121506572181645) (lf 12818571332) (lf 121506572181645) (lf 121506572181645)) (node (lf 1108007568553951382) (lf 120952453464100) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056891) (lf 14631329882)) (node (node (lf 57727649128487) (lf 6375899172) (lf 57727649128487) (lf 57727649128487)) (node (lf 942187) (lf 1098976173398753330) (lf 942187) (lf 942187)) (lf 3440925) (lf 10469212184))) (node (node (node (lf 11476885643) (lf 131952670539816) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 81366276538376) (lf 135802102669479) (lf 135802102669479)) (lf 16175194287) (lf 3244381)) (node (node (lf 10000416900) (lf 16107044928) (lf 10000416900) (lf 10000416900)) (node (lf 981897982089117834) (lf 81368424153108) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528440393833) (lf 1597464)) (node (node (lf 1269903) (lf 122610311200776) (lf 1269903) (lf 1269903)) (node (lf 9224371956933029675162) (lf 134148203790372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663) (lf 1135026963804553306)) (node (node (lf 15772016811) (lf 93464864260138) (lf 15772016811) (lf 15772016811)) (node (lf 8929278100447367282850) (lf 990907373722501202) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247) (lf 5637668888)))) (node (node (node (node (lf 1204359) (lf 8855193845887406506012) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 105015306682418) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16040911015) (lf 3506491)) (node (node (lf 13892722831) (lf 1135002771931004974) (lf 13892722831) (lf 13892722831)) (node (lf 16845856939) (lf 97859890708488) (lf 16845856939) (lf 16845856939)) (lf 7718199347) (lf 3244397)) (node (node (lf 1946378251) (lf 14630469716) (lf 1946378251) (lf 1946378251)) (node (lf 102158438020456222141603906) (lf 801722102096216084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846315739) (lf 13087719478)) (node (node (lf 352291) (lf 1098983321835044876) (lf 352291) (lf 352291)) (node (lf 139103053766813) (lf 1098976173398310960) (lf 139103053766813) (lf 139103053766813)) (lf 17248952545) (lf 8855193839290336739344))) (node (node (node (lf 2483200005) (lf 10469670940) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 6980100164) (lf 3959873587) (lf 3959873587)) (lf 16040960235) (lf 3211591)) (node (node (lf 1812111379) (lf 9150666020136072118318) (lf 1812111379) (lf 1812111379)) (node (lf 1441187619047604256) (lf 990907372917112840) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8121131093) (lf 3187075)) (node (node (lf 10478164982626875818004) (lf 138555109113976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 64327135158293) (lf 91262686642212) (lf 64327135158293) (lf 64327135158293)) (lf 139105067180253) (lf 131952334995520)) (node (node (lf 100617059360903) (lf 81370840555540) (lf 100617059360903) (lf 100617059360903)) (node (lf 1585320401457348640) (lf 990907372917112880) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293453) (lf 9664364560))) (node (node (node (lf 9740061023700435124228) (lf 9297942731852075089960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 169332575715364) (lf 1062964968028889170) (lf 169332575715364) (lf 169332575715364)) (lf 16175177957) (lf 3391829)) (node (node (lf 15944596496403) (lf 12482936890) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027736550504854511682) (lf 801717702841729036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8121147447) (lf 837759150552727568)) (node (node (lf 270359) (lf 6375637000) (lf 270359) (lf 270359)) (node (lf 2040033) (lf 101167015542820) (lf 2040033) (lf 2040033)) (lf 1007727) (lf 16107724912)) (node (node (lf 57727112224777) (lf 115455096930340) (lf 57727112224777) (lf 57727112224777)) (node (lf 1990885) (lf 1098999267706437724) (lf 1990885) (lf 1990885)) (lf 3408159) (lf 783718697226534936))) (node (node (node (lf 15944059559941) (lf 1080956277062533160) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 81368424022024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8855513644349823500462) (lf 3408225)) (node (node (lf 1677910035) (lf 131948912214080) (lf 1677910035) (lf 1677910035)) (node (lf 61028197556295) (lf 1098959680723779604) (lf 61028197556295) (lf 61028197556295)) (lf 1693423836756607080) (lf 10940022812)) (node (node (lf 1564815) (lf 129749620613128) (lf 1564815) (lf 1564815)) (node (lf 53332555817045) (lf 1098999263142838308) (lf 53332555817045) (lf 53332555817045)) (lf 9445859000902036996286) (lf 702640708586242064)) (node (node (lf 1400973) (lf 12819300400) (lf 1400973) (lf 1400973)) (lf 7047258181) (lf 3309867) (lf 688152)))) (node (node (node (node (lf 1335435) (lf 8855220867485170778140) (lf 1335435) (lf 1335435)) (node (lf 26941189333009) (lf 12819300456) (lf 26941189333009) (lf 26941189333009)) (lf 66528037642341) (lf 3440961)) (node (node (lf 7600842263877932630150) (lf 131953073193006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2072763) (lf 120952453464072) (lf 2072763) (lf 2072763)) (lf 16443662515) (lf 3457393)) (node (node (lf 6107389979) (lf 16912449620) (lf 6107389979) (lf 6107389979)) (node (lf 120410953375891) (lf 990873288056537108) (lf 120410953375891) (lf 120410953375891)) (lf 16846119099) (lf 12483584058)) (node (node (lf 1466531) (lf 105013292957716) (lf 1466531) (lf 1466531)) (node (lf 138553297944732) (lf 120958627840048) (lf 138553297944732) (lf 138553297944732)) (lf 3195139) (lf 8264925050528321617936))) (node (node (node (lf 9933258885) (lf 131951865233436) (lf 9933258885) (lf 9933258885)) (node (lf 63225878437907) (lf 111057050353734) (lf 63225878437907) (lf 63225878437907)) (lf 16040943787) (lf 3342663)) (node (node (lf 5570453523) (lf 12214501430) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705503264) (lf 666609713080860684) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 139104933028083) (lf 3416479)) (node (node (lf 10537361549) (lf 1080987063388209236) (lf 10537361549) (lf 10537361549)) (node (lf 64327135043605) (lf 91266444738596) (lf 64327135043605) (lf 64327135043605)) (lf 17249050869) (lf 13826023502)) (node (node (lf 8486285992611741450374) (lf 105014500835364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248821469) (lf 129749620686896) (lf 17248821469) (lf 17248821469)) (lf 3375385) (lf 131951059927056))) (node (node (node (lf 5033271307) (lf 92364614402088) (lf 5033271307) (lf 5033271307)) (node (lf 11437260579116744491030) (lf 1098999263142838335) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1957999) (lf 3424599)) (node (node (lf 1677893637) (lf 136351925076026) (lf 1677893637) (lf 1677893637)) (node (lf 1663051) (lf 1098955282677366796) (lf 1663051) (lf 1663051)) (lf 16712130803) (lf 963859940119330832)) (node (node (lf 778267) (lf 12819300360) (lf 778267) (lf 778267)) (node (lf 104576584825608357357961242) (lf 1098976173398310948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950) (lf 16913031292)) (node (node (lf 1384614) (lf 129755190755364) (lf 1384614) (lf 1384614)) (node (lf 1990887) (lf 115455700910148) (lf 1990887) (lf 1990887)) (lf 3178789) (lf 95661806960664))) (node (node (node (lf 10537246859) (lf 9298167911833444024360) (lf 10537246859) (lf 10537246859)) (node (lf 12416630952) (lf 1098959680723648520) (lf 12416630952) (lf 12416630952)) (lf 62129722695729) (lf 3514795)) (node (node (lf 5838921751) (lf 1080981565829988416) (lf 5838921751) (lf 5838921751)) (node (lf 13893197967) (lf 765693303735009300) (lf 13893197967) (lf 13893197967)) (lf 17249018101) (lf 1134996726765027356)) (node (node (lf 4362346525) (lf 105012755988492) (lf 4362346525) (lf 4362346525)) (node (lf 51133398294557) (lf 101166210678822) (lf 51133398294557) (lf 51133398294557)) (lf 8658067553) (lf 9663873040)) (node (node (lf 15839084684) (lf 111063492804656) (lf 15839084684) (lf 15839084684)) (lf 7315693605) (lf 3211569) (lf 16107044888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135026961187029016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 134153237332016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16376496357) (lf 3408183)) (node (node (lf 1171471) (lf 8855274920576303972398) (lf 1171471) (lf 1171471)) (node (lf 11584834533905444192282) (lf 4563697672) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 17248952557) (lf 3342691)) (node (node (lf 10330320810210796666888) (lf 1117024657037197376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1695889) (lf 909808493555744788) (lf 1695889) (lf 1695889)) (lf 2056315) (lf 981877088682983464)) (node (node (lf 4362346513) (lf 105012756250636) (lf 4362346513) (lf 4362346513)) (node (lf 68725718556701) (lf 9002956955159259398182) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249) (lf 85771570872336))) (node (node (node (lf 872488965) (lf 10469507100) (lf 872488965) (lf 872488965)) (node (lf 35737416572945) (lf 111063492804676) (lf 35737416572945) (lf 35737416572945)) (lf 13282196226605860044840) (lf 3178821)) (node (node (lf 10035172900632860393480) (lf 1080959575597416494) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 532543) (lf 97863514603528) (lf 532543) (lf 532543)) (lf 16309182643) (lf 3309941)) (node (node (lf 14698111123) (lf 131956025983066) (lf 14698111123) (lf 14698111123)) (node (lf 1089990970752647314) (lf 945837292588253204) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 14020102025499227619436) (lf 1335360)) (node (node (lf 88859811084653856798556166) (lf 81370236370964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 778319) (lf 115454224400432) (lf 778319) (lf 778319)) (lf 3318163) (lf 9664200720))) (node (node (node (lf 4765048839) (lf 9150666010240467468316) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 134153237332038) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 13429788193594314408036) (lf 3457359)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 76969035464716) (lf 1663171) (lf 1663171)) (lf 136355885498596) (lf 3408255)) (node (node (lf 121506840682637) (lf 9150666047623862812768) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834326425623) (lf 4698013732) (lf 47834326425623) (lf 47834326425623)) (lf 16980549853) (lf 14362632278)) (node (node (lf 22542605918217) (lf 12819300388) (lf 22542605918217) (lf 22542605918217)) (node (lf 876645) (lf 990889780730953778) (lf 876645) (lf 876645)) (lf 3244315) (lf 9150666003643397701648))) (node (node (node (lf 13624254603) (lf 11274977320) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957911) (lf 76968229961736) (lf 101717107957911) (lf 101717107957911)) (lf 16175194347) (lf 3391835)) (node (node (lf 85771907383428) (lf 14362001472) (lf 85771907383428) (lf 85771907383428)) (node (lf 12175328519691862294538) (lf 9003001976861882023948) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577781943) (lf 1134996725959720976)) (node (node (lf 1319063) (lf 111063492804616) (lf 1319063) (lf 1319063)) (node (lf 138003407855819) (lf 120952453627940) (lf 138003407855819) (lf 138003407855819)) (lf 2056439) (lf 1135024766928781398)) (node (node (lf 10994736881380117200906) (lf 1098983323579875366) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1925283) (lf 990907372917112902) (lf 1925283) (lf 1925283)) (lf 3162407) (lf 102258876825624)))) (node (node (node (node (lf 1335429) (lf 756690503600504860) (lf 1335429) (lf 1335429)) (node (lf 131403384971431) (lf 97862910771250) (lf 131403384971431) (lf 131403384971431)) (lf 7047274535) (lf 3359035)) (node (node (lf 9731956875) (lf 1008901980485582894) (lf 9731956875) (lf 9731956875)) (node (lf 12550824107) (lf 91262686642184) (lf 12550824107) (lf 12550824107)) (lf 7852679219) (lf 3309929)) (node (node (lf 1261025489527668744) (lf 123159127523406) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 131956429406352) (lf 1062930883168043028) (lf 131956429406352) (lf 131956429406352)) (lf 16980599027) (lf 13087653934)) (node (node (lf 15100813457) (lf 76972794044428) (lf 15100813457) (lf 15100813457)) (node (lf 12839492374438441861148) (lf 97861098684464) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249050865) (lf 92368640737296))) (node (node (node (lf 1409392645) (lf 1080949679992602652) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681310224) (lf 120952655151172) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 7315742795) (lf 3293509)) (node (node (lf 10805715085) (lf 8855446057362144362542) (lf 10805715085) (lf 10805715085)) (node (lf 1564859) (lf 115454224400392) (lf 1564859) (lf 1564859)) (lf 68727597867093) (lf 3449251)) (node (node (lf 15944730714125) (lf 138553498501216) (lf 15944730714125) (lf 15944730714125)) (node (lf 51132995624981) (lf 9003001981259928535060) (lf 51132995624981) (lf 51132995624981)) (lf 14020102025498824900700) (lf 117658683621440)) (node (node (lf 127005338443943) (lf 990896931314827284) (lf 127005338443943) (lf 127005338443943)) (node (lf 1827023) (lf 134148203774000) (lf 1827023) (lf 1827023)) (lf 3326217) (lf 1116971880478670864))) (node (node (node (lf 13745036271623) (lf 783718699776720936) (lf 13745036271623) (lf 13745036271623)) (node (lf 7852154901) (lf 1098989372571549770) (lf 7852154901) (lf 7852154901)) (lf 1639378441600868452) (lf 3195219)) (node (node (lf 14161436819) (lf 12482773050) (lf 14161436819) (lf 14161436819)) (node (lf 1459221259480481796) (lf 1098955282677268492) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8121147507) (lf 734172510832263184)) (node (node (lf 14832345237) (lf 105012755791880) (lf 14832345237) (lf 14832345237)) (node (lf 1843415) (lf 6979715108) (lf 1843415) (lf 1843415)) (lf 1056887) (lf 15033720928)) (node (node (lf 57727112241161) (lf 12818366500) (lf 57727112241161) (lf 57727112241161)) (node (lf 106994141370981130044981282) (lf 134152767569988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077) (lf 981870486713761816))) (node (node (node (lf 13624500363) (lf 136350717116456) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 81367081844744) (lf 100617327796375) (lf 100617327796375)) (lf 16040943791) (lf 3277149)) (node (node (lf 85771907383428) (lf 16643981376) (lf 85771907383428) (lf 85771907383428)) (node (lf 1053955576127045770) (lf 81368558370836) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1693423836756623476) (lf 756694358065217564)) (node (node (lf 1564827) (lf 12818645000) (lf 1564827) (lf 1564827)) (node (lf 9224371956933029609626) (lf 990907372917112868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023615) (lf 1135026965952036954)) (node (node (lf 12550758539) (lf 990896932791222314) (lf 12550758539) (lf 12550758539)) (node (lf 1876069) (lf 9003002015344788996178) (lf 1876069) (lf 1876069)) (lf 3162411) (lf 123151745286168)))) (node (node (node (node (lf 1335431) (lf 783712101364776988) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 1098983324385181746) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16577781927) (lf 3350935)) (node (node (lf 11745222795) (lf 11677630510) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109995) (lf 12348424200) (lf 138001260109995) (lf 138001260109995)) (lf 16577896691) (lf 3309933)) (node (node (lf 3959660571) (lf 15033172052) (lf 3959660571) (lf 3959660571)) (node (lf 102157552558725185994768402) (lf 801722102230433812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315707) (lf 1008913531129298998)) (node (node (lf 417827) (lf 105013292859412) (lf 417827) (lf 417827)) (node (lf 138553499295962) (lf 12348588080) (lf 138553499295962) (lf 138553499295962)) (lf 1157563659344281824) (lf 783705504295010320))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 129755190755396) (lf 7717969971) (lf 7717969971)) (lf 16846266603) (lf 3227975)) (node (node (lf 3422724115) (lf 9298239972726016966702) (lf 3422724115) (lf 3422724115)) (node (lf 1441222253865320496) (lf 1098993765584617480) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 8389566565) (lf 3219847)) (node (node (lf 10478164982626875817996) (lf 1008919572671791182) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 64327672045637) (lf 801731996492808228) (lf 64327672045637) (lf 64327672045637)) (lf 16980599021) (lf 136350381572160)) (node (node (lf 127005875364007) (lf 1062954525352886292) (lf 127005875364007) (lf 127005875364007)) (node (lf 12987084341976450695200) (lf 1098993765584617520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326221) (lf 117657408552976))) (node (node (node (lf 9740061028098481635332) (lf 100066832859176) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 169332575715348) (lf 1098993770618060882) (lf 169332575715348) (lf 169332575715348)) (lf 16980517101) (lf 3424597)) (node (node (lf 1946329107) (lf 117660227125306) (lf 1946329107) (lf 1946329107)) (node (lf 12027664488512300269574) (lf 101164465389580) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7986896951) (lf 89619861864464)) (node (node (lf 778273) (lf 12818186248) (lf 778273) (lf 778273)) (node (lf 16644833494) (lf 97861098684452) (lf 16644833494) (lf 16644833494)) (lf 1007711) (lf 16644333688)) (node (node (lf 57727649128457) (lf 120959097602084) (lf 57727649128457) (lf 57727649128457)) (node (lf 1876163) (lf 120952453644356) (lf 1876163) (lf 1876163)) (lf 3440927) (lf 92363272028184))) (node (node (node (lf 1206973497100812292) (lf 1134999473396285480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 945837291111350280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1974385) (lf 3440993)) (node (node (lf 1677910023) (lf 136347495596096) (lf 1677910023) (lf 1677910023)) (node (lf 12322920488879339945998) (lf 747678906567671828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130805) (lf 13087506460)) (node (node (lf 8191210140627507527822) (lf 134153237331976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68725987057755) (lf 134148204068900) (lf 68725987057755) (lf 68725987057755)) (lf 2105473) (lf 756683904919994384)) (node (node (lf 1941675) (lf 12348809264) (lf 1941675) (lf 1941675)) (lf 7047258149) (lf 3326251) (lf 14362001432)))) (node (node (node (node (lf 1597579) (lf 9150368772665060474908) (lf 1597579) (lf 1597579)) (node (lf 62125695688745) (lf 12348883039) (lf 62125695688745) (lf 62125695688745)) (lf 66528037642281) (lf 3473729)) (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (node (lf 16980074653) (lf 6979715080) (lf 16980074653) (lf 16980074653)) (lf 16577880275) (lf 3482023)) (node (node (lf 85232590957988797898440714) (lf 123159664394326) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 133605361344659) (lf 81370840334356) (lf 133605361344659) (lf 133605361344659)) (lf 9298289549712696230074) (lf 13087752250)) (node (node (lf 10773348921001831055364) (lf 860285395295158292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 138553499295900) (lf 12348882992) (lf 138553499295900) (lf 138553499295900)) (lf 3219847) (lf 8855220860888101011472))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 115455096930374) (lf 133603213631667) (lf 133603213631667)) (lf 16846250187) (lf 3162443)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 666609713886167052) (lf 565315) (lf 565315)) (lf 139104933028069) (lf 3441021)) (node (node (lf 14832345243) (lf 1117015860944044116) (lf 14832345243) (lf 14832345243)) (node (lf 12544308438262509879364) (lf 93461709930532) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249050861) (lf 688163)) (node (node (lf 8486322021408760414342) (lf 105014769303588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248821469) (lf 134148204068912) (lf 17248821469) (lf 17248821469)) (lf 3408153) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 1008898681950699560) (lf 2885902347) (lf 2885902347)) (node (lf 11437512784544503578662) (lf 129749620686943) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7584211023) (lf 3473751)) (node (node (lf 46730922074117) (lf 138550948364346) (lf 46730922074117) (lf 46730922074117)) (node (lf 50033081278475) (lf 8117369110137863028748) (lf 50033081278475) (lf 50033081278475)) (lf 16712130791) (lf 981874338628845584)) (node (node (lf 188431) (lf 12348809224) (lf 188431) (lf 188431)) (node (lf 104576584825608357357895706) (lf 120958627840036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595) (lf 1008919577168183374)) (node (node (lf 12349415590) (lf 134153237332004) (lf 12349415590) (lf 12349415590)) (node (lf 1892547) (lf 1098993765584617540) (lf 1892547) (lf 1892547)) (lf 3195173) (lf 11677319192))) (node (node (node (lf 9731940485) (lf 9150666016837537234984) (lf 9731940485) (lf 9731940485)) (node (lf 136351858475176) (lf 91262015537160) (lf 136351858475176) (lf 136351858475176)) (lf 13577380161132323242088) (lf 3539297)) (node (node (lf 12282159251) (lf 1117012562409111616) (lf 12282159251) (lf 12282159251)) (node (lf 16040714383) (lf 801722100888240148) (lf 16040714383) (lf 16040714383)) (lf 141303956283577) (lf 783718705078321192)) (node (node (lf 6509830173) (lf 105012756086796) (lf 6509830173) (lf 6509830173)) (node (lf 68725718605853) (lf 945847186716393510) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521) (lf 79170474541072)) (node (node (lf 1433647) (lf 115455096930352) (lf 1433647) (lf 1433647)) (lf 7852564549) (lf 3309873) (lf 16643981336))))) (node (node (node (node (node (lf 1106053) (lf 1080987063388209176) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 134148203995184) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1892455) (lf 3424567)) (node (node (lf 3154255887) (lf 11677466670) (lf 3154255887) (lf 3154255887)) (node (lf 11585104751532957909034) (lf 120952453365768) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140753663541484) (lf 3178857)) (node (node (lf 1261025489527685140) (lf 1135039055815114816) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1974497) (lf 945837291111579668) (lf 1974497) (lf 1974497)) (lf 8389615707) (lf 1008898686447255592)) (node (node (lf 6509830161) (lf 76972189843468) (lf 6509830161) (lf 6509830161)) (node (lf 12839492374438441861204) (lf 101166478655530) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8657969217) (lf 702640712344371216))) (node (node (node (lf 1409359877) (lf 85767544635420) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 111057050353732) (lf 62126769446953) (lf 62126769446953)) (lf 13282196226605860028456) (lf 3195205)) (node (node (lf 10035244966473436872716) (lf 1116988373153251374) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 516155) (lf 1098976173398310920) (lf 516155) (lf 516155)) (lf 9224480056519836713138) (lf 3252619)) (node (node (lf 12550627467) (lf 138553095848026) (lf 12550627467) (lf 12550627467)) (node (lf 8929206034056095482002) (lf 9002956945263654748180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025499227619420) (lf 548928)) (node (node (lf 88859811120682653817520134) (lf 909808494965243924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843423) (lf 120952453627952) (lf 1843423) (lf 1843423)) (lf 3350935) (lf 79170474868752))) (node (node (node (lf 11208351879) (lf 783718698434543656) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 990902975072010314) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1639371844329750628) (lf 3490127)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 801717702841630732) (lf 1728707) (lf 1728707)) (lf 138554908754148) (lf 3506559)) (node (node (lf 14832378013) (lf 9298240000213807661152) (lf 14832378013) (lf 14832378013)) (node (lf 12618104422856248672278) (lf 111055640854564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980484317) (lf 14362894422)) (node (node (lf 57727112241189) (lf 12348809252) (lf 57727112241189) (lf 57727112241189)) (node (lf 942181) (lf 1098976173398458418) (lf 942181) (lf 942181)) (lf 3375389) (lf 783712100156669976))) (node (node (node (lf 11476787339) (lf 119858042454056) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 76969035268104) (lf 135802102669491) (lf 135802102669491)) (lf 16175194343) (lf 3539291)) (node (node (lf 85771907383428) (lf 14630469696) (lf 85771907383428) (lf 85771907383428)) (node (lf 99740291233317385788735498) (lf 81367081975828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577650871) (lf 92369915805720)) (node (node (lf 1564833) (lf 115455096930312) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675210) (lf 6979878948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431) (lf 1008926174237950042)) (node (node (lf 12550791339) (lf 105015709876266) (lf 12550791339) (lf 12550791339)) (node (lf 1990851) (lf 1098999263142838342) (lf 1990851) (lf 1990851)) (lf 3211559) (lf 12482723864)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (node (lf 855780147877691534) (lf 105015306403890) (lf 855780147877691534) (lf 855780147877691534)) (lf 7986798663) (lf 3391803)) (node (node (lf 9731956871) (lf 1080959575597252654) (lf 9731956871) (lf 9731956871)) (node (lf 12550824091) (lf 101166210138120) (lf 12550824091) (lf 12550824091)) (lf 7986896947) (lf 3342697)) (node (node (lf 1269787) (lf 131955220676686) (lf 1269787) (lf 1269787)) (node (lf 1728595) (lf 1098959680723877908) (lf 1728595) (lf 1728595)) (lf 16980599019) (lf 100066497396790)) (node (node (lf 303139) (lf 1062954524816015372) (lf 303139) (lf 303139)) (node (lf 139103322218715) (lf 97863514603568) (lf 139103322218715) (lf 139103322218715)) (lf 17249050849) (lf 756683907872915472))) (node (node (node (lf 2483134469) (lf 1116978477548437532) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333678120) (lf 122610311200836) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 7315742763) (lf 3342661)) (node (node (lf 87970662170764) (lf 9150593962542034059310) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564855) (lf 120952453627912) (lf 1564855) (lf 1564855)) (lf 8389599349) (lf 3506553)) (node (node (lf 51129237020685) (lf 136355548954736) (lf 51129237020685) (lf 51129237020685)) (node (lf 64327135158341) (lf 1098959680724336660) (lf 64327135158341) (lf 64327135158341)) (lf 139105067245789) (lf 119857706909760)) (node (node (lf 100616656707719) (lf 990873288258060308) (lf 100616656707719) (lf 100616656707719)) (node (lf 1843297) (lf 120952453644336) (lf 1843297) (lf 1843297)) (lf 3178765) (lf 1134986279256588304))) (node (node (node (lf 13745036271621) (lf 8264925063722461151272) (lf 13745036271621) (lf 13745036271621)) (node (lf 7852040213) (lf 990907373118521426) (lf 7852040213) (lf 7852040213)) (lf 16175177963) (lf 3277139)) (node (node (lf 7748434236364146507923) (lf 963872580610555962) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940565910645915652) (lf 747674507178983436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121147495) (lf 756694357259911184)) (node (node (lf 14832345229) (lf 81370235961352) (lf 14832345229) (lf 14832345229)) (node (lf 16711950551) (lf 129749620228132) (lf 16711950551) (lf 16711950551)) (lf 1056863) (lf 15033983072)) (node (node (lf 26940786647049) (lf 6375915556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1892581) (lf 120958627938396) (lf 1892581) (lf 1892581)) (lf 3522845) (lf 1008892084880637976))) (node (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 801722100888010760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040911023) (lf 3318163)) (node (node (lf 10470203524) (lf 16912449600) (lf 10470203524) (lf 10470203524)) (node (lf 1053962173196812426) (lf 945837291111481364) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1693419988264583272) (lf 837759151358033948)) (node (node (lf 1826971) (lf 6980100104) (lf 1826971) (lf 1826971)) (node (lf 9224371956382669815962) (lf 1098993765584617508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958111) (lf 1135030262339436640)) (node (node (lf 15772115115) (lf 1062942977796333610) (lf 15772115115) (lf 15772115115)) (node (lf 7315726437) (lf 1098993765584797778) (lf 7315726437) (lf 7315726437)) (lf 3195179) (lf 131948912050200)))) (node (node (node (node (lf 1597575) (lf 95667980976156) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 12348809284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135255904018598) (lf 3375425)) (node (node (lf 11745222791) (lf 117659421818926) (lf 11745222791) (lf 11745222791)) (node (lf 9224227823600260169882) (lf 4563795976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846332147) (lf 3342701)) (node (node (lf 6107144219) (lf 16107044948) (lf 6107144219) (lf 6107144219)) (node (lf 102158438020455122562727954) (lf 801722104512135188) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203) (lf 1135014320695902262)) (node (node (lf 1368227) (lf 860278798225293332) (lf 1368227) (lf 1368227)) (node (lf 123160135155868) (lf 12348604464) (lf 123160135155868) (lf 123160135155868)) (lf 3162371) (lf 95667175669776))) (node (node (node (lf 4630814725) (lf 119857237147676) (lf 4630814725) (lf 4630814725)) (node (lf 7718002739) (lf 129749620613188) (lf 7718002739) (lf 7718002739)) (lf 15906726091) (lf 3260743)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253865320480) (lf 120953259130888) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 8389566549) (lf 3375485)) (node (node (lf 10478164982626875768844) (lf 8265105228598277226574) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 51132995510293) (lf 101166210138148) (lf 51132995510293) (lf 51132995510293)) (lf 16980599005) (lf 138549404860480)) (node (node (lf 6715398561535624495238) (lf 1062930883168428052) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1585337444088922144) (lf 120953259130928) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457297) (lf 119856431841296))) (node (node (node (lf 9740061028098951421956) (lf 102265856147496) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 169332575600660) (lf 120953259155548) (lf 169332575600660) (lf 169332575600660)) (lf 16980484325) (lf 3359063)) (node (node (lf 1946361877) (lf 123157785346106) (lf 1946361877) (lf 1946361877)) (node (lf 12027736546106338197510) (lf 76970377740300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7986798679) (lf 10939924496)) (node (node (lf 221207) (lf 6375735304) (lf 221207) (lf 221207)) (node (lf 1794139) (lf 97861232902180) (lf 1794139) (lf 1794139)) (lf 974959) (lf 16644595832)) (node (node (lf 12349415590) (lf 122610311200804) (lf 12349415590) (lf 12349415590)) (node (lf 1876131) (lf 134148203790404) (lf 1876131) (lf 1876131)) (lf 3490079) (lf 11274616856))) (node (node (node (lf 1206980094170578948) (lf 8855446054063609479208) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 990873288056143880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129856946281) (lf 3473761)) (node (node (lf 3691192343) (lf 138546787287104) (lf 3691192343) (lf 3691192343)) (node (lf 12322920488879339913230) (lf 7748380189865518874644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905775554745) (lf 981874339434151964)) (node (node (lf 2214830105) (lf 860268902083624972) (lf 2214830105) (lf 2214830105)) (node (lf 53332555816989) (lf 91266444820518) (lf 53332555816989) (lf 53332555816989)) (lf 8658067577) (lf 783705503086870544)) (node (node (lf 15906201741) (lf 12818350128) (lf 15906201741) (lf 15906201741)) (lf 7852630117) (lf 3359023) (lf 14630469656)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (node (lf 35737416622097) (lf 134153237889140) (lf 35737416622097) (lf 35737416622097)) (lf 108807751488355205487820840) (lf 3506497)) (node (node (lf 26939175854093) (lf 138550143057966) (lf 26939175854093) (lf 26939175854093)) (node (lf 2072733) (lf 129749620228104) (lf 2072733) (lf 2072733)) (lf 16577880243) (lf 3506545)) (node (node (lf 12550643867) (lf 131955757547606) (lf 12550643867) (lf 12550643867)) (node (lf 1089990970954113218) (lf 1098959680724041748) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2072701) (lf 1008913531397734458)) (node (node (lf 1368103) (lf 105015709696020) (lf 1368103) (lf 1368103)) (node (lf 794719) (lf 129754720993328) (lf 794719) (lf 794719)) (lf 3227907) (lf 9150368766067990708240))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (node (lf 837769598262853778) (lf 120952655151174) (lf 837769598262853778) (lf 837769598262853778)) (lf 16846250155) (lf 3244363)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 666609715228344332) (lf 581699) (lf 581699)) (lf 1135043461982863588) (lf 3539325)) (node (node (lf 10805813397) (lf 1135030259721961556) (lf 10805813397) (lf 10805813397)) (node (lf 12544308438262509879316) (lf 97859890708516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17249050845) (lf 1335380)) (node (node (lf 8486322024707295297670) (lf 4228251684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2105569) (lf 1099008059235991600) (lf 2105569) (lf 2105569)) (lf 3424537) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 1080956277062369320) (lf 5033385995) (lf 5033385995)) (node (lf 11437512784544503578646) (lf 134153237332072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7584210991) (lf 3490135)) (node (node (lf 5704458261) (lf 1008908577555513402) (lf 5704458261) (lf 5704458261)) (node (lf 12175328519692063694914) (lf 945832893065232396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712130743) (lf 1008895936393117712)) (node (node (lf 778263) (lf 12818350088) (lf 778263) (lf 778263)) (node (lf 121510733439179) (lf 12348882980) (lf 121510733439179) (lf 121510733439179)) (lf 2105591) (lf 136352529055828)) (node (node (lf 1507497) (lf 860285396503117862) (lf 1507497) (lf 1507497)) (node (lf 1892515) (lf 120953259130948) (lf 1892515) (lf 1892515)) (lf 3227941) (lf 1008901980485435416))) (node (node (node (lf 10537279629) (lf 100067235512366) (lf 10537279629) (lf 10537279629)) (node (lf 16644513974) (lf 3221520392) (lf 16644513974) (lf 16644513974)) (lf 13577380161132323242032) (lf 3162467)) (node (node (lf 12282159239) (lf 1080987063388209216) (lf 12282159239) (lf 12282159239)) (node (lf 1071978770998050958) (lf 101165002260500) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712114361) (lf 92369916002344)) (node (node (lf 2214797329) (lf 76972189679628) (lf 2214797329) (lf 2214797329)) (node (lf 68725987057749) (lf 91266444984358) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801) (lf 1008885487810838544)) (node (node (lf 26941189349415) (lf 122610311200816) (lf 26941189349415) (lf 26941189349415)) (lf 7852564517) (lf 3391797) (lf 16912449560))))))
set_option maxRecDepth 524288 in
private def p18731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf41684689857a314233dc43118a519be15f86888c8f0fd46124205855608120f2c19303c9078e0c981e285cf0b041734623830a2fea169c2bf05a50b6615f82d884c30aa413041a78322069a0d1c191034506960c881a4840f0aac10342038556080a171c2c105c50976154825c84b70aa412d4287854e0a1a104c2ab04110c4e1528bf2856f0a9415b42b5854a0ad2159c2a505650b3615e82cc85930af416442d5857e0b5216bc2bf05ad0b0e161831286330b0c18c431585860c521aec3a106b90bd61d282f48ba3188c2e846218c461882305c6230c15170e31185c282c319ec0b045cd8cf6173230ac67b0c8d16e633d85b88b8319ec2e045e38c2a178a2dac6150b6916b630a85ac800b19bc00245b38cde16ca328c66f0ca11a6e34e869a8c8b1a7432246558d5a1952300c6ad0c01196e356865a8d331aec35c46658d761992329c6bb0ca5183e35d860e8bff1aec2ff467f8d8619fa2d1c6c30b45198e36186628caf1b0c32b46438d86190a306c6c30c19180e36186028d0b1a64351466d8d3219b208ec6a7023919ae353866a8c7f1a9c31f45b18d4e16c22fdc6b50bf5176635985d88b2f1acc2cb464b8d66192a2adc6c90ab51a0e362855a8d031b1c2ad467f8d82156a1e6c6810799176633f83cc8baf1a141e645d58d060f320b0c5d702c117462ec81608b8b17540b045a38ba2058208ec5c5023900162d180048b3f167c002459b8b3600122cbc59700090a16153828485130a9c144428b854e0a2a1adc3a106b50d1e1d1834686930e8c1a442f7874a0bda170c2c105c10b9616082e485bf0b0416f431785860c5a630c39f07690ec61cf83b087670e7c1d94af783122bda077c3a901dd31261638c788577162415d4c4788623182193c4a5064d310e1628c46982f0af460b4c39854e310a606c2c518912ff615f8c38875b0ac460643ab87262ff2108c2b10421085e158821685ff0eb417f436787520d9a175c2c505d50ba616282e884e30abc1384275855e09d213bc2af04ed0c7e163831e852f0ab414b41bd832e06f20dcc197037106fe0cb81be847f066c11f42438336090a190c2c7064106de0cb81b686970eac1a5426f855e09ba139c2af04e5091e0cd82468483066c1204245833609120f8c19903e10bb616282ec85df0b141774325858e0c921b7c3a906dd0dae1d4836a86d30ea41b4436d87520db261dc19b1875306e1578c1a991f041c646c6750b7f1ab42df4c8b96a214845a545d38ba6058232fc67b0cbd181e35686069913011c0ba4af988d6121a352c62d0d492bd657a8af8812f025c04a802296fb31345c242cf857a0b3a57bc39f0b120ed2191c2c706452bd657a8af706762df257ac333065e2bd25ecc33317b1321e19d833317b532160be8c838cfa04cc2e7c6230b9d31ee0c48c7a9903046c285831106b50ede1cf83b688cb119c23283ea98ff19d4355c6ad0d552e161cf817d07020ed25c0cb2d17c20cc45f64323894a0c8a57ccaf9170a0cc45c04c7d975a2c3c1988bb4864703341914c7b873e16241da8c45057117d630a85f498f3030c1924415882a104c2b948918446224263bc2c701860c8a61fc58d187d31d6163832298e71a342d5c66f0b5531c6043820698df15dc2578526842b0ac410a4c6d87e6108a635c21118d311bc23683ea85970af41654c6787e60b3a632c5790a4d318e156849709360a5a630c19300c20792168c3f905a118b6337862c98bf100c2a184c0956715142614aaf95662ae41978aae98bb038c0994c5b88be0aac1118087040931662be82b698af0af41fc82cc98ab312c2c5857298a701840f14795843a089c3ca4327819a0c9a12fc2a904bd16a62d4862685770a9415d4c5180560b32627c6170bef1b0c2fb4c4d8ce6172635d85c89897143c28683ea8377065c0dd4c4980ca0bb2623c06505dd311630f86798cf619e215dc1890575310e285811b051131061568519187f11942b94c3d87520ab428d85729877129406682428d230f34348844a9873104402282d8986f071461ac18f1867014c618c5dd0b531ad42d44c2f8b1a1522616c6930bbd30ae0e9818e985314842254c278b321892612c1d1031d308e1e686918d221acc33f4c21885a111a60fc42f088d3076166844b183318a4349c6a70d2517b660c85ec9837139c08082728c7b18f460cc6b30c49305e1fe803506760b4260ac0770c7a1acc2d74c138b8219ec3574c0d88d60852077c51106d503a6077800b01d111361628c0c889311341e28448982310b42254c0d888201b417645eb817e02f40ba45e5981a1792109c2b10425169e2d385ea981f17a431cc66f0c7118c6359863c8b3316643184c0d8d661a1a327c6b30bd916862d0864e8d13102c16b459d8b3a1a22319c59d0c65302e2d285f28c8318f435986908bcf1ad42f3420f8562083a2d2c5a50c8117be2f386b50bdd30262bf84ec980f1acc2f245f18d4e17c2602c40d0845300e06180ec980319dc2dbc69d0b6d2ffe07f80fd00452ff6288812106d52fee043821f0151132630686c30d6d0ae615282b8898713241e984c2833b098c13f418f831e067211ec19707b608f40df4bf98e960c443a34bf7808e01240ba479f844208ac3cf4bf5807203b2531cbf514c600940148aba94c72fd4535802f14c52fd6013802d006629925f9c189056d) (ReplayFast.packedGroup 6 0x124631282cc880f0abc15881b7037200f400883d912c6259417682f10cdd08d601b82bd092206542168235080e1752248c40b12c5101e31682cc846b0ab41578237046a22da16cc23912a108ee61089d084730ab415782b105b207040e981b7037227244e689db007a00441ec8407005607c44de823913a20bb4178866f0b3218943444239885e0af40ca82ad055e018416686250bb2165c11d8239116d0b6616c8a21139a123e01b8cbd059911de514818e85b30a8c2d589c91292276c15f82d913a10afe015840b00860afc0ca842d059a189431786270b3217642d68d6885b300ac4a4840b00860afc0ca82a31ae226f4217894b0d1a1754210842309261244247857f08ee1a0432f82cd0c4a18bc2cc85ad05b234ac02a4a298bc2252e31686888b57102c02182bf032a15a42b88173054605b40148d73129628d40c78d6b0bb617842ee89e90b3216ac2ce8d7105b2014c21082ff144a0d0c04e8475085a1764186848909260ee4514836d063d35ce3448029197935c615682b11adf110403681f09adb11ec2104a1f8d120abc313859d084613a413f8a1e9ad7102c0218195085e063c2ed85e10bba16642ec85ab1ad3167433782d90926124424780550842108c22e8d2b0afe197c34043cd879a108a6b3c22b0446221a6b2c7a50f2e08843dd4c319862063a328c6510bc1310e21b8c429ac700440414d6180b617842d9807685a7102c1694d5f86be310a6aec06108620b926adc6090b82041a123c2ad055e033425282469377126c1204997932e26ea4f2c05900ed27861fc86c093bf0ee41ce45b18b62177a4cbc99713be278412589e51ab30abc27f827e9aaf13a413f4d558816354e02182d898db102c6364d51818603aa4cbc2ad055e090467f849b132e093c4f24d4d8a3e04ac150427d9a9a09f26a7c499189135362b182af0ada09ec2814d4b854e142433f4d498c06185a655c587030a08ac6554d47806e35161648cbd997a063a6a1c199032e08426a0c591090d127e251849e9a7f134c119825c99d7008c04b8cea9a7b084c10a81eb035a0faa667c08b199d34ee2af856b090d34e626880f9069134de1ba85070af605f46128cc69a6b03e42c08d33830634c608385bf0cea0eda697c1290a360daa67ec57b19f934b6046808f0045324e64982b8825b142414440a582f219c433b85a30b6e04b40524cd9830e3362130c4d901f60982695c0f909a20d1a694cd291a562d7c0e78b9c9a5707540e98b409a532a5455481d11505349e1db8d250c1619f263cc17d022e0ddc63c8c609a4b03dc26982609a470a9c284845d0cfd3486080834a8fa30dd43e84d1f8a0e30a268ec1830215346e26884ec818f032c06381749a3303dc07c88bc9a2f1604660c18319813196283837918c934560c0869c84db08f413646a58d4a12e267ac0fb19e9344e30786189977061462d85870bee185c15c45cb822e0dec62e45c7830e171665d80a8814304541538179014204c404f80a30b8a16fc08240a18b96171c2df85a301420412683cd07024a08fa688c041034d33de2388cf69a1f083c686c17104ed341e61d8d070481342e09981570209342606b81770265341e251836a9a0b191433b4d03846630e2680c37f030633f22adc0fb0ab533fe060823e99fb3184612cc250a4d156e1d182a709b208cc12f860b0ab530a62bd8c2899f7025c10a4cf9858e0b141b4415988b6056267bc099042933d626c825e99e712dc0718b2c8b7b16f409846498ba21922678c12502e933a62af856119d133be22f819f0d4d33b62e7852699d707a410943cd8b3a0f322d2c2f705ea102c2d282e499d306a410a817104e9339e0f38c5181323142672c5b50c5d17ce0f28041000a17ca671c59d0c4d33860cf81dc99bf30946304cdd8cca19ca66dc5cd0c3d336604480a699af32f41674cd5831601fc057426d84da090a646c3b7191a0432669c44b0d2f16d434b4cd18b1a11542434ccf88c60bd224fc49f0ae533362318204999716742ee45a58b4a1752664c03100ed331e1c18cc58af63182661c1150a120a2a294c52919371a6430c4159810a056464d4cc1876e32340854cbf822a04d609a85c90ce60eca65ec5e30c5d32ee60083b69973022c17b4cb78a360dba65ac45307d532ce03e8079004532c626c80fb069131c622e8c70995f087c0438caa995b00e40414cab8572324c0534ca588be08846524ca98122329e0f38212994b326435fc6a108fd174e2e485d28b9f173c35f4ca38236142c1454c2998523182650c12106d9316662c847e993f04a428d836c993b03640994c9b851607841094c9982f63252640cc81192f187c33c83b6992b161c15c4c938b72187a648c091042532062c482b898f3313409a4c7181120bd2635c69b09010c4e2c4831298cf14441b646a18c421a822dec5c90b79316634f83b698a7170430f469f8cf21a7a628c471042530fe23182068b4316843154c378a0e0d6a614c529184b1a6433945f5839a2d322ebc5f50bad307633f867097f700142ea4bf382c21a023cac08901511b265a183fd16a11b1e1978b008d8b11ac10846c3819a129412240ed800e004c07646c1857a307235dc2b118d51ae60148c36876b16041da46b587ee30a2359c3a119011ab60158c668a1f143c61f46a7855631c2351c2290f291a761528c5885a3)) (q (ReplayFast.packedGroup 6 0x350c6754caf98d234f2646c18319192f260c28bc8876b15dc1da499b87de266a652c3751a3d09b6024826c98d715ec6804c5f8b0e3292623c185195d30b61c28cf2985700bc0c74c1187f23042610c22b197528462008a1092cb07344b2494d806e2532609c17d198d1ab615e86ac8cf7064c33d43ab87520eaa5ebc3f30d110bde269825e828b318468282f68017006400580ad028a020a5e4c21f0566313c3534bc38316023c0ba4b21866a0cec5944b15962a092c1248b20962b2c541278bc8962f2f0c5e5824f162d2f0e1258249165d2ace5eb824b178525560ca81c503862552540c181020d29be0bd818503021dca3f5ca6f01c6035c3f54a6f8f92037c4134a6986220dec5914a5f8466095252ac08908ba0bda526c5610ace1522522c3a919e128e62c08d1a945319f431082ba857f13fc15f414b829603a2510c6390bc1277601489dc888b18a43498444943f00e40a480e4942b0524074435986520d62509c2630481284601b82cc941f041c504cc53056d27c600c80e48d73010435c49ed80de07ea4f3c40d008207340d249dd87ea30aa4eac3f5031d192632482f493a30fcc0e984228bab02242e344918c6212422dac3a707520dec4e84077806201dc2da85d493a30e0449149cd8936270e060824485af011420882d69283053407448f7991e318231ec63d05a122a647b8941044222a24dec49b048926a611589a893731a642924805993614923e6c7cd1372200c1c1880493730ddc1be88089363022c66649ad874e0ea41ca829f072d26a62c3845d030a1a7e4d482b889031a7c24049a998d6187202bcc3100ad26860ff81a48187030c1904327858e0c9a4cfc57b0a5907660cb81d8876b0e7c1bf84ad076a1f4663f84ec8f9b1f343e887ce933b338c210499b83aa35b211ec263047a090a4ccc0450349265e3078288932b2654125824d14d52656537824f1501264e1468263047d260e288836686b30d644894981886e0bb24bdc44105dd25de02d807492eb0e54090839c92e304841b742e380b610b4171496d8816010c16b41bd84c606f24b2c40d1a21179e20584228b37179c2cd496384c6090a4acc4e71a412536017802914d1220e0e1818e8d83160c15b85d909d90c5e18b82470d82282c12489a08d830c5c12386c1130209244bb487f89fe2aca360c8830d82267419b833b142221fc50a46c19106253412486c1135a092c43f89b88d830cd419489b9135212644cf8401006e13fc2618c5f0a3e26d421786c0929b07cc4cc8337067627b443f89f09107100401b888319ae100401b8195031e071c4d848838492100401b8195059e18bc2f1818f038e284a43fc2ad029e151415046b189fe130a34ac4ed0572176631086b08913160c15c4317848e270c4bd8195055a0ac40f989bd138207fc441819503e626f44e081ff055e0ac4119887e848f091c18b897b13920ab415782b1047e33fc1208019132a0f8424d81f113ba26f42ec82a1029e07e424489d50a42276a2ecc9dd1392265428f848983f2276c21784890d2a112a244c62d182d101e60381a4862f091c18b83fd13910c5e12385d913b9091e118824708020ffc2034247929a122418b8247049e176452f4647801600640414247848e26a42ec89b9065e266c01b8195038635122ecc2ad055e26ea244c2ad055e33fa18bc2ad055e33fc4a68247055a0abc18b89a909120cbc4dd89b8891300dc167862f0bc6191c4cd4317929a00dc0ca840d048e0ab415782b1049e08fc12080b1003212241f0849b03e2264c4f88a5506620c5c3238a04862f0af40ca81910bb6192c2ec8317085e10c41ab8a61188629324a6c231055a0abc67f8407049e26824a5c42f0d69252661684468d1b1a34015802513091a364af803112991a1620584208cbb088c11587da8b5300ac16785a900a5175e21885d7188d17b62f682cc8c8b00ac2d685d58c5e0b320cac1950baa0fd41f989c88bab28c420089d8832b06544cb454187b21162260c6450cb909f6201827c897303e468d848d9826041a23bc22b044622220dcc4030a8212fa0cac1b903290afe2a184c28547010c02a427d88b20f8426041b98baa06e44e48a0b0546092451c89a10806150c23b41b98baa0abc0dc89c3138a254401582bf13ba1234126899504fa147c2a389d5066a0b3c31586851aae12e213ec2ad054204ac0a6814903ea27544bd89bd066a09f416742bf837235644e2427d99ca27920dcc03704fa06e415f854303ea07e40c785e10b660ab4150812b1ab2279c4f2898288ef0abc15884c707b606fc16cc007002603aa15fc1b9148a297c2058a1f12e906e615782b1038206e41e783db057e297c0e98974857f150c263427d806e1754254824b1412283c50982350382063c2f085dd0c5a167416784b318d908d6157827c832b08d42ea82a3032a27641258a12832b175425482af057e27344ed89c3091a27144a88195038209f215fc5d5049611da151c9c90496282a0cac02b1292102c0ca82bd05460afc4e88d71137a10bc2ec862518ad08d611a82d9080e17544e18477806e25640e984768bab0ab415782b10b57090411f83db002606fa203c2ad055e28e44dd8a0a85b30ab41578a5f1376284a11ac235146225b44ec80371402073c23b423980b201d211ac23905b2257c4b88235006e123c0e084070b32) (ReplayFast.packedGroup 6 0x1e043cf8905043e22ca3cfc79f11211e063d687c48eef30c402a465d8f0219743bc82210eed1ea6111888c8f031fbc3c0821f0fc11e6e3cd82210f511eb63cf87ac9163003400d8082915f001c6b148458c8e09122e7c5670ad6173a104c08b041120ae2018458904315c42b780c5189920762c382b680d701ac66d47ed8b060ada1eec3dd09061fb2403c37711cd1fb61ee8433060a211212dc0f704b50f76185830907ba23ac67889288fbf088444e43dd83be0c2c18283dd00fe31122dec22111610f7613f830b060a0f7418485710ace15bc2b0856b03b6065c20a81af04d211cc21d81fb00de02ac0568cb302ea031c522810f02460d2c410881d0fbe184c35787ed100e20ac2de88f8900f239469a8a3901ae093440347df8cf223946b987df0b7a20aa40ec8af103a2bb447e4dd38802123a6e8c49b0485373e205899a986b00a461a4dcd809225126d1c18902fa060c3e44cdb887607c2622c5710ace15bc2b081db082a336a616c0d702c9240e481882a82cb16146d1408f82ca3112025c08f01fe012a47ac3cf1859229e00a8011000e06bc5ff804a905f25140ed482991ea0884453481d903a20ba3f6c7ed0fd1208667888af0fbe240c2c180d711e1201e4108c3910511fb611087dc8fbf201c3ef87ec9b9717fc30c4dc9900e1f7e11087de9b8f07ec14c81f09b8b1fb40bb882a9b8703e46cd4dc1833207ea02bc3fb00ad336e239843b03f504de6da8cdb026d2116239841303b5207640e82211089240e4818842985b0f44239490384422062478c17b1b6a336c09843e391e2240c616882a87bb0f741f149458ae2159c2b785611b81240621c82ec915f25144808221115d33d61198cf49b8310540df4da189a236826dfc439181936f60c18c6e9b7706640cd872f12761c626dcc11702c131be257858118dd367607c84d11b3936de1be88e69a1f06640cb819b1a1d267e2bd837f133d34962b38561090634926dac17b056d36ce0c383b69b630dfc57b4daf87b60f842394b6b81ae05dc5b582b69b5b03640c083850d3a2dae30d861f0b7e17345b54dab81ee134c2464c838b12320a47bc57b11ed369e2bd80d71b4d349e2c08d2682670e1409943e387c611ca62ec11518b923de0c180df06fe23da6d4c1830769369e1c18da29b4b065c0cd827098ff31fc2774da382ee318433a86730b7e17245b5cb6b020d31be6378c609b43352c28486b70a4d323e2c284ad06fe367c277855108f6148a619c02918662772641c18301ae323c1c08b8502ae320a6cfc577095a13b26cdc1811b35367606f84b30919366e06b8a0e99ff060c67f4d2799c2349a578caf11329323e0c180d9191e2e121adc11b06b513ce0cc819719c513be279854d09dd33060288cc098df19d433986ab0d3213b42a88c6e9b3312cc49945cf86de05a41a541338a4e173c0994d9785b6333a6cacc6b11c5364e28482869b0f1aac34c84af1b0d2a460e881c3152133062bd8cc08213037c0844b3b83aa07240e78b3a98d7060c1da84ad0aa231aa1c9c3931941123624684ec9b2316041db4d8d8c0636326c7c0190026026a6c6c60d04b607fc1434d8b8b76041a6c4cc8f076532162c08c8496af035c5ab4cdf820209da4cfccdf133d34c607d8346990b060c1db86730b92035c6988c8d02ae028c0984b59990a318243ec58110f92bc60ea81cf15e12c5e58b8af195e22d645ba4995932a17022dec0f90b79361e292855109d9361606b810696b309341278b589b0718e44cc4d818af60dfc6304d7f86220d1a23ec18308f935f60b482769af703dc17b4d798b02349a2dec0d70b7935de6298a809a4f060c6934d758b0a0eda6b9c585076e2c560c187e895e32c5c5784a89962a2a222dec1770b7a041a688c38f06d9342e0218ceb99d61a12081c5eb020511f62c2847d076d015e01480569413060406b8a09021131e66298108989b03240ba4aa7805227740218c32880f101c2ed499988222662552c0c91ae529e60bd869c8b63199430c4239805e08e42d8818e820b035c0824995932a29ec1248aa6821b043453c41538066063a086c24915490426086815302112d5e0bc838318262d5c33a8673014616fc2e48d0a96d7055c0994b578706304c626813695db161463c4a8996d62bb41268b5694fb0e0c57b493b82520a5a3e8ca7d03962a222f2c4ff050110862f284208b832654545411d8b060604688410b91e633c449d40db895e1f441db40b389a60ed202fc4af0aee02241d2817f09da1abc35485c10c2a05846a5867f020e042c17a80b300be141c06b80db009a04742cf4d73851e09126b8c18309a603dc2c083b70cea16fc30386ab05ee041c12684ec94d3035c5344d6d963a2c845974d6b81be12cc12b4d698aee12bc2764bf389a603dc5f94d498b0235160c183b6966b093459a4bfd98320b422f7c5ef034918e62f4863917f934f606b82569a4b0ee42a44d2186a609fa68fc0430b5134466928d49056d34160138a849a03060464b4cff876e037c6474cf389a613b2678c189192d03962f580e4988b05c40574af795ee31141894c978b12325c1894ceb98e6014a4bbc2f9089916ce2d9897699cb31fc1db4ce38122083a23ec6770d3611f266bc4af125d3336106847282c7058c0b580ae933b26741664cc7831602ba65ec2230841175e16085d69977))) (q (q (ReplayFast.packedGroup 6 0xe7c48a4ddd801a007c07349f1801227c24cdc99b13f100061d283a10001376621b83ea892300c42488dd885cf0e941d0806108620b9a6e6cddb1b9a0e1a170c0c101d5000631a85990c7e18941708001059937661d283a11bb1168619a838787420e7c1c3448b865e0b3c2d083a10746122c16143878a420e1a6edc3a5074210b416f42d3874a0e8c1694dd980b60b826ebc5a11bab0e841d180b70629373631886689b8b16646aa4db780860b52328c65106290176327805d03ca04642cb4cb5802606bc11f42e5885a0b92441c40111052fde2f189dc96ab0abc26f85729627113c65a497b80da25ea56ecbf7037d1dc63b8824f04962c4a565cacb04962b723b8caeb049a2d523b0c49f04811d7e3af876109661dc23afc4b7095e1d7a24ec4a1093a15ca270c4e10ae612841a54b6386562d8a5b6c32f16d936ce48d84af123136c604a82129b472c7c1248bc6892f15dc2848cc30992149a24ac497092a15ca6cac1851167160c45982b8992b15ec1bf84b70a1230941d84c3f811630fa0d0c46303421a9a649c4dd09b60faa644c46b188b11546a0447f88ba11fa563c185192602a255dc22b19290cce07c84d10b060ae430d85bf0cb61aac5408d2b066613b242fc5851b6521462c585488f272aec1268ac6863b0c741b747898f1221443c9821f10bd211e6448c448f13211c11582210f11211e42382230f152fbe194833517dd085e0cb82169b1b06143504d89830a0ae25f6c37906222fb263ecc7d17c532066408ba717720cec5844ceb866e2e925fdc379095a2e025bacba717660cc4584489d8c36185c303860d113a097a4a1c5670aba121a35fc5870d7e0ad2409c04308f60fbc0ea8cea9017202c40982211019241e2c2857b120d210e4a1894706fa210a456c8ad17f509b6062826c887710ec5ba478382fe1e0a688c5111a2132e62318cb89ae70fec61543938a220e4a324c3a50c9133966728d7499fb089c1108848999b306416442e988720ba244dc21911352bbe5778c7c98a7314c159466b859e0e1c314c66b0c512b7e1998ade98fb2fbc1988b2e95df0cbc19d8aef038e2c9254ecaef153a2bca577c32f06762bba363cd8d0d8e31f2640cc81161e0cd45804c8186720cdc5d648a58432089c4524a8d812202ba456cd730432089c45647d18fa22a325fdccfd10b91f663ec87d504421f4a5bdc95906a92dd62098ccc956b060c6c446a1992a1a846404a91866a0ca455a4045808a2fea3e8cb3b15221f425afc84d10b608844394b3787fa2dd2554c3ff177d2a3e59b8a83151e2aa259bcb7b166e07345af4b7b83a607145bd4d91882606ea5bbcbbf06762c32547c1c7151d1b2636483ff08022eb253acb7714e629d41978a7a96ef2ddc19d833115692dde558833315592a761988b6e951b17d454e8a8d14fd17d65bb85f516652dde0e981c516ed36366c68c7c960b2c145848b0106b22c1a6c6c33306762e92546c1d3038e2a326bdcb6315d60ccc5b4413582fa04d23edc21d0fb535ce47f821d111933f643b8221109d20860cd8820915712944554cd3806629ca647c3ff047101d6217805919a601d2618cc31191d33962c28480997f05f465f4c9786ee244a647cda31b893216591832f163532062c3847e8d8f1b1c5834c598b0a3162626c1890b12320234ac58309a61a52618cda3030205ec3e74a458122335247ac8f51861036e2c080da9373185c306889d1b1915be14681fa80d716046728a3880cf15c42b7843b03e201ac0338174916b0bdc44ec15705111f1645a822b0f89205e256837f19f91eb60c2869c88ef0d3447243dd88ee0c1c1ee47a98aa226e21eec7a9053e0f722ecc4af0bb234521eec3dd0f3e1eb440b88e91033087c44c48178f5a22745228d9511dd1eb61ee87a519e21ee23d4c3dd0f521e7e3cf877a8f5311dc18387a9113a1eb4412821f1a0220623d6c7ad190a23a23d6c21f1a0222623d4c477060e0f743d28d010f711e7e3ee821f0fd117662ec84ee8f031e14412821f102d017e26880f900bd069e02281a688ef1e7c14f87a907ba19743c08477189a22d42bb817f0f5931360bf8c970f0111de1ee865d0f521e043cd8477116a31ac626447782fe08ac3e28d910cea19cc3558699191e11da3cfcd7311d635cc1ee865d0f021ea42c1821f10362824051879e9ae7359c3d44c9d870a32723d4c7a907ba1eea3d4c3dd0f51265e06b80f7046604540508d7b0aaa265c3024d6987223282450c089010e228209bc0d7026d358e6db88ee9a6b077c13481da9a3736bc47a84c49167176468d47ad91661eb44794c978afe325a3cfc5830f3d325e23b87ad9b3a1eb2644c477189b31344794783830205dc3c146a98d5235a245ac7c5043e22d2626c21f114931163d387c104421e62618c43308b12bb60c38d90948b061c64b45238d32148a482cdb10f651e7e115821f0f3e206a410c821004523f62b8856f1b9a32240df48fb81be12dc19f489d91da087c44e47ad869a1eb247cc64717e922ce115821f113522ae066832491230e3c2a4488b91ce0c4447247c5920e088c44941458af605123d4c7a90f2d1b8637082210da91f0e44d821f11d51e7e06b8d9b02ae23c23cdc79f0f351eb63d68223043e23ea3d4c2210f491e7e3cf822b0f511eb6445822b11551e6e3cd87c28f3f23fc10f88ac8f03) (ReplayFast.packedGroup 6 0x1d3c3ad83bb092f020c16282c70e3a32dc3a543bb8eae1d0c1bf83b10ce61a642c08df487230e445fc43ab865e2f921cdc4ad0eb50e4604182c5058e32dc38e4169858a0ee45f440838eae05a41f383d5075612fc163839b01060e443a1874b095a0eec4ac874707722fb2041c0830de90e6e0b48757058e1d0c3a7835512b237fc1cd43bb8eae05a435487128737008400b801d001e36a437443678a12062440b43639a621964332408382560f9c1ea83ab097e1d5c010800f058e020c1cd81690e961d0c0738bfa82d30eac3ad40838756020c284875a8107197c16282c702d2020c2b283b906cd05a616282c70aba0eec1b3408387560a9c3ab82c5058e020c67c836f06e2159c0b48def0eb61d0c39d8577095a0e9424b852703c21a64648870d08c61ca434189591bfd05a608a83ab0eae008400b801d001e1d6c3a186d90aee12b40bc8ced0dd1020e09583e707aa0eac25f8757003a003c340808302d21d6c3a186d9070a12b455c4169858e05a41a5816d07520dc41b1857308b61ca61d587570eb61d0c3a38577095a0e8c6d046818612197e1d58dfd0a0a0eac3ab874f0e8605f440b875a8757197c16383ab0dea197c6dc83710ec61d5c3a1874f0b0205f45c286730b92317232fc74b0a161ca415387570e860c1c1d08021002e007400787530d020d3432f86e911361d1a3b2c3010e751a062bf82c70eca1a04572c4d109a62b943a347298e961d3c3948af706e61d0a698c3111a6137fe26987129bfb0b14163836f12ea0d9a6fdca35090d01ae0c4806a9bdf0b146f74df9812211fa6fbc1e10462364a38ac2c709a2134c38a47178b020b1c2768a3909a61c5a6fac5070a4d148e2918672941711745054df3968237c66e98b949bdf024c17f4ded8042005c00e800f0dd105be0b7857284e3137c138431987460e8418c494980520fec4a4818e9a1310040c7476588be11743868ded0e7519161fc844718321a2202ac64500a9069e20881a68e2f1c5c4ac87648ec70e3c6dc45d38042005c00e800f0dd50aa607b82a90ba6342238ac71512b21d8a572c9590e250ec62c083b095972b2c5724db9858a0b1c4c14ab995ca2ae40518bb887230e446dc40a9830e02a442fc5b70cee217a6f6c471058a026417f4db9824233e24dec9bd0d8603240774d258b16349424343cf879e0f6c0ff4db389420c7a6a3cd4710d1368e3d9822511c536663dc822511d1306e60d886a8f2f1e5c443821b0f49361e24e8324909321243c64d47901e29f44374cfd82fa0ddc5ac4771887e0a4c0f8470986c214722d9c7710b651bf638486fd04421bfa219c433086a15ca66fc0f71a39212642c821f109115061e7854099bb10046a34c1b88ea223c115878c933f12dc4cf4b398932131a3d3c2270f4d240667b890116712dfe11382250f75223e3d2888f10b12ce6226821091e712ec25e83ea8f831f044798872966f33dc22648f3844a23ca452c2290456216a3e1c7c30f75222601882cc8f572294444821d11e51e663cc821b04321e9a3ccc889044a1e623cec79d1672072c5b3479d83a2070c5bf464187c21902351c6a30f561e72447c22911d51e5e11282190f2d1eae10d82190f551e763ce8225111d2aee049808d05d92a9e1f9840d133928d623583dc9353024410a44c181d22c221a3c4d101f2117404482f509820d1a35dc4e719bd1a6e5c98249161d16ce2d98b688c8307ac35d448f804a123a17dc97b18a20baa034c06905f60baa23fc1a90429112e044817b054a0e9455d89a90c3e36e430e869b0c3e18542dc822b0b0e061423f845d01120fbc17a80a7085a01c422582e58c820b92350c2210d4128c61e883e1098d28be0e98aa6944b03a464043d387a61162505c22b0d4127fe0f0828693ef04042738c1b04ee06a41404951855203dc2e84653832a25440e489c0868331841a086530ce527b60448caa86bb318466e835c93d3154414449d7849a2d422d4c3f30b5127261e783db098d1206111845f0b0a120442f498586c20c7a4b5cdb3096e36624afc28104e91bae394872500451ba637586e90045226e1888d2a866706041994103820605d2442c88510b2221c10e88ea910b33f444d886a91030f5c6e045b38ee2368a2cdc3f3166d0f5e1f283d708b1085e0cc8216848f12bc12a41ff88ca121a0d2c59b0349078e4af8247141627dc2d981ff03c628d415685710ac60abc1588a31090e11ec44282331101257e2d981e313d916ce4fb81f3130a16cc051895e8b6716cc4fb819503862722346c3fb129235ca2d9c1f3130a0ac41568d6f144a078c51a89c91ae600bc2d985e083c727dc0ca81f513d207fc4af8041039207e44c2868d03c627220ffc19503fe27a23bfc181030a1dfa409c42f0895193e419891b07062452203c40713ad17be0c980590b2d01160c88044891f028c4094407945e25ac200848f039e27fa1e2c57d0d3a186c6c3861883c7016420383c5078617bc0f14407831e101c2ed83c90c9e078a45ac3f503a6277466585e6880f101c0c746a98466134c28486a90c06183445a466586f21aca32cc6650cb137ae06f8183020d37a61c780ee9bcf0d442614ced870a33b464e4dd9858a100c6ec45298a520ada6f2c1710695378e1d1839f123932de0948cb68a2f144c28b83ea8fbf1f7c4974de18056122e1fe848a9bbf)) (q (ReplayFast.packedGroup 6 0xdcc41944db97ee1a3a26cc3a710720e9c2da8914896b137426d856b0e3e3502255c4b7070a149a207c21f044a213a1aec0c1143d006e61d8cb6802b0054181801a85bb093c58842718b5e2792111c9dd0bb617740d0cc070b3a259412c80fa828b03e450740d5958a2b4c1258ada8037006c340819b003e003406a8b51167e093437e40d581aa03ac34d40d58496093c0758afc814f2e845a0824b1715006e00a830300362204037872509b21d6200dc543053e174a00bc187014d005600b801b0dae007c00a800d01aa1baa07dcd57084503865878afd04962b9a06ac0990446021c22f8d8d01f632aa022c0f701f2109200bc73f002e068406a874d01c205140c3839f0132021c15586cb0e561c6423183bb05361cbc39b811706ee304c2bd8507008a32920a2c099043e31ec1c183770e360eec14d876a81c3026437786f707761bec37885d1043e31ea022c1451a6e19c41ae8cfd085a19fc25a804481ab068400b873f0d9a1b7c13886d2808b12ac37a82dd01c20354207804484e30eec36e837715ee1b520d0c283002e0a8400b861d0ea101ae28f82a0802f01ac39f80170dbe313436a4017802e0684626829f0edd068614f8736802f02640d0874d073e061c2bd85b90e56141c387846304e21bfc00b81970be916e62bd812b01320aec63d8c470c3e185c1ba85b90c2a17dc3118739004a026466789b100c230546ae41a181321b3c398875d0afa362430b85f703421c1c0cb81da8d9f3134392406b8e7e0264035821f0e4909c604c82ab0336065c35d82710e5a1cd42688c1d15d901ae04c819b032e1b7c36a821905320a7c36786d30dca14243a186d10d7609c436d86e3095e01aa3a1c099046626e4189473f860e1d4239dc187102d16c608b8c370b6229e21aec11702fa0d72399c3851259082623182088c73303465b45618ad61584281442781be03e46bb82b2884b18e40d343c3884e0f0c2124363981e2662010c3630041003e00788f2879f003c1e74729801e33ea320c00f0c81145e007851683ff003c0ff4721801e324a38fc00f16251c7600788208e2f003c4534715801e32ea389c00f1a591c460078cae8e1b003c634470b801e32ca232c00f08c91c160078c548e07003c62545c5801e2ffa011c00f00450fae00783ea8a5729e464d852a85f7186c30b86070c1a1712174c44d05f60ba46d847018f262b3237ec0eb15cd1be64eb8b3e8def0a6c14f86ee8deb066c0cb824f166905be0b6816e803b05f400e465f8cbe1bf2379c0371105068610d81a08ddb160c6e146e9806e3422373c4a11309194e4aa865288ff11ac23f459b8802166a18ec1890efd0496092831c8dc316244834097801e07f404c80968db305f45ac46b782ee327209bc181026d1ace0e98c328baf064c2eb45f5967617d2351c41311f91a7e0bd85ca8d030264340821f04461cca340c6e10131199e2fb86a68cbf026410c821d0e65196615d8c4f040d174632c83830ba1196637b83750df117461be87668a0f141428385091b7513662be8099188e1b5a138c19b032e09e413843e98af60eda07dc06f0cbd026638581970332338c385809901f60c340cb81990d890b1e0c082c6842f06145054099813211c410b40fb8e16066c00f80150036065c0cc800d09e6350c67b86c5041e15ac22d8567010a05ac687829701f60fa46b483530e721c6c36b87510e221d243748755074a0a9c285811b02fe15fc5f943e9832e006c48040fb8e16065c00d89010e16350c0cb8199041e05ac2b380fb0d010d8e32c86b281f71c2c2798d43032e33dc0cc820f010a15ac687816b0ace0dc407d434389b20d8a07dc19b03320a5c39c86f30e361b5c38883a5022a05e407d834d0e8903ee0cd8199052e1c6c153873f07d2007c1a180fb18ea17441b786670d661d22340c3e9003e065c1b6834d064a37743e881db0e0a1c0438186e714d21bb2332cb0d169e09245c8465f8886370230ec4550ba722c46e045c593d2097a1ddc129077514b62c18ac68a5714b42a5852a89f72cdc67144f589ea13ec2b9406580ca32b2222c3c9088912fe24184850929125e26e841687cf1d643a686f30e4a0e0c63d43d5805627821ddc19b0332146c14b43b18d461e221cdc8711022216c53e887487231f0445287a70f1d0bce4478b7f18350b1e2c3869e81cf0ff4167400f801e0d4c073874e858b03e467f429d8b222be2073ccf10ba503663638af50f3a072c57740838c3a0aca010c4d91a6100761c08c5c802f02242e2400f801e007437a400f81061c740108ded001e04ac073829d03061d5c2c08017058a0b1c65b8743072e03641c08b2316360d5419789591b561c4a14ec0170e9d05a62598d9480ab00ac02a401d81061c7414e8168802f0d3400b83910e85005e0b480830e3a005c14e86f4802f0ee43a1849706f604ac0108017003a003c16386e901ce036459141698eb605a43a18379092d05a632f83e707aa12fc3a18757095a0ec4332816907360eec1798577074a0b1c29386b715ca19fa332c3b914b50eee1dc8be687631d0c3ab84ad0aee0ec404182c5058e1c7c38a8cb70ed2141c29386bd0d56367a1d8c3bb0762197e283849687631d5c1dd874306fe0ec42c0875f18490eee3af874301061d5c16282c70e4232dc3b68373076219d4355871687371d0c3ab839b0eca) (q (ReplayFast.packedGroup 6 0x1f4e1d98c01002e3364043884a8ecb204442d88710eca31ea3bac7d30ee92296555824f14e11f5624e831e8fa71f5410f87d291371d3c1cc451d88d6190221fc43f0a3905be154816e91271bc4121464988ba1922447c0510f71220e09c84a49103117c62c44e58fe61fac272479d8f3a1fe23f7ca9d1af51f865b28be104962f12071c0e301be1f2a3edcd1319450996132828f02e91f662c28579127d04f60a3813d02e90dae28b836a8f9f050c09d81748e5f216c626887084331f643ed87e104321fba378c0c50f9d16e62dc80ea8d971bc436583390e5d1f6e11387da909f035c36c4497836a125a3b6c76d03f5202e0e88cdc88432c041948b0681930324062842104810bbe21c82ee887b35b4405884e887310e421e487b885e2cf243acc8106be1b1a016c02d006a00c455e486181ae2c22415cdd3100d109e213891c86471b1c19180e08d371a6c5a64815946220aa3b6c1e70541045e08b81a48d371db458540e18d360382405cd6d16420cdc5f84737855e1cda10ec815043a089c405484983d62122416c7ab16bd205640a882c90a7214c430486790b633c443848538442214a32fc4150cbd206e494822711d114a647f8529128d1a8644a891711c61a843f942158e1a0852016cad7005a2c0240ac80b0432206a10ec80b043a2052427cbe306722f7a426c91910ca107448b4849836a0faa1e9c3e107a5210e2b582768eff10b43bf482196162d341248b8e882f098c24f8416902719ec6058d5c8d430604350472987f6204a388c58319e519066a187288a270f4432044a3882a1c42219c4a3086513ce2c08b84824b144c092441589e60052154c19f082906960bb82a8832306440d246a188be1a8202ec19300b9205e57f8b41049e2e82232c2251899105e229830b002a1c7c23284168f2f1e5c4244809813605d23cccb01168609245c6478f8f321e3a403cbad1686093c580478f90b61e3c10f884c8eab23bc1c1882484e709cc6d285c484df1d540cb826e900b24543f988331b4e246a09acaf702691cbe196872f17b905ce57b8172900708cc08a82fa8ebb1d743fe41d988aa07623e7c0c902e91f3647684af11dd1f1e1bb8af68f8321a4678885889c3138438f45038b22140a3d3c1810a511e7649688391b5a2452294c57d0a5116c640487cf10061f342d8401199b600444a2472d86fe23ba09ac13510191bc65c0872d17b21b2a1d7c3af0c9e0dfc1c0883e8ac3073c5b843cf8ee207ea0ecc1d90b1a1bc469d83cf0ac2143c00747938b220f3a34dc0d10d351e2666586e888670a44120416f894a06ea08fc12102da05bc08f84328f0f201415c42b58b060ad23bfc3f9199a111a3becd2f06461d3a20ac1950829109e0c084268edf15f42928c9b1a290ea61d488688edb093c5de476b90e22bdc42d476991c6313448a437b89ba248c48a837b10711d9e4078765870221920b9c17311dd1d8e6a388588ec32d0c5d6824b171910861568174839b0734206842112c91d7e43d8c4d10c11d763ff87e70d521f8a3adc3f307de2eaa3acc03515cd1d5e1fd8aa88eab138c13943ad9a1a0eb23a9c4e304ed13c62bf84f08ea3037c07187c68ba32a242d98d1f1329075e10681d68a2b0ab42b985d10a291d3e28d893a886710cc28e474d8b1a121a1d3c403074e131a3a5c12302ea031414b47498b3616ca3a3c49d18e905ce3f48dbd11d9059e0b38173015d1d161bb88428e870ddc44c473f8316054229fc4150be914de29b853e8e7302b405581748e6f138c2b947358fae035c407473196c22d4c1268ae880a7014c6398c6c8e5f0cdc365472d8d960cec5c0472b886a145628a83ea8e4b060c4cf471d932a2c5c6858a888e370a4c37c471986620cec571470f818e31d2382cabf15860cbc560453f8a7e15ca272c165104d138e27284e307d510f621e85728dfb13dc27e8572894f1c7406384a68df7028c38046f989f214042b946f783aa1b9237ac0f71b351bc62b18571090d15862b08d408abb15942ae85028ddf314418646eb88161b922e9c7210ba51b961f9899c8dc710540df469b8d361be236fc6df01be038c3b946df8efa035c3c3469b849e1a6a36ecb9b025e2b5236dc42d0d191b5e113821d11251b5624f82428da7145c1b643278d86327c19341278ae6152415682a08047049c09180228da328a46a444a58092011c0ba40cd819a12944b146cf87e23012366c01901d51b2e36586cd164e0cd458c46cd86520cac58f46cb990a2cb2082c17b02091a065a88bbd03a62a82175c2ed05d610f41b544bf841a336a1d3c3a7097d13d61d384f48c470e9c3b040e5874e0392219c3a7086518761d38d8682070e9c08144e1874e138224ec3a7093912561d384948beb0e9c56e45ef874e2d522f5c3a71785127e1d3849e818f0e9c063450f874e143a20ac3a70829174e1d387048ba30e9c62045b9874e17aa2b9c3a70ae505d61d38174880f045c67e40b7816e17ba1d3c3a7135a101a2dac1fb03de0a8226cc1cf129105160c08144874f136414f83a68a4f201c412437591ce0dd447743a990de0dd443343a7874e0ea41bcc527124624b41bc89148a4f149c2d7c37f06e6249a293c91b06ea244a283c0f91a650df61bb892d12460df441c437786ee20fc1ba883686ef0ddc1c1892689b30ea426c84dd89ba0e0464b44dd906e) (ReplayFast.packedGroup 6 0xd8e5d9832f17710d8638c86c706c229d40ea83628757114c22787210a050ea61d585ab07510eae37285350faa22d45ea83ab17cd11062378496842b105410a4435886a128214ac44105290f7e1ef87928a27105428945d191fa238a2e0c02b0ded166e2cd83b68b7b2a1c5458335150916ae37288d111e6212a10bc85910c621ac10b878c8b37060c3b945478352083a2a0c96b16c2374c5e6453d90e2193a29ac7b7155d14a63de822b125d14966b1882489df093c53f44ed8f7e23bc115893089cb09e40ed820d12891376115882488af115c5db44a583561c5222bca9b169622d45d741bd92c60f6c0de43bf877e16521ffc3ff0b362da41f88b668323016c0c844518382220a11fc2ad047d025e0f48096880f2ea46e98b4c87c706540f18a01138228143c486ce80a7014c474402191ca008447342418fc22b2c6e980a3150d006e00d824087af2cdc6b743d395e2038204bc097041d0f060be83b686ef07540e88a86846b235c354892c823f1604276403b846a205401d83090076047c0ed8256823f047c12b803a86c329d4195c0a30e09047e0cf8195046a0f4c0fc803b08860cac1b0830111ea0ee41df83c106ee3484135811f02a214cc252437781d2320435043618656067c0ca82350076211c18083b90782229c36580e90a66348409c84a4865700ec0d48d20863708ac47142bf855e09ea15ec18d15190a465d28bad06562e9a11ac03b046a095e1a98280846b00ec2c7845108ae150c29a829f03b6065c1a98d2101d206740d487450e6d05ce5ba832d19d50366015803514d500ee0fa803a817f098c2d5403b83f200ea05ecbf511f202f405f8738819f1c6453a86b30fdd02de46785070fc9024e67884e480a72264110892880770afc05b8053012605cc01d83d7011e058c0b3809d060a0f4c12b8299148a331c39f88f50e260e541488235019e284c06c42918f5620b40a38a1303b5095e182808f02c6059c22182a113be2014365830f04ae23d415e8291019a30ec37c81db04ce257a15ecc310e9e0a5c282852906ee0f8a12bcce3192203342b3829682e700ec1eb816302ce0c140b98a45198e1cfc47a8713072a1da4363823586c20c6c37c835482e7277c512864f100e2d2c3848cdc812702dc02980e9029a0a645228cc7012608d40c5808f02c6059c2f580d1013a110c2a083d311ea270c15e81c103b616c42fa859504d615cc282825702e623a420384b70ede3722203c5bd128d05ce678872d02e5095e08588a910521f6425785250d7a1804355825709de33745598a2f15610af6140827b037613e413b423588861e1c3d3876906fe23a444c86a51251014e05b854702c60a6c14f80e900a61b0c07786cb0216245467884dd0b0a209c3f5840680a702dc22885470a6a14f414f80e9046a0c145318167013a0af402981db08e613e417ec26b04fd014e074809d19c606a4029827e857b298c140805389d2265458b85b3151207540218052846b32043b441478e92174209ec19d01c102de15f80b681f707440ea85c0816f02dc09e8147057a110c37780fb0a8e08d207dc1db033e06540e0801508861b2c21e80cd151216cc4ca840b0b3608d422b84510a6a14f418682a905e20fac4b6849d0b320f74343827901f50af63778846828f02dc37783b0827b03a414f813f016e110c09e8147046b1e6c32e8cf10e4a1eba0a3c0e9027e1afa09ec6bf108d030e63b80c307b61b4a05bc235127607040ed819f032a02dc3638c810a8e0e744ba8395061a15040a3836118a216c42fa85951a6a09ac2b982fd027902de53186c91206038440380cd057a33741678b49167a29fc57380b7168924ee49d86c71902151c1ce82990d86038249dc72f0fa20384131827a846b08d4074829f027e04e40ed819f032a07042a086bf0b62220e4b5880996a2374c5d6423581d20a7c09f82351105129625282691011220e2a086bf1106249e3e887c0816f010c05b49078a021652481cac519ba2b5a3e3c2810f8b06a40ed47af8f8a1eba3d3c70911fd1d161ee80e08e8706fc13c81ba8b63076c13c85f486ef0ddc61488ee8a5330c43e385b112061d0c3d385bd0a511d0e3a18c5f0e89220e0dd888301d923fe5a58dd3174d1c265a58bb703a62a6a366c53301d6171406082768d7f2a3437740b7816e1892239c4730ae51a9622f86be824b049411f422381ce0ff435240d981b2088a299c0090d99088e57a871914ea1fbc20683ff044511ce1548472894314cc250870891fb23a41b988e690b7171413b48118a2236ca1ffc59b07fe0fd45f146e590221b9442d48f383a61eda468caaf1022074c3ea48b1893a31da453c34d06020f4c63a8d8f0e1d212e5f7884a90e3203c1c2886e90b72d8c5b4484b97b60cac5f1481196e62db45b247d597e22f7c1978bea8f6f2a44556832b1561048609083688dcb0cd41948b6e84870c7c6d787d481930324121429580da0a540f844478dca111a38ccc7d190e2c941978b1c8e0b1c1438c8adf15c1101e20386d9022a23423cbcbfd08911e2e183878a86871efc3d987a30f421ed41a187b68f230c2c3cb478791de3134496457b8afa1e1a291c57b0a46331221fc295087d136621684d88f17077454787c089b7136c34243638f1633c43c842d786c60b5a372cc190599111616684450dc91dce0c3817d0ee5))))) (q (q (q (ReplayFast.packedGroup 6 0x2741928b9d0a8607e40fa8ba11a522d0456a8b8707e208e2192c0fb08aa22140fc8d29057a1f02082c0910945031e0c08c53020901a603485870afa24c2034c8eb0af223ba005cd5f06be0f8403483250016031a092ca7b163e04945988b2f06b22c3a092cb1f15e600dc2008125031e1784316888903f22b0a092caf3161e073c53d410b83a6010c014810b031e30d445a83bd02fe176c2bf84b91b89006e61d801b196e0492277c7eb0dbe087c3a844e58b9e25c417f85651bc9136e2c98dfa897f227c10f88ee834318940d0862686b300ac1ac41c39aca359c3e14127829605240e185690ae2158c2b681f9024d129e0618486857f052403241c3894e0afc50d89c5032a256c4f981c303c5129e6ac8ce10329127e42d827700fa023a223cb8d160209345d6441780420a021e7c02103bd0d1e2178c23183d00765be801c8547179c342896d1aaa0d1c15141c3881a1bcc2ee859d0bb6301c20081c313ce32f435c43bf97262d6c5e581d11ba62f1a1dec3f503a6136a1bdc0c300750d8e1fc844686b311ec1f785c10792111a02dc05b18221a5c664435598fe352215cc27f0e2e0a02148c629059d026e148809b06c50a4e2ae854880ef016c03b402f805e3584615426d82521d3c136817484d730ec6978d06848705742e3423f80a234720f7c0f71bd507b611382b881d70604459401f803e161443e401f90ee15fc43c400d801a007c07541e5885e07920d8c1b111d206043fc41b183122c520cec1fb03da0a820c6cb9516822e6c5d0833519b905b6185878c82cb12b463f8d80821700a43bb40c3861603ea05bcb8f1526074c59f409386960d5201ecb7717550086049816d00fe058c01e8dc1148a042c13c818d080a33540a68299053e034428084f906a20594061812100421e1c3b484b705222ed45d883591771008618580cf00a616bc3708cf1016e008445c418d86a6042a0b6c0e90079051e2c3814482170c2c01d810b007a0c2c074853305b20a7c66a8a4505320c242ca81db03f60f3c25f857304d61b8a09ec7df11d9042e50a803c819f238c48b82211129032e4758c2d0fd100f601e8093861600ea01ec309021607cc03c807d00fe0c1405680ab03b6065c0e08405019609e427c850106a200f40d58c9109461c2c2b384a6807b0c2c11f803d0542113c3a782430d96051a01ec417053600f442885111b660dec3658092807b105c185809d06e214dc04986a3128a05b401e80ce8197076c0cb827f1a6a06bc39c870b01962dea085c10b03b606740fd813d0ade0a8465a8a130b16139424f410b821604f60fd808f02c6076c185818b198e1cfc14f8a45053202341e780671b8e0f642fa85b104d60ef42b9410b880a07ec0ed8197027a09e408581ad03d6079c10685d30541042e0fd830b0362042c0704147813a051a085c1fb0e36058c150858b0216063405783cf0a7d042e18586f90a22042a09ec1fb03b60c2c09e81b1860a10ea09ec1db04fe09ac0d887c5080a07ec0b1819703de13bc09e41ef880a065c14d81ef05260efa277c30b054235bc381853706da15cc2c7810a89c30ee4640443f893e10fc2b943bf86161be413f83bf0e6d06961fb83ef1779042e0298cf10a4e1fac085416588722aea085c30b19e2209447581650fd1024e185810b0126228c49a88df10022104464808b0349127638686fc879f02341e74497826a22b20b6c16d02d6031c3878daf0e8d08fe378823e877b0ef42ca423f912636bc11f4377807607ea18fc377063d120e3ab8b4f07de2d32221c70b011d10d62c689430a910ffe3d28c7b0f710f8e0c387d2875706a467b436994da13bc550434391c60bae39688e8847f08fc36a427d85d60da204dc33506522ed2031c063013503ee07d84550939090653787c881f703ec0ef827d09fe0902195c8e910321ee2120c0fb092e03ec13e81c109d209041f18015075609e41a98591096a120c2b981db08660cac22b876110120cd43b4424181f609f400a83ab04f21644181835306a212d427481c103f2120c0ed819f032a15cc219832b07fe03a44588533053204e44c0836906860de412043ff88ea0ffc5318b1715121c744ca80a3116a1c02195c941065509f621a844304f910d607d8435088600ea24ec0fb092f00ec0ef444f91360a82221c0fb0886130c21ac1c10a810cae2418485033e065423a81f9002a277c14c8623065610d424e84e086570ffc531899501c214d4195871c888703ec0ed8483090a0c1c00a8355092e09fa20bc39f07460e9449b42178a660bb207dc0fb1a52105c22187c10602085a20bc30701f60ea669487c0874f115401d436198c60a8218fc561156d03ee18f827b055e0d8401d828106a60054229844f0e421644274845509060c0c1d38351082e03ec299813911620bb41b483a911c61106678891481f7110421e8c8101f61f02220c3d310cd0c7e1b0803b05020d4c00a8453089e1c842c884e908aa07d424186b106a20a8413d84a10a2a1df422b83db08820c7c1d4878e86c300ec1408353002a114c22787210b2211540fc837112820e7414c827b09061ac42f78435082e0d841e9876a8a6b16cc0708b17132a051c40586fa837f0aa40df45038fd21fec115877a834b04540d244e185521c7a250c3af0f3a23a220bc2af090a120c20b4497833e06540d8826909c1) (ReplayFast.packedGroup 6 0x23a20bcc1e1102631440b2cc7111c104f6118874e826f20ec26e8784820f077c04540978032025a06ec0dd122d040611587cc81bb0c6c3d94093894a1902045c08b012634a442c409381260374678810681bb024c18482f28117022c059c4e90501024e09e8179060e022c059830b1b3206243d281870b1a23bc04981370532038c63740938b1a23bc284830b1b321e940c3858d11de157c2ba847509d2368c3e682eb02ca0ed46c0852303aa155c26886750ce2239432a864302020c0c04987e919823234470830f02ba037417a833d033310b41b14189861636642c682250f7e29f43c28299026e0d9c6d14179860e022c434858d10de21643b1829910ae0d9c43240b38b1a0c2c183808b02f216341858d990332062411287bf01661e820ccc7a511de22e40c380b38166368a0bcc78d10d221bc42a81870166219209ec30b01f62be400e41378a6a2332083c81b10d1038e3aa88e88117038c436808b0f7a0894476408b81c6022c00e809119aa018441e40e38116038c083811f06a604dc074839d027a20e441983af01be14ca09ec39d01ae14cc32783af0e6504de18587fb044e1fa208fca450039041e1a980e3003a024466a876281c70bcc067c01d019703ec14e408b8116334404580cb05e6007464881e10122162c14d8cd5019e038c43587d7101e215c2c38177022a0adc30b860d05160a1428285ef04662152071c0cf003a0a6c0488cd51a52089c41d88d9005e0454113801d1922078437c85050a220a2c49286130b9a1a7c48b40cf803a26a464888591a52033c25d84bd033209ea067c01d19220a6c69489a9019e024466a802f0df20ee42888396819f00740488cd503ea162c42882930a1a284c07483d281170074235808b019724bc436822711d9022e0fc801d08de11b420a846b0ace003c1b8829f07721f0440d8af7104a2bdc0654061825603a4029896b09860492029c12b01ae038c3f9401d820e04dc08381c30612041c3f4801d027a014c0308d7111710186443810711d6070c00e8053036208ec09e811f03b21abc0bc8d750ce2190c0f18a3911ca0c144708cb9199e022c60484cd0aa2198c20c841b0bf2117c393872303820964212895904120c3c03085d70862033c2d2837306b5078e083801d027a12cc067417991d605e427841d98fd219e46a44179836223ac22f87e90e4e1c8c26784cd060a23846ba847d06aa19c425886430d2210b4667411f8a3e00740bc81070f9a047c3f488eb0362014c09e85771aea0d5406d867308f61ea20bcc107026f047c6788052823f041c18481c2820f0c2c3cf810702fe04dc25f823b061603ec00e830706560fa433e86210cea1aac2df83dd090e15d423a896b1a2a23b44718343023e059408480df0682133c2e04145861603ec69d4137847600741ee8cd0820f007418587bd0f6608ec1ee83070f72334463587be803b08ec0e081e3003a11d418581070f02051410f81790f720fc43bd87bf0afa345430d86190c021a643d98385096e12ac09b852b1a7a10ac3464179803a0c2c0a281e3043e1ecc0a2801d0616041c3c081e3043e320c3bd4145803a0c2c083878104761e940bc830711c60cac1c087e916ae0ecc477867503b216fc13c81ef1171041e08387e9003a0c2c1a9832b020e1e9414f84bf03c60a7c18588e30686037c25b820d0cea19c432a8643067e0c3c1a888e5062203ec18188e7128623846cb8970820f0074185823b03c6087c08387b907e21dec3df87b30afa037c0a2834f0f69041e14f830b120a1efa00ec107053e078c00e82210ff60d4448f80f90746041c0c082ab1076035c6cd8a810536152c2dd88d90c1a04542d182010515041e0f1801d04421fec4988d150c3e19e4083891f069e014c1068916820f00740f182210ff624c468a861b0b7e060407c810701be245a00ec1e311d61fa41a980530b0a090447088e31a8a19d433885bf0caa190c0f78ccf11720b6c00e88ef0686325447d88cd061e256465b888a803b0d4c02988e311d6161414f8825003a0a6c4664241860a070a0f1c88706a61f7444c858903c508ee3c8888483c70d4444a82c5112d07761b6837c835b06b439541cb911e21a20e3c3f90bda19ea0cac09103ce151a0b3c3fb07ea2eea093c3a70f060902017c16713e60654185803b024e00ba0cac12701f600be0b38a0303c625f418b83f3032a0ab415889c103f6071c3748d6f0bbe27ec349802f1a9a30420b3c167024f01bc093416782ce0ac415681dd1ade0c5c0ca81cb03c60fcc15781f504fe13a427f823b131e276c524802f0a3a04ac074423b862e06540e5840d03c60fcc23d841f0d1e1a2c2f186930de608ea0eec16706ee15c42b184a682cf06540cf82b103ba1e2c0b383b0862f078c4ec86531ba5049e09383168a3b298412789b48393010c20881c913410e461c8851d0f1d14d611287a28a672ca40ea8a76878319e41e045278b0a0454427420788be081a28ac3b9029e12e227ec2631ba113e627e8594897315141ce41ed830207b222ac2ad0e950ef62c78454841b0dfc1de4011841a0042251c5b103bd11161f78444801b003436640bd824e02f20ccc1991091003e007885088ab144444843f188aa076427f8d24877b060c66243a782ee05e40bd877886b31f1c13f4325804209ea10ac091042907e61d381df01f6)) (q (ReplayFast.packedGroup 6 0x23bc47088e50a120e94268868281e3025400e808b0352338c0f080d30616027c05280cf0142038c661823881c701a4045801d1076209441f881f107a20d40c083ab0fda0e8c26888311a46185a069c0a5012a022c00e80d31046065440f40d38142033c04a808b003a034c0d48ce303ce233446d86ed11a9034e05080cf014a22e446286ed1179028606780a5013e0254045801d01c6028406981e719c606a40f740d38116007441188cd11b622dc53c81a90d76186c118860101ae091a050c0e3019e029404a830b013e01a4045801d014220940c082b7103e185c0d486bb0c1a37dc67140a181c6033c052809501a60282071c09f0471028606780a5014222e2069c1150116007453c861f0c2e173430686b71986078467181a91175033e0528095013e022c00e87cb0fd21f8c3ff81a919c607840f387e71986183430b8a78814b0254185809f00d2007405287cb0fd21ffc11d8db50442186c30f87e70c0217340f380530fe612dc2e58255027a1fda052c0cf104a05dc04f80f7012a022c00e80d70542356c05240cf812a0c2c04f806903020adc30d8607003a022c15080a5882a079c6548ce30ace067c0d5825b04620a5c091870b02c5027e04f80950536147c078830b003a1f2c41d88251046060407b881d0466186c30b86070c1a096c12f819f0aa227fc671409f803a022c04a829b0616027c0d4820119c626a427d81e103ea15ac05287cb1076209441e88230302207430f86170cf218346a48ca3107220dc68883bd071e26f46be409f853622dc0a3881e812b027c04a8137014b147c078409f819e025404f80a50386041c09b850304fe08b41508567003a146c653852511ce02141d08116819f025404f80a5038604dc03486f50a05029604a8503012a04dc3d287bb013e087c3d040a384121e8a04fc107011609e411540958116007420a846b019e07a404f837101460eac0d481e308fe144c36283d702d605c404a80d308a602944a181dc81a700bc1b884e30ea61b0c13e837d0b2610fa052c45309b5028e04f81e9019e00742358cd10eba0c1c0718d0103b1027e18380cf013e23b457b892a813f11d40f4809f0b0633c441c8b6b0ff1027e093808b038200740fe87e9104a1c8c39388cd0f4a23a411782a7022a32fc1cf858118c217f436c80710146027c03980d3000a03d405241e9811600740f386c50352033c0f4425181f62be211cc0f1107d08b6017801d082a08b42358591096a15ca116c0f10a3e140c06b822d0542041c01d801d03ce07ec47c8125096e0372116c4ff020d08ae00e8107011608963e2827e835b147c3e684af19ae08ac3de417b84fe059601786f881e3059414d817b02ca03c400e88cd0f4608ac0f188d882f70594078829b119a33c418488d682cb0594078808b003a237449981e7035a13b4671817b0352231a0d6c01d03ce23bc04586c5033e06a4463811d0ffd059601780f10116007420a8165044a23740f3817b09da11ac2c8829d096a1b142b98453035905ee00e81e711de05ec1858ca919c624c403487ff0ace067c40e80d70c36181c12d8231052e043c0b1806f11e1089600e8c890536233446c87e7043f161c37a4105897a12ec0824209845623620b2c201116e0a6c46340f1841205940788201028f1f8c0788201003a32240e187a11172230c2c3811501ae23c4037814681e3089407881e984fe041a0a3c8b9003a33c415e88c081e3035c0bb81150116070400e81a903c6028407886bb0462051c2c187ed11e2282430d861701461804306825504a20a142588238828f035c00e892f0456161c3de88f119e201bc15e892a81e3035c078892f028e2482078c1770dda1fb448f861f045619e43da8d4906122472050c08b003a06a406b8177038210540fe88ed01421e941168ce3135217ec0f081e90ad6177410f8115050a184430986010b9a09541288131096230aa050c08b003a0eac47083a50352035c14180a101e203e447284e70d761b0c1a542258fd208ec08a808b003a10543f187fd03521fb430b860d03c6140c67189a903c207a42b58285043f08c424f4165843e08940b2823b82f61fa20b2c225044208cc08a801d03fa08ec0b287e90f7a134c17b87ed1a7e22740ae861f0c2e067c2a9850b0c2a183467b82850f62204c17a4221861608820b2c115044a08ec119801d03fa0a2c30f861705f61854306815d050a340c14481e1102615442a98c5104ba067c362829304560592149c2f5121d0a2e11287e90fda1ff2120cd8314a908ee11986050c06183c30b82890a960adc3f442258466045404581c102ee035c07b82fb04761814112860f01421554144423b85ee097c476854d1b69087e10f8106844b08cc08a86090c0a17342ff860f0262297c1288c8f050908861198115003a1fa43fd817b103a186c30b86070c1a0a1414481e10aa2338c0cf825c843f00bc12c801d043e088411d846b044908ee0178221188a089619285028443022c00e8415097a12ec3868105188a140a10fc02f0466096408a801d082a035c07b82fb01d207e410f8531097a12ec24e421f803a0a740bb820d043e02842a789b713660adc23d88ea843f1e9440e87ba841b00bc192420985060a82100c08b04f2041a0f7c061103d078e2358cd083b323043dc88391256265c46b41c3917208ac4614189869e) (q (ReplayFast.packedGroup 6 0x2be4b0800102ea02bc19a8968815f0004057896881cf077415f8a46815f254c01d8175006e070c4b9402783ce000401380e703b2261c4d180ab015a02ba073c1d902ea07a407381ab866a0cbc0d5898b149e00e40a48c0281cf00ac0ba81c3147e063c61380e683870ff40e141e9807626dc01d81d9132200e405581e914a6335460141e99bc205d20eac1ef03d20802013c1e70616000401d8175004e28dc5168a17067200844fc8a3308f6075443942018076290a0f7c18f184e305a013c02702ea03440d583fd00760b3c3128599031e290c0f4c17507fa0b3c315866d070e28fa0f3c01d12ad078e0ba83fd03b200ec4c8898b03870a441c340018002070c0a589a302ea075e12789ca8003070c0a581c302ea079c24581e902ea079c24583b90002075c00589aa83af0cec60b81e303ae1892000c17507720ff4000833b1bbd075e2cc81d68003253c4d38001031d07a61dc803b02ea269451e8a430676078c0ee8a3a83cf00ac01a894e838707644c3894112f2076401a8175067626240e1898c83c70e841cf835f1271077631e8dda83b300ec0ec8a37144628cc4b0848f13f107660ee81d902ea00c401d81e31486070c19d8335136e250452c41e387fa12440188c570c4a18ac2cc866d05a628ec0f185a1147d078e1d0839f06be0ee449141dd806200ec5208a5d12de315c613818e83b305d4018848b0076294c62b86250b3228f40ebc2d314a100ee00e803b01f5070e07381ad984e0b4a01dc30b007627d20d5c335067626ba0d1c40f10ba086c44641958062315a0c7c3a5074636da0c4c3a5074210b416f86310c4a28420bcc037074a0e8c0e78043031e288416a4175803a281a0b8c30501f505be1cf88e9074611da048c3090616245448b809111c6089c6264091812221920a3c11d1609041613f84ff041902460488895027a041435881de823b014c419409191c622541848091033e06a4678811d1001024644a8225112a02444d481d7041d0476464811d127902be0a38039015d059e3988167024a09241df416784960b720acc263086500be1728448801700bc0054147805e16e209ec02f079d04de0178416824f00bc1364021805e0082091c02f04c9047e0178472823700bc2514117805e05ba085c02f05dd042601787ce820f00bc21c4103805e1ce2080c02f0df903c601784f481cb00bc07240e3805e187206ec02f0205033e0178494814300bc287409f805e15ca04ac02f02e9022e5738b03161629b40b3810a80d31b5c429405f8fd2014442c401d813e025400e805f148a1e9202fc09f0116017c47682011172007404a80cf0532233411980a1053a23ac3f4806911de07040fe80dd19ea096c0cf8cf7042223840f08d930c26185412040dd813e017c47682011172007404a80cf0532233411980a111de142414e88eb03fa182430286150c1e340c0bc8286819f0dec08340a59a4e22e202fc09f014223bc04a808b003a017c28981a9019d017e04f80a111de025400e80a511d629143d2805f019f22e414c86a91199017e2748069013e028447787270e46022c00e83ab0352238410887e908ba079c46682a700be23944fb86c312b10296274801d011601a4049809f014223bc04a80c309b634ec4a188e90532233435488b9075606a41d682ed0fd21b0c6de897106e901a604f8069014a23b2034c09f014223bc00e809505322334284846b00d2116c10088b90fd203dc2ad88e511c623dc0c440a5813e028405288e9013e0074045809508d613a452287a511de159c14c88cd0a120a9c23888e111d6116c393872302021aa40e181a9012e24042818d6900be239c472811b13ee238c1188c6509920a22052c09f003a025452287a5014223bc14c88cd0a121cec471409380120064049409f812a0a7c00e808b0f8a029406e8593012a0a6404f8cf1019d037600e80a501a70c2c12840cf925608d446040a5814a027c00e808b012a041c52285290a06060413f81a9012e24043f6861b0b7e0a7c27681ad078a176423d80dd0986034c08484d917050296067809f003a025452285290a06176405240cf813e007404a8a450a52140c0c080e3019e00cc0148c790fd9038e00e8095148a034c06e40978012025a069c09f003a025452285290a0606046b58dcb0fd9033e206801d0116041c0e081fd13aa176c60381a30147096413f409f812a007452280a3013e02542818d15014b0a7c27640a3813e00741858c890626028c0c0869d014a24b2051c77b0f5a1ffa04fc01d013e032c04a801d148a140a04fc09f0c36180404a801d019e034c52280dd01be12dc051825481a70074065c30b0195028e04a82330532028a067c0a1014a24b42c4861f0cf23512052c307012a007452284ec81430a7c04a409f8402007404f87a10196070a04fc11f012b027c05280950402207c45c88c714f2033c05280950402207c0bb809f118e007430d861f0c02173405088b703ce035c45d84b70b96095409e88be8143173404f80a5012a0804463881f019e045435b88ba812b033c05280950616027c034801d0142034c15380e302ee045407888b9118e231468c88bd0a1229e41d184d10c3e185c0b08d4b0c1a0562078c0cf012a0c2c04f80a50142034c071817700d2022c00e83ab035226a422d80f10c1a183c30b8117056e23b208bc2a70fda) (ReplayFast.packedGroup 6 0x74085837b03f6055c0ad835306a2001c13d80950fa22024062872e800f001c13c81db041603720adc01d01d2042c14f84510501055e0fd81e105320a7c6e387711ade0f84518836d01b2238c46987f3122606043ed82b282ab34a46f9409584d2082c04a40c18182253454280251591051e00e8a9482870d44140413b99021b9c3634135849229b2092c29f12d5042e074829f0d6103666408c490135026604c8212806b00dc06c4033806a00cc682410982661f4207ec0fd0885025e04b890081df007457f40c3896e0492060c031005600dc5324081914a2a0a03dc0f91afd018e3fa81690fe501260bb8d84808f20943e58047009220d400e8333106501263e58047003a0d3441c86d11049011e0238cf11049011e41c83531079004e0608992801b011c006801304f2077a023c0c3001a0c2c4578d4108ce0a740a1813b0235004e061829d105e3502006c0c3053a1644185848708d200343c58d91008e22bc0248108801b0c2c061830709fe0d4414e83df001a22bc3a187d102da23e4037810b0646068c3ba84ef0ece2ad40ab8134801b030c2c8848708d236fc4a1800d029e3282006c4ff01860d4414f808100f6164424384691b7e34ec1ef829d06160054183839504f61714006801305b20c843658109008e03ba006c29f072a020403d87430fa2216c0068865064e1b2a023c04700c5042e3c7876481df1f441c8872e818b12dc3af40758ade0a82014c02919a5016e114858100a2090c68b402798321ca200cc01902be126c552819b004e040c06280ff0e15009e00e8019053e03a404e849b154a15142a1851f00b6042c077802712f604740168b0d15f62af458083f900e9042e14d86c280b7126c552854518ce22ac2a2829f01d2126c5528c67028d00660af85450a76126c14f829b139a1b0c12289bd0032016c133810b003a051e013814680b7150c14d8545137a27340aa829f0a3e07ec4bd801d02b62bfc5ca8ad5173e2e6406b805a82bf0a6c4dd415b8f961b7457f41558536126c14f884482670aa40dd412f9ba62d3a04cc1fd01321c32000c00112a10486000816081cf00042d140e1800219fa05dc53b0a62027a058c1df03b6040417e40af815e1d645a140af806e00cc5804065881a068201dc0e104c6205a013c17308422dd2005cbd316ba092c5e0400388f62caa000c0031446000c4e78a4103ce009c00089a50072052c51f8d5100ca0ca451e40018162000c52081e7000202bc51e800b147e1ac428f85430076290a005c0030002126405884ff139e009c0dc800b1486062451d40b180062862057c3311bae1ab2032c3f300560b3c312864b004e0e841d1880b13fa0c540588a1e8007000c0328a2b13fa274c200817912cd01960328961031e18ec2d386350c7e02bc51b85990d0e27e46e78a32815f000424c802713f207dc4f581c905ce278c5138197188610dc6ec8365025e0aa2032c0af00ca000424c84c509fe2872057c0650002126420582d30b321a1c26284e909fe271c4e8895c80cb0fb405785990c4a284434489528007000c05d8065134502ee05d8dd50c9a18cc00180e68177000c013800100ca268c19685151459019600180bb00ca193431980e7831e258205dc0d1141a03040138a1f1345000e0018329066202ec073818f0b3218945eb40e7804e26cc0a58a568177009c4a7814b12d1000e00186250b3202ba001c3a1074602ec18a82c300060f1c16740bb8c9a18cc057402782660ee40ad8027017600c41d0839f02be055407381211349055609081551366009c05d803107420e7c073415b8176056c19b815f947e055452b415b824226944d9815581760fcc0138031035a0b32099c001095215640aa83a3073e24740b783510d8224aa090c17102be04841c980e88243000409084991bce31da090c17102ea057c0688001074a0e7c6f1890d122a0484099852f06de05ac2e782fe826703440af817502e20e7c48a8121074a24346f184e5073904861cf8001095215540ad81550a9e260c090892d026620e20b8c3a1073e05d4491415f82be0c040748001053e28c410b415f874a0e7c4868de300020e841cf82f902e2057c6a789591195057e6f180d1000212a42ac815502be153c1cf88c112b20d94078892b091a1fe20b8c39f01a2378c00084a902aa153c3fc8dab06a224aa097c4030a72121422c40e7825e0e24336862b059502ee00081ab01ce288c01380bb02e204ac516835100020e841cf80af0c6e19b4261851f071906ae43f8a1682eb0d34073417193460d34000839f107204bc25c8a2c81cf378c1d283a30602242a05dc027144628cc16986350c7e02ec51385990d0e102c4b080e7133628da073c001086e030c40a817105da0a7c4f840bb874a0b9c17189eb03ea28da057c2d3031e25ba032c49301760c6201dc3a1073e0cdc01a83f90cd5009e00e897e800307640ba8001004e00ec4c38a2d067228544d1403b804e00040ec81ab02e9009e05780270002019401581e303aa00ec15f81c28077000403280af0056078c01381d50076039c52c41c382ea0ff416786250c6200ec0e18a4b05ce07cc4f741d580020194057802b02ea075401d8175135e070c4db4065804e00040ec803b02ea0e841cf8987146e28b42908dcd144e0774334838b025601940eb89a283bb1664057818f1445)))) (q (q (ReplayFast.packedGroup 6 0xa8205dc1b701da059a056c0070046023c1378275036a0a340f840ab804605840fd409d860a0bb204cc00702c2008c6e0816301060fac04c849906d625ec1b04099800e008c047808302c20c2418580e903f601d43b681190ee2059c106813704ee0256483816500970be408f40078046020c184830b000e012c483810680970f841e883d902c237040b180830da628c402540858106044c150407d86fa218203cc6cb00ad012e00e80d900ad001e041804b000e007451882e1014d012e011808302c2044c2da402381060c2405580ad00fe031c15081f3012a0f441f083e50a32026422a870b009602141be802300f203bc06b8b9a80f3077c011c105010601fc15081f3015602b404a83e107a202641f2851908aa1c2c025807900fa1714081828f004609ca025c08305420c241cc844f024e012c064409583e6020c03f82a1061202541cc844f02520eec08180fd18760c1431c4095810601fc184815f020a0254011c08300fe0c2415081f3010a0df405580ad00f201f4037830b0b8a048c081885b021e008c0d981af057213a4039849708ad021609483bb0e9e040c07e826a810702740418125050202ec042409d81fe0494042830b013903fe0418125050209fc042801901fd049604284ff010503fe20a8df9035203f442140bb81761594058409d860a346a042c0ff0616027414d803f053e011c09283810109049600e8c7b11d6149c46640ff81060c240108137003a0d4409240fd81fe03f2092c03f11d2109c02840df81be00fa090c0690706087208ec7070dfe197c626411980f20672089c18b19aa01fc0b5815081ef2f3c5cd847b17a103ae15a861b0d561c42072c0071aa1037616081908187037c06140cb902e0d7405340c7800e0392019c03315d5031653982491545025e06b80ee81232b9c0e98b0a80e70c7c384406189ae10441a4405780e6238c042818500ae0074159861f0c2a024448c806112d6130c13f801d01f62efc44a808511c601440e081a9075600fc04b8b79121203ac5d88d8314aa1dfc5d64061812201cc44a808500a20a7c06288bb075601840448908818b024405180568123015c471801d010a0614159805104f200fc45d80f701220a7c14d80471006234a048c073112a032c48b808511c603ec0488ce705321db4484806f13d90246471801d010a0614159861b0c0e0312039c0730532238c042818500e60a7c48d869d0c2e183430d86070c0201440e0801d11a6142404882310d8630e4096803f0232031448c896b0986091c2bd80eb04a62ed41fd865102a50316469805700a209e445d8cf506a22442048c8e3010a061402b8073053e246c34e86170c1a186c30380fb00a2070439e8741003a02442748279007e22ec07b823304be2e446c98b8f0812135421783ef07990246039829f123614244718085030a1a7430b85f7010e1d0400e891912d6130c354857b077e22ec11b803f01d6244435d819f040e2f2410181a508c20312039c085010e0244030c8e3003a02140c280470566187c2e682a501f601440e0873d0e8200fc08e80e900c22c3414d88d3022a048409880f501e601c403985970bb635cc573409180ae238c00e8085030a011c159861f010e0a9407d805103821cf43a084e904f200fc08e80e911762c3458580f70242031c08a81130222013c02685970b3e1a1c2f883c303ca3082042c05701f6014400e87b3004212a4042829f023a03a4045408580ae014401084c300a203ec02b809103fa021400e835309420e7408e84c0810b008466a807f1462016e0468dc680af00fc4718441003a0d4c48c834d122203ac092805680a3016c1a9805110ca007448a88e301ba056c0b4830b0122245c22f8cd5010a19640cf87d082d3245423287b282b70e742508a9a81bb0a7c00e816880a3238c43287d110ca00fc02887b30616245c06e86170bee024400e819f187e0c14484405b90ca016c18587b302b6014401f415b9232007418389150b020c0c484830b0baa1eca02dc16d122e213443289151232007401f805b030633940ad87b282db213448b801d11c600fc163845d060224220b4c11d01d229b207dc16101f5035e185821901ae08720b0c37b02bf0c240ef83a882b7117c04840498cc2170c02441578d4e17cc102414d957a2b6c19d8ad6827f00ac01b8a7e805300dc014413982ee08ea06ec58703d903160c98346812b00741f3403f803a00fc03187f9018a1fa2031c7e900c60c243bd406386a61ff400e8062807f00fc09c828101070a7c02bc04701d2025201fc057053e011c06e87fb0fd2161c00e8c990c3e19e401f859b0ff100fe09f829f008e015c0e081f9007d018e1a68062807f1dec00e8b9f0fd2147c06e87fb003a0c045ca87f107f2020c225803f00a9015e04e813f038200740fc8b9f152a015c5a0413f827e0c2409c827f0ef604e43fe87e901ba1fec00e829f008e326430b85f70c3618043f98053096605a412a87f5046227dc35d8cef0fb904fe3f4801d0ff20aec30f8679053e04e402387fd09e61fca09cc13905361f9a09cc353053e1fe4023817d003a1fcc1c08c5d0b92186415d87e881bb1fa41838cf10ff1031663d87ff06fe1fca041c185003a1e542db8082812b014c077403996a22eb43408dd2800f001c004c01d02a9001e01c80e9027e053409c829f0012) (ReplayFast.packedGroup 6 0x15dc4728d9d00ad002e1a98000800b0d34000c0170382012c000830311c2022447481870e461c9c00e800b0ce219dc2db879519b2009401f804d002a23b40028887006a0194052403580020074393872311d2012c0c3830311c202240e0800b0ce219dc2db8cd90f2a009401f804d002a23b40028359110d001632185f7136230fc65c8059033e0014051878a802b23a401f800b0cea16fc1a888e500ae03e46f5400b809623a457680148003012c47488eb0b0a061c1db80170cfa000400588ec800300fc01a88e501f223a402588eb0b0a061c1db86770b6e19c432186750c0e196c2df80170382000400e8d3900ba22e46bc8cdf05ee141c020806105ae013c05a8cd901ba31c202ec0170002221c1d58050806b005c01f8001110e23a40288cf70756067c45c8d7906a223b200bc035007e012c4748187003a005c47087950b6e19dc6a4801591da012c47481871aea0fa41d988eb11de0dc400a80670a22174200bc8e90096216401f830311d600d40c3801d1aea02a433a815d0b7e08fa005c0510002221c17883ab03820d44472804b11d2061c4758d750cea196c3058001117232c416b8260800323ac02588e90e461c9c00e803f08be021c15581871aea02a44408481002e19c433e804d009e17dc62d86a7085e0164000805d00d209c2000c00101ce259400585e880d3021c08a811102ad005625d84bd01f60052033c0fb185d019667480d280bf03ec4a1405381f60f7a01bc06d0d2900d602f804a806710b4322401790be005a018c7cd18f624ac256892c805300d4014803280070074001814f029200dc27f8030806f000c14f814f0292130c018cc8100ad000e00e8003017a07cc07d803703fa31440ed80530cca07f40f98c510006076c029801d017a02bc0e080fb0f32019459e81c7168e0ba43a7806b0061019605e8003038200740ed80531ba61e62029c0bd003a02bc00181c103e6019c0298963019a13f41f086c7181a201c66e8b3d038e2d1a01bc00300ce01a401b81db047a02fa029c1c100ce03ec5d58b4f19ba00f427e81da806f007400181c1017a011c3cc8dd300a62b9a018c0af001a1e646e9887b13c100360978baa800700740068031017a000c43f882a806302f4573800d0006019c0348a7f168600c419d803680632d0c07d8b4f169a0fbc356887f16a2093459f81bd00ca2cca006c003001a00c401bc87f16a100c605e800d15ce019c03487d1049a06f459f400d817a000c43f836903a61a6a001c0fb017a179400182810a02019c1508a4d10a21444071807880070a6c2f280bd0502003412b80fb094201cc1cd886b0e6a3204001843c802b005401b4007800e00c203ac0070395003e00a800e80df001c1ff406d800e0c72034c007115d019e003864680b7001c3dc4051800e0c32025c0070f4900560038014808b037c02b40378b2207fa013c0370a420cd4013403b80761514022403b809603ec3a6800d146a163457c829f03b60c2c45780fb128606fc185864717ea00ea025c0fb0b1a2be414f830b115e012c07d89430211012e07d830b00de01141b8858d15f20c0c183801d10d20f8c3c640458096003407d830b008a0a7c3a688f9146a12a407d804700a6022a025c04b001a0a02025c30b053e22bc3c5858d01f601142988af90265011607d8434800b0aac2fb8657187e10940d380451a5617a407380b90009009e01382d08063007449587b9114214b2015c0310331008e07d81fa803f2b545ca8031003d00865db8ba7153600ac5d786eb174d007e5cb8b9d0dd62e52005c0f301ea0012003c0070ad6159400580b10279002e003856b0aca008c01080f10046001c010800b1a520c2c4358309095230c4265886d003e302436086af101a0f0442e4023800e15942af8309031601fc5228163022e249a010c161080a001c2b5808306120c2c01084df041a34a408e87210b6a0a84654802280430c246188161000e15ac265808306160a04694802110d621b465480230ade029c45680db00d1008e50a80970195008604182a0801715ac2b284f701620a02003c08302c2008c0058cd5148a0234010805b1672008c003802102c605846e0800b19aa0234522805b01060c241ca89c91462145c04e836e8043020c1848007004225041ca801d10ea015a010c023001600840958161003a2e845cc8b95173e2b541fb80768043012c036809f00ce008400381431282007409d805080db019c280813680cf012c0058cd5011a008c522816101060c24185805b09f2033c036405b87a2371a025c00b0046023c522818b02c20a6403381fa8017001c18480830739001e01180070016012c0748047010600fc00e8309010a327c03e404b82c23354522805a8017001c0058abb19a9002e005804b02c21012025c0070046020c0b08309061607ec3b6811905421dc44bd807503be076c27c804b187901d6011816103f6020c03a81190eda1dc46e0830b012a0a0413d8101093e0be421d409582c2020c184830b1a5221ac29e80f68017026400583db00db020c263400b827a02ac4bd806d0132001c04183090616002c1068137015a06d40f8851b012902b604c80ab00da25ec0058137041a0f6c011808f042a09dc14a897702c9002e1ed808306120c2c056826b01760854694886b031a22b4090800a8177020c20980bb1952)) (q (ReplayFast.packedGroup 5 0x340ac826301f600042b7801102f500360068807039e076c005400d94e6093c5584005800a374c04081cf102d00160028bcc801700643e04007803a0554009800b01a203ec085800d000e120c5a88b4b137e322c53f8b43168a04fc007833507aa102c02186250c5e189c3cb83cb085610b421485990b5a167423c82231aa6107427585a905460154070834502fe362a009c00d1699002e1dc80fb000e052c0058b45169a29fc5a18ac50086065431285990cde0bc4009401980320ee402b801d09c2039404d401980320d4c2614019877203ec14f858f01d20d3400c84a9003a0114045401980ae152440886ca802f0064358400180020dda00ac24f0071004e0008050801f1a242de82c8801b03ec50a800b800e002c254800d14ce035456a894115ae2b6419a802719ba2b440e28013159d0036005824b02aa00343e880b7002607ea006c00b02aa001c6b985dd0b3a177c34984a907f6374c5d48761128223fc4a586b517120f24009842303b602ca005c039021634a46f8400797762a7c5a789dd0bc218b45eb8baa8003003c0038281007e000400e800d0016001c626835300ea299c07d8475153e2a640158a96801f007400680fb08ea051c5cc8b9500662e7a006c303089a008c005c003001600ec4ef800b003a02f45ca80ef17360cdc02b400b803a00ec0038147060e053c5cd8343007e313403a400783be000c181801d0182001c23581c101f611d404981fb03d60bb4006800b168606645a3400b9ba62b5c36d8ba2800f0c0c003844d0045001e07d801d00161d6c00a8307038211d400b851f053e3344023800108b6313444c805b000e0e5c02b835710fe25045e4802d029a00f45538071005e2e8a003c4750002313402d889919a2119c22d814501420c0c02f800b01f6003c0338007125612a407581cd1791005e23a801d060e070400b8475003a0c1c02f81c1003600846508378803703ec00e800b0eb60c1c1b889750036050400f80530235006e23a8307072a0dc407d801d00ae002c3ad8015038200b401f801f04f213fc00d803d088e030c222401f88ea0c0c00e83070016015c000806f036200c46268007125622644868489006e118c30b81cd0ccd005e1ce84a10041005600e81c108ea007a005c01d0382101a002c24f01dd000600a829f008e0014472803f01f2012400588ed000a239401f8001002a1344695830f002e37a4473807b00ad005e02b810f000a239401f800b11da34ac187801711d603e40008015053e011c09c84d1009601ec473838f0252260c46682db06020a9c47080890c91005e1838000802b012c000806302fe002c00288ed11de) (q (ReplayFast.packedGroup 2 0xc00380008007001400540018002073c0e880028003000400480b703a604d2002c007000a0074004c001104100160e08007005227542f0862d0012374c002400987ea1a240038001003a1e62002c0010189000e0868001800e000400b80088003000400180048003000400e801506d202446e94001800a) (ReplayFast.packedGroup 0 0x1c00e804515ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18731 : (runProg 6 (evenMask 217) (s18731,get4 s18731 0) p18731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h76 h82 h86 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5038 u76 76) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,(R (R Z6390 u88 88) u116 116),Z1132,Z1132⟩,(R u49 Z2551 49),Z3566⟩,⟨⟨(R u86 Z290 86),Z5440,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6751 u68 68) u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R Z2884 u40 40),Z3767⟩,⟨⟨(R u79 Z557 79),(R Z5748 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z7085 u88 88) u98 98),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u108 Z3116 108),(R Z4226 u106 106)⟩,⟨⟨(R u15 Z764 15),Z6050,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2361,(R Z7361 u98 98),Z2361,Z2361⟩,(R u63 Z3270 63),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5127 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1191,(R (R Z6534 u98 98) u99 99),Z1191,Z1191⟩,(R Z2670 u36 36),Z3619⟩,⟨⟨Z359,Z5484,Z359,Z359⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R Z6805 u68 68) u88 88),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,(R u113 Z2955 113),Z3832⟩,⟨⟨(R u79 Z648 79),(R (R Z5805 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2131 u106 106),(R Z7144 u99 99),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3194,Z4512⟩,⟨⟨Z922,(R Z6130 u98 98),Z922,Z922⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7511 u28 28) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324,(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5174 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),(R (R Z6591 u99 99) u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2745 113),Z3668⟩,⟨⟨(R u65 Z440 65),(R (R Z5621 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6895,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3013 u90 90),Z3880⟩,⟨⟨Z710,(R Z5851 u106 106),Z710,Z710⟩,⟨(R Z2162 u44 44),(R (R (R Z7203 u28 28) u82 82) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3220,(R (R (R Z4595 u38 38) u102 102) u106 106)⟩,⟨⟨Z970,(R (R Z6178 u82 82) u88 88),Z970,Z970⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7574 u28 28),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3437,(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5267 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1366 u28 28),Z6710,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u63 Z2824 63),Z3724⟩,⟨⟨(R u26 Z476 26),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1893 u38 38),(R Z7000 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3056 127),Z4038⟩,⟨⟨(R u15 Z741 15),(R (R Z5991 u68 68) u98 98),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2327,(R (R Z7237 u28 28) u82 82),Z2327,Z2327⟩,(R u127 Z3250 127),(R Z4672 u106 106)⟩,⟨⟨Z1023,(R Z6246 u28 28),Z1023,Z1023⟩,⟨(R u113 Z2534 113),(R Z7765 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495,(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5053 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,(R Z6402 u28 28),Z1155,Z1155⟩,(R u49 Z2596 49),Z3578⟩,⟨⟨(R u15 Z309 15),(R (R Z5457 u96 96) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1470 u30 30),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2912,Z3794⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z5789 u38 38) u102 102) u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z7091 u88 88),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u63 Z3128 63),Z4242⟩,⟨⟨(R u15 Z768 15),(R Z6067 u99 99),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2370 u38 38),(R (R Z7401 u88 88) u98 98),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3274 63),Z4769⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5143 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R Z6546 u98 98),Z1201,Z1201⟩,(R u49 Z2701 49),Z3635⟩,⟨⟨(R Z378 u40 40),(R Z5493 u106 106),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2965,Z3858⟩,⟨⟨(R u79 Z660 79),(R (R Z5811 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2141,(R Z7167 u116 116),Z2141,Z2141⟩,(R Z3201 u30 30),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨Z948,Z6146,Z948,Z948⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352,(R Z4855 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5213 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1296 26),Z6622,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R (R Z2777 u22 22) u38 38),Z3688⟩,⟨⟨(R u65 Z449 65),(R Z5634 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6907 u82 82) u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R Z3017 u90 90) u106 106),Z3886⟩,⟨⟨(R u94 Z714 94),(R Z5887 u82 82),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2214 u44 44),(R (R Z7209 u82 82) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3224,(R (R Z4602 u38 38) u102 102)⟩,⟨⟨Z976,(R (R Z6194 u82 82) u98 98),Z976,Z976⟩,⟨(R u49 Z2514 49),(R Z7604 u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3452,(R (R Z4910 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5281 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R (R Z6721 u68 68) u98 98),Z1375,Z1375⟩,(R u127 Z2840 127),Z3742⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z5721 u38 38) u96 96) u102 102),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1918 u102 102),(R (R Z7041 u28 28) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3071,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z747 79),(R Z6015 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2343,(R (R Z7256 u82 82) u98 98),Z2343,Z2343⟩,(R u127 Z3256 127),Z4696⟩,⟨⟨(R u86 Z1052 86),(R Z6310 u98 98),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u113 Z2538 113),Z7814,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3505,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5066 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1177 u88 88),Z6434,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2610 49),Z3593⟩,⟨⟨(R u79 Z334 79),(R Z5462 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1480 94),(R (R Z6776 u68 68) u116 116),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u49 Z2930 49),Z3810⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2084,(R Z7095 u28 28),Z2084,Z2084⟩,(R u127 Z3153 127),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6095,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2378,(R Z7499 u88 88),Z2378,Z2378⟩,(R u127 Z3295 127),Z4780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5157 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R (R Z6558 u98 98) u116 116),Z1235,Z1235⟩,(R u49 Z2719 49),Z3642⟩,⟨⟨Z406,Z5505,Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6847 u68 68) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u26 Z2980 26),Z3864⟩,⟨⟨(R Z692 u30 30),(R (R Z5815 u38 38) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2145,Z7172,Z2145,Z2145⟩,(R u94 Z3210 94),(R Z4538 u96 96)⟩,⟨⟨Z952,(R Z6158 u116 116),Z952,Z952⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7545 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3375,(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨Z158,Z5219,Z158,Z158⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z6663 u116 116),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,(R u86 Z2788 86),Z3704⟩,⟨⟨Z459,(R Z5658 u96 96),Z459,Z459⟩,⟨(R Z1737 u38 38),(R Z6932 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z3024 63),Z3998⟩,⟨⟨Z719,(R (R Z5962 u68 68) u82 82),Z719,Z719⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7214 u82 82) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u63 Z3237 63),(R (R Z4610 u38 38) u102 102)⟩,⟨⟨Z983,(R Z6202 u82 82),Z983,Z983⟩,⟨(R u113 Z2526 113),(R Z7683 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460,(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z249,(R Z5294 u106 106),Z249,Z249⟩,⟨Z1389,(R (R Z6736 u28 28) u68 68),Z1389,Z1389⟩,(R u127 Z2852 127),Z3758⟩,⟨⟨Z512,(R (R Z5734 u96 96) u106 106),Z512,Z512⟩,⟨Z1977,(R (R Z7050 u82 82) u116 116),Z1977,Z1977⟩,(R (R Z3096 u28 28) u44 44),(R Z4146 u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6022 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2348,(R (R Z7287 u82 82) u116 116),Z2348,Z2348⟩,(R u127 Z3261 127),Z4732⟩,⟨⟨Z1075,Z6346,Z1075,Z1075⟩,⟨(R u49 Z2543 49),(R Z7850 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3521,(R (R (R Z5021 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5098,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,(R (R Z6459 u28 28) u99 99),Z1187,Z1187⟩,Z2652,Z3615⟩,⟨⟨(R u79 Z346 79),(R (R Z5477 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z6798 u68 68) u88 88),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R u113 Z2946 113),Z3823⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2109,(R Z7131 u98 98),Z2109,Z2109⟩,(R u127 Z3165 127),(R Z4470 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6110,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2398 u102 102),(R (R Z7504 u28 28) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3318,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5161 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1251,(R Z6566 u98 98),Z1251,Z1251⟩,(R u113 Z2738 113),Z3649⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1630 u30 30),(R Z6880 u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2986,Z3874⟩,⟨⟨(R u94 Z703 94),(R Z5843 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2155,(R (R Z7178 u82 82) u98 98),Z2155,Z2155⟩,Z3214,(R (R Z4590 u38 38) u102 102)⟩,⟨⟨Z965,Z6166,Z965,Z965⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7563 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3397,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z6695,Z1341,Z1341⟩,(R Z2800 u102 102),Z3718⟩,⟨⟨Z472,(R (R Z5677 u38 38) u102 102),Z472,Z472⟩,⟨(R Z1789 u36 36),(R Z6955 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3037 63),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u15 Z732 15),(R Z5978 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2300,(R (R Z7224 u82 82) u116 116),Z2300,Z2300⟩,(R u63 Z3242 63),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z6222 u82 82) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u113 Z2530 113),(R Z7755 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3467,(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u86 Z276 86),Z5308,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1429,(R (R Z6745 u68 68) u116 116),Z1429,Z1429⟩,Z2870,Z3762⟩,⟨⟨(R u15 Z519 15),(R Z5739 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 Z2006 104),Z7067,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u108 Z3107 108),Z4174⟩,⟨⟨(R u15 Z760 15),Z6031,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2354,(R Z7319 u88 88),Z2354,Z2354⟩,(R u63 Z3266 63),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R (R Z6363 u88 88) u98 98),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u49 Z2547 49),Z3542,(R (R (R Z5025 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5047 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1150,(R Z6394 u88 88),Z1150,Z1150⟩,(R u113 Z2572 113),Z3572⟩,⟨⟨(R Z295 u102 102),(R (R Z5445 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1447,(R (R (R Z6752 u28 28) u68 68) u82 82),Z1447,Z1447⟩,(R u104 Z2888 104),Z3773⟩,⟨⟨(R Z562 u76 76),(R Z5749 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z7086 u88 88) u99 99),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R Z3119 u116 116),Z4230⟩,⟨⟨(R u15 Z765 15),(R Z6054 u28 28),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2364,Z7376,Z2364,Z2364⟩,(R u63 Z3271 63),(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5129 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1192,(R (R Z6535 u98 98) u99 99),Z1192,Z1192⟩,(R Z2671 u36 36),Z3620⟩,⟨⟨Z365,(R Z5490 u106 106),Z365,Z365⟩,⟨Z1553,(R (R Z6808 u68 68) u98 98),Z1553,Z1553⟩,(R u113 Z2956 113),Z3847⟩,⟨⟨(R u79 Z656 79),(R (R Z5807 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2133 u106 106),Z7159,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3198,(R (R (R Z4517 u38 38) u96 96) u102 102)⟩,⟨⟨Z939,(R Z6131 u98 98),Z939,Z939⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7523 u88 88) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325,(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5187,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1285 u90 90),(R Z6595 u99 99),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2753,Z3680⟩,⟨⟨(R u65 Z441 65),(R (R Z5622 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6900,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z3014 u90 90) u106 106),Z3881⟩,⟨⟨(R u94 Z711 94),Z5863,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2189,(R (R (R Z7205 u82 82) u88 88) u98 98),Z2189,Z2189⟩,(R u94 Z3221 94),(R (R (R Z4596 u38 38) u102 102) u106 106)⟩,⟨⟨Z971,(R Z6182 u82 82),Z971,Z971⟩,⟨(R u49 Z2509 49),(R (R Z7588 u98 98) u99 99),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3439,Z4898⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5277 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R Z6713 u68 68),Z1369,Z1369⟩,(R u63 Z2826 63),Z3733⟩,⟨⟨(R u26 Z478 26),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1894 u38 38),Z7026,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3057 127),Z4042⟩,⟨⟨(R u79 Z742 79),(R (R Z5994 u68 68) u99 99),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2331,(R (R Z7251 u82 82) u98 98),Z2331,Z2331⟩,(R u127 Z3252 127),Z4680⟩,⟨⟨(R Z1046 u22 22),(R Z6255 u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2535 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496,(R (R (R Z4982 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5058,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z6410 u98 98),Z1167,Z1167⟩,(R u49 Z2597 49),Z3579⟩,⟨⟨(R u15 Z320 15),(R Z5458 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1471 u30 30),(R (R Z6763 u68 68) u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u49 Z2920 49),Z3795⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5790 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z7092 u88 88) u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 Z3140 63),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u79 Z786 79),Z6087,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2371,(R (R Z7489 u28 28) u88 88),Z2371,Z2371⟩,(R u127 Z3291 127),(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5144 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1202,(R Z6547 u98 98),Z1202,Z1202⟩,(R u49 Z2705 49),Z3637⟩,⟨⟨(R u104 Z383 104),Z5496,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6828 u28 28) u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u26 Z2972 26),Z3860⟩,⟨⟨Z671,(R (R Z5812 u38 38) u102 102),Z671,Z671⟩,⟨Z2142,Z7168,Z2142,Z2142⟩,(R Z3202 u30 30),(R Z4522 u96 96)⟩,⟨⟨Z949,Z6147,Z949,Z949⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7529 u88 88) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357,(R Z4856 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z5214,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u26 Z1297 26),Z6623,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R (R Z2778 u22 22) u38 38),Z3697⟩,⟨⟨(R u65 Z450 65),Z5643,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6913 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3018,(R Z3931 u96 96)⟩,⟨⟨Z715,(R Z5915 u98 98),Z715,Z715⟩,⟨(R Z2241 u99 99),(R (R Z7211 u82 82) u88 88),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 Z3232 63),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z977,(R (R Z6195 u82 82) u98 98),Z977,Z977⟩,⟨(R u49 Z2518 49),(R Z7631 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3454,(R (R (R Z4912 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5282 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,(R (R Z6731 u68 68) u82 82),Z1376,Z1376⟩,(R u127 Z2841 127),Z3745⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z5722 u38 38) u96 96) u102 102),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1919 u102 102),(R (R Z7043 u82 82) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3073,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z6016 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2344,(R (R Z7264 u82 82) u99 99),Z2344,Z2344⟩,(R u127 Z3257 127),Z4706⟩,⟨⟨(R u86 Z1053 86),(R Z6311 u98 98),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u113 Z2540 113),(R Z7837 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3506,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5070,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1179 u88 88),(R Z6438 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2633 113),Z3595⟩,⟨⟨(R u79 Z335 79),(R Z5463 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1482 94),(R (R Z6793 u68 68) u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2932 49),Z3813⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2104,(R Z7097 u98 98),Z2104,Z2104⟩,(R u127 Z3162 127),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6098,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2384,(R Z7500 u88 88),Z2384,Z2384⟩,(R u127 Z3298 127),Z4781⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1236 26),(R (R Z6559 u98 98) u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2727 113),Z3644⟩,⟨⟨(R u1 Z411 1),Z5506,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z6870 u68 68),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R u26 Z2981 26),Z3866⟩,⟨⟨(R Z694 u30 30),(R (R Z5816 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2146,(R (R Z7174 u82 82) u88 88),Z2146,Z2146⟩,Z3211,(R Z4542 u96 96)⟩,⟨⟨Z960,(R Z6159 u116 116),Z960,Z960⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7553 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3378,(R (R (R Z4869 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5221,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z6667,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,(R u86 Z2792 86),Z3708⟩,⟨⟨Z460,(R (R (R Z5673 u38 38) u102 102) u106 106),Z460,Z460⟩,⟨(R Z1786 u36 36),(R Z6946 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3025 63),Z4002⟩,⟨⟨(R u15 Z727 15),(R (R Z5963 u68 68) u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7215 u28 28) u82 82),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u63 Z3238 63),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z986,(R Z6211 u82 82),Z986,Z986⟩,⟨(R u113 Z2527 113),(R Z7684 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3462,(R Z4922 u76 76)⟩⟩,⟨⟨⟨Z258,(R Z5295 u106 106),Z258,Z258⟩,⟨Z1390,(R (R Z6738 u68 68) u98 98),Z1390,Z1390⟩,Z2855,Z3759⟩,⟨⟨(R u15 Z513 15),(R (R Z5735 u96 96) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1989,(R Z7052 u82 82),Z1989,Z1989⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u79 Z754 79),(R Z6023 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2349,(R Z7289 u82 82),Z2349,Z2349⟩,(R u127 Z3263 127),(R Z4733 u76 76)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R (R Z6354 u28 28) u88 88),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,(R u49 Z2544 49),Z3524,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5099,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1188,(R (R Z6482 u28 28) u116 116),Z1188,Z1188⟩,Z2658,Z3616⟩,⟨⟨Z349,(R (R Z5478 u38 38) u102 102),Z349,Z349⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6802 u68 68) u88 88),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u113 Z2947 113),Z3829⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2122,(R Z7133 u98 98),Z2122,Z2122⟩,(R u127 Z3166 127),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7508 u28 28) u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3319,Z4809⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R (R Z5162 u38 38) u102 102),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1254,(R Z6571 u99 99),Z1254,Z1254⟩,(R u113 Z2739 113),Z3651⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u28 28),(R Z6884 u82 82),(R Z1631 u28 28),(R Z1631 u28 28)⟩,Z2992,Z3875⟩,⟨⟨(R u94 Z705 94),(R Z5847 u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2156,(R (R Z7185 u82 82) u116 116),Z2156,Z2156⟩,(R u94 Z3216 94),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z966,(R Z6170 u82 82),Z966,Z966⟩,⟨(R u108 Z2492 108),(R (R Z7564 u88 88) u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3432,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5261 u96 96) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1362 u28 28),Z6697,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2806,Z3719⟩,⟨⟨(R u26 Z473 26),(R (R Z5678 u38 38) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1871,(R Z6958 u88 88),Z1871,Z1871⟩,(R u127 Z3045 127),Z4026⟩,⟨⟨(R u15 Z734 15),(R (R Z5982 u28 28) u68 68),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2318,(R Z7226 u82 82),Z2318,Z2318⟩,(R u63 Z3247 63),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z6226 u82 82),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u113 Z2531 113),(R (R Z7756 u98 98) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3488,(R (R Z4955 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u86 Z281 86),Z5309,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6747 u68 68),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,Z2872,Z3763⟩,⟨⟨(R u15 Z531 15),(R Z5740 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2007 104),(R Z7068 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u108 Z3109 108),Z4186⟩,⟨⟨(R u15 Z761 15),(R Z6034 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2355,(R (R Z7340 u28 28) u116 116),Z2355,Z2355⟩,(R u63 Z3267 63),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z6370 u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R u49 Z2548 49),Z3546,(R (R (R Z5026 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5050 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1153,(R Z6398 u88 88),Z1153,Z1153⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3574⟩,⟨⟨Z300,Z5451,Z300,Z300⟩,⟨(R Z1468 u30 30),(R (R (R Z6754 u68 68) u82 82) u98 98),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u104 Z2899 104),Z3774⟩,⟨⟨(R Z586 u28 28),(R Z5750 u96 96),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z7087 u88 88),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z3124,Z4234⟩,⟨⟨(R u15 Z766 15),(R Z6062 u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2367,Z7387,Z2367,Z2367⟩,(R u63 Z3272 63),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,(R Z6538 u98 98),Z1199,Z1199⟩,(R Z2672 u36 36),Z3632⟩,⟨⟨(R Z375 u40 40),(R Z5491 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6815 u68 68) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2958 113),Z3848⟩,⟨⟨(R u79 Z657 79),(R (R Z5808 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2134 u106 106),(R Z7160 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3199 u30 30),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩,⟨⟨Z940,(R Z6135 u99 99),Z940,Z940⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7525 u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326,(R (R (R Z4850 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5190,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1286 u90 90),(R Z6598 u99 99),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2774 u38 38),Z3684⟩,⟨⟨(R u65 Z446 65),(R (R Z5623 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6903 u82 82) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3015 u90 90) u106 106),Z3882⟩,⟨⟨Z712,Z5869,Z712,Z712⟩,⟨Z2204,(R (R (R Z7206 u82 82) u88 88) u99 99),Z2204,Z2204⟩,(R u94 Z3222 94),(R (R Z4598 u38 38) u102 102)⟩,⟨⟨Z973,(R (R Z6186 u28 28) u82 82),Z973,Z973⟩,⟨(R u49 Z2510 49),(R Z7593 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3445,Z4901⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,(R (R Z6714 u68 68) u82 82),Z1370,Z1370⟩,(R u127 Z2834 127),Z3735⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5719 u38 38) u96 96) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1896 u38 38),Z7033,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3062 127),Z4046⟩,⟨⟨(R u79 Z743 79),(R Z5998 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2338,(R (R Z7253 u82 82) u98 98),Z2338,Z2338⟩,(R u127 Z3253 127),Z4692⟩,⟨⟨(R Z1048 u22 22),Z6290,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2536 113),(R Z7783 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498,(R (R Z4991 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5062 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1168,(R Z6411 u98 98),Z1168,Z1168⟩,(R u49 Z2598 49),Z3589⟩,⟨⟨(R u79 Z328 79),(R Z5460 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1478 94),(R (R Z6765 u68 68) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u49 Z2921 49),Z3799⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z5792 u38 38) u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7093 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3151 127),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u79 Z793 79),(R Z6091 u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2372 u38 38),(R (R Z7491 u88 88) u98 98),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3292 127),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5145 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1203 u22 22),(R Z6555 u98 98),(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R u49 Z2706 49),Z3639⟩,⟨⟨(R u104 Z394 104),Z5503,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6842 u68 68) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2977,Z3861⟩,⟨⟨Z676,(R (R Z5813 u38 38) u102 102),Z676,Z676⟩,⟨Z2143,Z7169,Z2143,Z2143⟩,(R Z3203 u30 30),(R Z4530 u96 96)⟩,⟨⟨Z950,Z6154,Z950,Z950⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7530 u88 88) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359,(R Z4857 u96 96)⟩⟩,⟨⟨⟨Z146,(R Z5215 u106 106),Z146,Z146⟩,⟨(R u26 Z1298 26),Z6626,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R (R Z2779 u22 22) u38 38),Z3699⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6916 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z3019 63),Z3978⟩,⟨⟨(R u94 Z716 94),(R Z5954 u68 68),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u63 Z3233 63),(R (R Z4606 u38 38) u102 102)⟩,⟨⟨Z980,(R (R Z6198 u82 82) u99 99),Z980,Z980⟩,⟨(R u49 Z2524 49),(R (R Z7651 u28 28) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5283 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R (R Z6734 u68 68) u88 88),Z1381,Z1381⟩,(R u127 Z2847 127),Z3746⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z5723 u38 38) u96 96) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1920 u102 102),(R (R Z7044 u82 82) u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3094 u28 28) u44 44),Z4122⟩,⟨⟨(R u79 Z749 79),(R (R Z6018 u68 68) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2345,(R Z7279 u82 82),Z2345,Z2345⟩,(R u127 Z3259 127),Z4708⟩,⟨⟨(R u86 Z1057 86),Z6334,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2541,Z7839,Z2541,Z2541⟩,Z3517,(R (R Z5008 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5091 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1180 u88 88),Z6446,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2635 113),Z3613⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1491,(R (R (R Z6794 u28 28) u68 68) u88 88),Z1491,Z1491⟩,(R u113 Z2940 113),Z3816⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2105,(R Z7098 u99 99),Z2105,Z2105⟩,(R u127 Z3163 127),Z4456⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R (R Z7502 u28 28) u88 88) u98 98),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R Z3316 u96 96),(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5159 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1239 26),(R Z6562 u98 98),(R u26 Z1239 26),(R u26 Z1239 26)⟩,(R u113 Z2731 113),Z3645⟩,⟨⟨(R u1 Z414 1),Z5507,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z6873 u68 68),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,(R u26 Z2983 26),Z3868⟩,⟨⟨(R Z695 u30 30),(R Z5819 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2153,(R Z7175 u82 82),Z2153,Z2153⟩,(R u94 Z3212 94),(R Z4546 u96 96)⟩,⟨⟨Z961,Z6162,Z961,Z961⟩,⟨(R Z2477 u44 44),(R Z7556 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3380,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5238 u38 38) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z6670,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,(R u86 Z2794 86),Z3710⟩,⟨⟨(R u26 Z465 26),(R (R Z5674 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1787 u36 36),(R (R Z6947 u28 28) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 Z3031 63),(R Z4006 u96 96)⟩,⟨⟨(R u15 Z730 15),(R (R Z5974 u68 68) u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R (R Z7217 u82 82) u98 98),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,(R u63 Z3239 63),(R (R Z4614 u38 38) u102 102)⟩,⟨⟨Z989,(R Z6218 u82 82),Z989,Z989⟩,⟨(R u113 Z2528 113),(R (R Z7737 u98 98) u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3463,(R (R Z4926 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5297 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1392,(R Z6742 u68 68),Z1392,Z1392⟩,Z2859,Z3760⟩,⟨⟨(R u15 Z517 15),(R (R Z5736 u96 96) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z2001 u40 40),(R Z7058 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u108 Z3100 108),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u79 Z757 79),(R Z6026 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2351,(R (R Z7291 u82 82) u116 116),Z2351,Z2351⟩,Z3264,(R Z4734 u76 76)⟩,⟨⟨(R u94 (R u86 Z1111 86) 94),(R (R Z6355 u28 28) u88 88),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R u49 Z2545 49),Z3525,(R (R (R Z5023 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5100,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1189,(R (R Z6483 u28 28) u116 116),Z1189,Z1189⟩,Z2665,Z3617⟩,⟨⟨Z353,(R (R Z5479 u38 38) u102 102),Z353,Z353⟩,⟨(R u94 Z1536 94),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u113 Z2952 113),Z3830⟩,⟨⟨Z643,(R (R Z5803 u38 38) u102 102),Z643,Z643⟩,⟨Z2128,(R (R Z7134 u98 98) u116 116),Z2128,Z2128⟩,Z3175,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R Z887 u22 22),Z6118,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z7509 u28 28) u88 88) u116 116),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3320,Z4810⟩⟩,⟨⟨⟨Z88,(R (R Z5163 u38 38) u102 102),Z88,Z88⟩,⟨Z1274,(R Z6579 u99 99),Z1274,Z1274⟩,(R u113 Z2743 113),Z3661⟩,⟨⟨(R u65 Z434 65),(R (R Z5619 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6887 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3002,Z3876⟩,⟨⟨(R u94 Z707 94),(R Z5848 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2157 u44 44),(R (R Z7188 u82 82) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u94 Z3218 94),(R (R (R Z4593 u38 38) u102 102) u106 106)⟩,⟨⟨Z967,(R Z6174 u82 82),Z967,Z967⟩,⟨(R u104 Z2494 104),(R (R Z7565 u88 88) u116 116),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3433,(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5264 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1363 u28 28),(R Z6703 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 Z2814 63),Z3721⟩,⟨⟨Z474,(R (R Z5679 u38 38) u102 102),Z474,Z474⟩,⟨Z1886,Z6967,Z1886,Z1886⟩,(R u127 Z3049 127),Z4030⟩,⟨⟨(R u15 Z735 15),(R (R Z5983 u28 28) u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2319,(R (R Z7234 u28 28) u82 82),Z2319,Z2319⟩,(R u127 Z3248 127),Z4634⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z6230 u82 82),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u113 Z2532 113),(R Z7758 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3489,(R (R (R Z4957 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u86 Z285 86),Z5310,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6748 u68 68) u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R Z2880 u40 40),Z3764⟩,⟨⟨(R u79 Z550 79),(R Z5745 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z2013 104),(R Z7082 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3110,Z4194⟩,⟨⟨(R u15 Z762 15),(R Z6046 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2358,(R Z7356 u98 98),Z2358,Z2358⟩,(R u63 Z3268 63),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨Z1129,(R Z6379 u88 88),Z1129,Z1129⟩,(R u49 Z2549 49),Z3550,(R (R (R Z5027 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5051 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R Z6399 u88 88),Z1154,Z1154⟩,Z2594,Z3575⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1469 u30 30),(R (R Z6760 u68 68) u82 82),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2907 u88 88) u116 116),Z3793⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5751 u96 96),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7089 u88 88),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u63 Z3127 63),Z4238⟩,⟨⟨(R u15 Z767 15),(R Z6063 u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2369 u38 38),(R (R Z7399 u28 28) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3273 63),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5141 u96 96) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,(R Z6539 u98 98),Z1200,Z1200⟩,(R Z2673 u36 36),Z3633⟩,⟨⟨(R Z377 u40 40),(R Z5492 u106 106),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6817 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2961,Z3854⟩,⟨⟨(R u79 Z658 79),(R (R Z5810 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2135,Z7162,Z2135,Z2135⟩,(R Z3200 u30 30),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩,⟨⟨Z941,Z6139,Z941,Z941⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7527 u88 88) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3328,(R (R Z4852 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5211 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1287,Z6615,Z1287,Z1287⟩,(R (R Z2776 u22 22) u38 38),Z3686⟩,⟨⟨(R u65 Z447 65),(R (R Z5624 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6904 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3016 u90 90) u106 106),Z3885⟩,⟨⟨(R u94 Z713 94),Z5870,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z2212 u44 44),(R (R Z7207 u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u94 Z3223 94),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨Z974,(R (R Z6187 u28 28) u82 82),Z974,Z974⟩,⟨(R u49 Z2511 49),(R Z7596 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3451,(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5280 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R (R Z6717 u68 68) u88 88),Z1371,Z1371⟩,(R u127 Z2837 127),Z3741⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5720 u38 38) u96 96) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1897,(R (R Z7039 u82 82) u88 88),Z1897,Z1897⟩,(R u127 Z3063 127),(R Z4054 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z6007 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2342,(R (R (R Z7254 u82 82) u98 98) u116 116),Z2342,Z2342⟩,(R u127 Z3254 127),Z4694⟩,⟨⟨(R u86 Z1051 86),(R Z6302 u28 28),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u113 Z2537 113),(R Z7793 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3500,(R (R (R Z4993 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5064 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1176 u88 88),(R Z6414 u99 99),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2608 49),Z3591⟩,⟨⟨(R u79 Z331 79),(R Z5461 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1479 94),(R (R Z6767 u28 28) u68 68),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u49 Z2927 49),Z3800⟩,⟨⟨Z618,(R (R Z5793 u38 38) u102 102),Z618,Z618⟩,⟨Z2083,(R Z7094 u88 88),Z2083,Z2083⟩,(R u127 Z3152 127),(R Z4426 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6094,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2377,(R (R Z7498 u88 88) u116 116),Z2377,Z2377⟩,(R u127 Z3293 127),(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5146 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1204 u22 22),(R Z6556 u98 98),(R Z1204 u22 22),(R Z1204 u22 22)⟩,(R u49 Z2707 49),Z3641⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5504,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6844 u68 68) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u26 Z2978 26),Z3863⟩,⟨⟨Z689,(R (R Z5814 u38 38) u102 102),Z689,Z689⟩,⟨Z2144,(R Z7171 u116 116),Z2144,Z2144⟩,Z3209,(R Z4534 u96 96)⟩,⟨⟨Z951,Z6155,Z951,Z951⟩,⟨Z2454,(R (R Z7535 u88 88) u99 99),Z2454,Z2454⟩,Z3372,(R Z4858 u96 96)⟩⟩,⟨⟨⟨Z152,Z5218,Z152,Z152⟩,⟨(R u26 Z1308 26),Z6659,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u86 Z2783 86),Z3703⟩,⟨⟨Z455,(R Z5657 u96 96),Z455,Z455⟩,⟨(R Z1736 u36 36),(R Z6918 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z3023 63),Z3982⟩,⟨⟨(R u94 Z717 94),(R Z5959 u68 68),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 Z2274 108),(R (R Z7213 u82 82) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3235 63),(R (R Z4608 u38 38) u102 102)⟩,⟨⟨Z982,(R (R Z6199 u82 82) u99 99),Z982,Z982⟩,⟨(R u113 Z2525 113),(R (R Z7682 u28 28) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458,(R Z4917 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5284 u38 38) u102 102),Z247,Z247⟩,⟨Z1388,(R Z6735 u68 68),Z1388,Z1388⟩,(R u127 Z2850 127),Z3756⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5724 u38 38) u96 96) u102 102),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1922 u102 102),(R Z7047 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z3095 u28 28) u44 44),Z4142⟩,⟨⟨(R u79 Z750 79),(R (R Z6019 u68 68) u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2347,(R Z7282 u82 82),Z2347,Z2347⟩,(R u127 Z3260 127),Z4718⟩,⟨⟨(R u86 Z1058 86),Z6343,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u49 Z2542 49),(R Z7841 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3519,(R (R Z5009 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5093 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R (R Z6455 u28 28) u98 98),Z1181,Z1181⟩,(R (R Z2645 u99 99) u116 116),Z3614⟩,⟨⟨(R u79 Z343 79),(R (R Z5475 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1499,(R (R (R Z6796 u68 68) u88 88) u98 98),Z1499,Z1499⟩,(R u113 Z2943 113),Z3817⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2108,(R Z7104 u116 116),Z2108,Z2108⟩,(R u127 Z3164 127),Z4468⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6106,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R (R Z7503 u28 28) u88 88) u99 99),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3317,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5160 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1242 26),(R Z6563 u98 98),(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R u113 Z2732 113),Z3647⟩,⟨⟨(R u1 Z415 1),(R (R Z5589 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z6878 u68 68) u116 116),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,(R u26 Z2984 26),Z3873⟩,⟨⟨(R Z697 u30 30),Z5824,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2154,(R (R Z7176 u28 28) u82 82),Z2154,Z2154⟩,(R u94 Z3213 94),(R Z4550 u96 96)⟩,⟨⟨Z964,Z6163,Z964,Z964⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7561 u88 88) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3395,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5249 u38 38) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z6691 u116 116),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,(R u86 Z2797 86),Z3716⟩,⟨⟨(R u26 Z471 26),(R (R Z5676 u38 38) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1788 u36 36),(R (R Z6949 u88 88) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3035 63),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),(R (R Z5975 u68 68) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2295,(R (R Z7218 u82 82) u99 99),Z2295,Z2295⟩,(R u63 Z3241 63),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z6220 u82 82),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u113 Z2529 113),(R (R Z7740 u98 98) u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465,(R (R (R Z4928 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5307,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,(R Z6744 u68 68),Z1393,Z1393⟩,Z2860,Z3761⟩,⟨⟨(R u15 Z518 15),(R (R Z5737 u96 96) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2002 u40 40),Z7062,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3101,Z4170⟩,⟨⟨(R u15 Z759 15),Z6030,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2352,(R (R Z7317 u88 88) u116 116),Z2352,Z2352⟩,(R u63 Z3265 63),(R Z4736 u76 76)⟩,⟨⟨(R u86 Z1112 86),(R (R Z6362 u88 88) u98 98),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u49 Z2546 49),Z3536,(R (R (R Z5024 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5118 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1190,(R Z6490 u28 28),Z1190,Z1190⟩,Z2669,Z3618⟩,⟨⟨Z356,(R (R Z5480 u38 38) u102 102),Z356,Z356⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z6804 u68 68) u88 88),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u113 Z2953 113),Z3831⟩,⟨⟨(R u79 Z647 79),(R (R Z5804 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2130 u106 106),(R Z7136 u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3177,Z4500⟩,⟨⟨Z917,(R Z6122 u28 28),Z917,Z917⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7510 u28 28) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3321,Z4811⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5164 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1282 u90 90),(R Z6587 u99 99),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2744 113),Z3665⟩,⟨⟨(R u65 Z437 65),(R (R Z5620 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6891 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3012 u106 106),Z3879⟩,⟨⟨(R u94 Z709 94),(R Z5849 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z2159 u44 44),(R (R Z7202 u82 82) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u94 Z3219 94),(R (R (R Z4594 u38 38) u102 102) u106 106)⟩,⟨⟨Z969,(R (R Z6177 u82 82) u88 88),Z969,Z969⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7566 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3434,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5265 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1364 u28 28),(R Z6706 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2815 63),Z3722⟩,⟨⟨(R u26 Z475 26),(R Z5689 u106 106),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1892 u38 38),(R Z6995 u98 98),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3051 127),Z4034⟩,⟨⟨(R u15 Z737 15),(R (R Z5990 u68 68) u98 98),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2326,(R (R (R Z7235 u28 28) u82 82) u116 116),Z2326,Z2326⟩,(R u127 Z3249 127),(R Z4668 u106 106)⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z6242,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u113 Z2533 113),(R (R Z7763 u98 98) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3491,(R Z4962 u76 76)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z5434 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z6750 u68 68) u82 82) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R Z2883 u40 40),Z3765⟩,⟨⟨(R u79 Z555 79),(R Z5747 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2029 u99 99),(R (R Z7083 u28 28) u88 88),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u108 Z3113 108),(R Z4210 u96 96)⟩,⟨⟨(R u15 Z763 15),(R Z6047 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2360,(R (R Z7359 u98 98) u116 116),Z2360,Z2360⟩,(R u63 Z3269 63),(R Z4747 u76 76)⟩,⟨⟨Z1130,(R Z6388 u88 88),Z1130,Z1130⟩,(R u49 Z2550 49),Z3564,(R (R (R Z5028 u38 38) u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18731 ok18731)
